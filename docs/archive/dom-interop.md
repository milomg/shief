# DOM interop: events and host functions

Shief apps reach the DOM and other browser APIs through two declarations, `shief_event` and
`host_fn`. Neither the compiler nor the host has a built-in list of events, effects or DOM
operations. `click`, `pointermove`, `fetch`, timers, `focus` and pointer capture are ordinary
declarations in `Shief/Std.lean`, implemented in `Shief/Std.js`. An app declares its own the
same way (`Examples/Interop.lean`, `Examples/Whiteboard.lean`).

This replaces the earlier design, which had a fixed event list in the compiler, an effect
table in the host, `data-capture`, `on:globalkeydown`, and hit-testing built into the
pointer payload.

## One codec: `HostRepr`

Every value that crosses the boundary has a `HostRepr` instance (`Shief/Runtime/Host.lean`):

```lean
class HostRepr (α : Type) where
  write : Owner → α → BaseIO Unit   -- Lean → JS, into the op buffer's u32/f64/string streams
  read  : BaseIO α                  -- JS → Lean, from the ingress buffer
```

There are instances for `UInt32`, `Int32`, `Float`, `Bool`, `String`, `Unit`, `SlotId`,
`NodeRef`, `Handle`, `Option`, `Array` and `Callback`, and `deriving HostRepr` for structures.
At compile time `shapeOf` turns the same type into a `Shape`, from which the manifest
generates the matching JS encoder (`encN(w, v)`) and decoder. Both sides are generated from
one type, so the Lean and JS layouts can't drift apart. Struct values are written field by
field, with no tags, lengths or boxing.

## Events: `shief_event`

```lean
shief_event pointermove : Pointer := pointer on "pointermove" with passive := true, coalesce := latest
shief_event focus : Unit on "focus" with bubbles := false
shief_event enter : String := enterValue on "keydown"     -- Examples/Interop.lean
```

- `name : T` is the payload type. `:= decoder` names a JS export in the `.js` file next to the
  `.lean` file. Its signature is `(rt, e, el) => T | rt.SKIP`, where `el` is the element with
  the handler. A Unit event can omit the decoder.
- `on "a" "b"` lists the DOM event types to listen for. `pointerup` uses
  `"pointerup" "pointercancel"`.
- Options:
  - `passive` makes the listener passive.
  - `bubbles := false` listens in the capture phase, for focus and blur.
  - `coalesce := f` merges events into one dispatch per animation frame, with
    `f(prev, next)` deciding how two payloads combine.
- In a view it is used as `on:name={action args…}`. The event name is resolved through the
  open namespaces, like any constant (`Shief.On.click`, `Examples.Interop.enter`). If the
  action's last parameter isn't given in the view, it takes the payload.
- The host adds one delegated listener on the root per DOM type that a linked event uses.
  When an event fires, the host:
  1. finds the handler element;
  2. calls the decoder;
  3. drops the event if the decoder returns `rt.SKIP` (no WASM call happens);
  4. otherwise writes the route (the `<For>` slots from the handler up to the root) and the
     encoded payload, then calls `shief_dispatch_event(tag, slot)`.
- The decoder decides about `preventDefault`, per event: `submit` and `wheel` call it, and
  `enterValue` could too.
- Hit-testing is no longer built in. `Examples/Whiteboard.js` defines a `press` decoder that
  returns `{ p: pointer(...), hit: rt.instanceAt(e.target, el) }`. `rt.instanceAt` finds the
  slot of the nearest `<For>` instance between the target and the handler element.

## Host functions: `host_fn`

```lean
host_fn measure (el : NodeRef) : Size                               -- query
host_fn focus (el : NodeRef) : Unit                                 -- command
host_fn every (ms : UInt32) (tick : Callback Unit) : Handle         -- resource
host_fn fetch (req : Request) (done : Callback Response) : Handle   -- resource
```

`host_fn f (x : A) … : R` generates an `ActionM` function that calls the JS export `f` from
the sibling `.js` file as `f(rt, x, …)`. The result type picks one of three kinds.

| Result | Kind | What happens |
|---|---|---|
| `Unit` | command | Buffered as an op (`0x1A`). Runs in order with the DOM updates, at the next flush. |
| `Handle` | resource | Buffered the same way. The JS function may return a cleanup function. The resource belongs to the instance that started it. `cancel h`, removing that instance, or `destroy()` runs the cleanup. |
| anything else | query | Flushes the op buffer, so the JS sees the DOM up to the last flush plus this action's buffered ops. Then it runs the call and reads the result back through `HostRepr.read`. |

A command or resource costs one op plus its arguments, and no extra WASM↔JS crossing. Calls
are keyed by a 32-bit hash of the function's full name. The linker rejects a collision.

### Callbacks

When an action name appears where a `Callback α` is expected, the compiler turns it into
that action's handler tag (`every 1000 tick`, `fetch req loaded`). It does this for actions
with at most one parameter, which becomes α. In JS the argument is a function:

- `emit(v)` dispatches `v` to the owning instance, the same way a DOM event is dispatched.
- `emit.end(v)` dispatches `v` and also ends the resource.

A callback whose instance has been removed is dropped. This is the only way JS calls back
into Lean, so timers, fetch, global key listeners, observers and sockets all use the same
path.

### Refs

`ref={x}` on an element gives actions `x.get : ActionM NodeRef`. A `NodeRef` is sent to JS as
the element itself.

## Lifetimes and reentrancy

- `mount := do discard <| every 1000 tick` starts a resource when the instance mounts. When the
  instance unmounts, `OP_FREE_NODES` for its block stops every resource it owns. This covers
  what Elm's subscriptions and Svelte's `use:` directives do, without a separate mechanism.
- A host call can trigger a DOM event synchronously. For example, `focus` fires `focus`.
  While a dispatch is running, the host queues such events and runs them once it finishes,
  so Lean is never re-entered.

## What it cost

- The compiler and the host lost their event tables, effect tables, kind maps and the
  `globals` / `data-capture` special cases. `Std.lean` and `Std.js` are about 130 and 110 lines.
- The hot paths didn't change.
  - Payloads use the same u32/f64 streams as before.
  - A skipped key never enters WASM.
  - Coalescing still happens in JS.
  - Moving 5,000 selected shapes is still one op per shape plus one for `capturePointer`.

## Prior art

Elm keeps effects in the runtime, behind ports and a closed set of commands. Shief borrows
three ideas from it:

- decoders, which choose `preventDefault` per event;
- subscriptions, which here are resources started in `mount`;
- the type-driven codec.

It does not keep the closed set. Any JS function is one `host_fn` away, so a new browser API
doesn't need a compiler or host change.

## Open questions

- Callbacks are limited to one parameter. Pass a structure to send several values.
- There is no `host_fn` that returns `Handle` and a value together (e.g. an observer's first
  reading). Use a query followed by a resource for now.
- Queries flush buffered ops, but not signal changes the action hasn't flushed yet.
