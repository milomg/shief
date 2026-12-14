import Lean
import Shief.App

/-!
# `on!`: the host calls a component makes

A component's (or an app's) `on` is given the message that caused a step (if any), what the instance saw
before and what it sees now, and says which host calls to make and keep running. `on!` writes it as a
list of events, each with the calls it makes:

```
on := on! (p, s) =>
  | mount, p.id        => fetch (Request.get s!"/api/items/{p.id}") .loaded
  | msg (.rename t)    => storageSet "title" t
  | posedge s.isOpen   => focus ".draft"
  | while s.isOpen     => onKeyDown .key
  | unmount            => storageSet "last" (toString p.id)
```

* `mount`: the instance has just been mounted; `unmount`: it is going (what it calls is not heard back).
* `msg pat`: a message matching `pat` arrived; the calls see the names `pat` binds.
* `posedge c`, `negedge c`: the condition `c` became true, or false.
* `while c`: the calls run while `c` holds, and are cancelled when it stops holding or the instance goes.
  Each is kept by its arm and position, or by its own key (`Call.as`), so a new key restarts it and a
  set of calls can vary. `while true` runs them for the instance's whole life.
* any other term: its value changed (it needs `==`).

An arm fires when any of its events does, whatever caused the change: a message, what the parent gives or
a context (`msg` and `while` stand alone). Its calls see the names of the pattern as they are now (at
`unmount`, as they last were). An arm changes no state itself: only `update` does, so to change state it
sends the instance a message (`send`).
-/

-- An event that starts with one of the words below is that event, whatever follows the word
declare_syntax_cat shiefEvent (behavior := symbol)
syntax (priority := high) &"mount" : shiefEvent
syntax (priority := high) &"unmount" : shiefEvent
syntax (priority := high) &"posedge " term : shiefEvent
syntax (priority := high) &"negedge " term : shiefEvent
syntax (priority := high) &"msg " term : shiefEvent
syntax (priority := high) "while " term : shiefEvent
syntax term : shiefEvent

syntax shiefOnArm := "| " shiefEvent,+ " => " term

/-- Host calls by event; see `Shief.On`. The pattern names what the instance sees: `on! s => …` for an
app, `on! (p, s) => …` for a component. -/
syntax "on! " term " => " shiefOnArm+ : term

namespace Shief.On
open Lean

/-- Whether an event fires, as a term over what was seen before (`o`) and now (`n`). -/
def fires (pat : Term) (ev : TSyntax `shiefEvent) : MacroM Term := do
  match ev with
  | `(shiefEvent| mount) => `(Option.isNone o)
  | `(shiefEvent| unmount) => `(Option.isNone n)
  | `(shiefEvent| posedge $c) => `(Shief.On.rose o n fun x => match x with | $pat => ($c : Bool))
  | `(shiefEvent| negedge $c) => `(Shief.On.rose o n fun x => match x with | $pat => !($c : Bool))
  | `(shiefEvent| msg $_) | `(shiefEvent| while $_) => Macro.throwErrorAt ev "`msg` and `while` stand alone in an arm"
  | _ =>
    match ev with
    | `(shiefEvent| $e:term) => `(Shief.On.changed o n fun x => match x with | $pat => $e)
    | _ => Macro.throwUnsupported

end Shief.On

open Lean in
macro_rules
  | `(on! $pat => $arms*) => do
    -- Each arm takes the calls so far, `acc`, to those with its own after them
    let mut steps : Array Term := #[]
    let mut i := 0
    for arm in arms do
      match arm with
      | `(shiefOnArm| | $evs,* => $body) =>
        -- One call or an array of them: whichever of the two adds up
        let adding : Term := ⟨mkNode choiceKind #[← `(Array.push acc $body), ← `(Shief.On.append acc $body)]⟩
        let alone ← match evs.getElems with
          | #[ev] => match ev with
            | `(shiefEvent| msg $p) =>
              some <$> `(match m, cur with | some ($p), $pat => $adding | _, _ => acc)
            | `(shiefEvent| while $c) =>
              -- Each call kept under its arm and position: an array written out is keyed here
              let tag := s!"\x01{i}."
              let kept : Term ← match body with
                | `(#[$cs,*]) => do
                  let mut out ← `(acc)
                  for c in cs.getElems, j in [0:cs.getElems.size] do
                    out ← `(Array.push $out (Shief.On.auto $(quote s!"{tag}{j}") $c))
                  pure out
                | _ => pure ⟨mkNode choiceKind #[← `(Array.push acc (Shief.On.auto $(quote tag) $body)),
                    ← `(Shief.On.append acc (Shief.On.autoAll $(quote tag) $body))]⟩
              some <$> `(match n with | some $pat => if ($c : Bool) then $kept else acc | none => acc)
            | _ => pure none
          | _ => pure none
        steps := steps.push (← match alone with
          | some t => pure t
          | none => do
            let mut fire ← `(false)
            for ev in evs.getElems do
              fire ← `($fire || $(← Shief.On.fires pat ev))
            `(if $fire then match cur with | $pat => $adding else acc))
      | _ => Macro.throwUnsupported
      i := i + 1
    let mut out ← `(acc)
    for step in steps.reverse do
      out ← `(let acc := $step; $out)
    `(Shief.On.calls fun m o n => match (n <|> o : Option _) with
      | some cur => let acc : Array (Shief.Call _) := #[]; $out
      | none => #[])

-- `posedge a > b` is the event `posedge (a > b)`, not the value of a term that starts with `posedge`
example : Shief.Wire (Nat × Nat) Unit := on! (a, b) => | posedge a > b => #[]
