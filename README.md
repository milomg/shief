<h1 align=center>shief</h1>
<div align=center>lean ➡️ wasm ui components</div>
<br />

### why?

Components are written in Lean with signals, memos, keyed tables and a JSX-like view. An
elaborator compiles each one to plain Lean (a state struct plus mount/flush/dispatch) and a JS
manifest of templates. At runtime Lean writes a binary op buffer and a small host applies it to
the DOM: no virtual DOM, no diffing, no JS framework.

```lean
namespace Counter

shief_model where
  prop   step  : UInt32
  signal count : UInt32 := 0

def inc : ActionM Unit := do
  let s ← step.get
  count.modify (· + s)

shief_view {
  <button type="button" on:click={inc}>{count}</button>
}

end Counter
```

### usage

Needs the Lean toolchain, `zig` and Node ≥ 20.

```bash
lake build && lake exe shief-wasm
```

```bash
lake exe shief-dev
```

```bash
node web/test_all.mjs
```

`shief-wasm` builds every app in `Examples/` into `dist/`. `shief-dev` serves the repo at
<http://127.0.0.1:8000/> with rebuild-on-save and a playground.

### see also

- [`Examples/`](Examples/)
- [`docs/`](docs/)
- [`BENCHMARK_RESULTS.md`](BENCHMARK_RESULTS.md)
