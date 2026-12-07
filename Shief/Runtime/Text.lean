/-
  Shief.Runtime.Text — string helpers implemented in C (`c/src/shief_bridge.c`).

  Code that runs in WASM links only the C runtime, so most of `Init`'s `String` and `Nat`
  functions are unavailable; these cover what the examples need.
-/
namespace Shief.Runtime

/-- `s ++ toString v` with compact number formatting (at most 3 decimals), in place
    when `s` is exclusive. Handy for building SVG path data. -/
@[extern "shief_str_append_num"]
opaque appendNum (s : String) (v : Float) : String

/-- The text before the first `'\n'` (the whole string when there is none). -/
@[extern "shief_str_first_line"]
opaque firstLine (s : @& String) : String

/-- The text after the first `'\n'` (`""` when there is none). -/
@[extern "shief_str_after_first_line"]
opaque afterFirstLine (s : @& String) : String

end Shief.Runtime
