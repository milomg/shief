/-
  Shief.Runtime.Text — string helpers implemented in C (`c/src/shief_bridge.c`);
  WASM links only the C runtime, so most of `Init`'s `String`/`Nat` functions are unavailable.
-/
namespace Shief.Runtime
-- `s ++ toString v` with compact number formatting (≤ 3 decimals), in place when exclusive.
@[extern "shief_str_append_num"]
opaque appendNum (s : String) (v : Float) : String
@[extern "shief_str_first_line"]
opaque firstLine (s : @& String) : String
@[extern "shief_str_after_first_line"]
opaque afterFirstLine (s : @& String) : String

end Shief.Runtime
