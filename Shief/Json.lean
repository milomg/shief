-- Not `Lean.Data.Json`: keeps `Std.Internal.Parsec` and other toolchain modules out of WASM bundles.
import Shief.Runtime.Types

namespace Shief

inductive Json where
  | null
  | bool (b : Bool)
  | num  (n : Float)
  | str  (s : String)
  | arr  (xs : Array Json)
  | obj  (fs : Array (String × Json))
  deriving Inhabited

partial def Json.beq : Json → Json → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a == b
  | .str a, .str b => a == b
  | .arr a, .arr b =>
    if a.size != b.size then false
    else Id.run do
      for i in [:a.size] do
        if !Json.beq a[i]! b[i]! then return false
      return true
  | .obj a, .obj b =>
    if a.size != b.size then false
    else Id.run do
      for i in [:a.size] do
        let (k1, v1) := a[i]!
        let (k2, v2) := b[i]!
        if k1 != k2 || !Json.beq v1 v2 then return false
      return true
  | _, _ => false

instance : BEq Json := ⟨Json.beq⟩

namespace Json

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def escapeStr (s : String) : String :=
  let inner := s.foldl (fun acc c =>
    match c with
    | '"'  => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | c =>
      let n := c.toNat
      if n < 0x20 then
        acc ++ "\\u00" ++ String.ofList [hexDigit (n / 16), hexDigit (n % 16)]
      else acc.push c) ""
  "\"" ++ inner ++ "\""

private def renderNum (f : Float) : String :=
  if f.isNaN || f.isInf then "null"
  else
    let s := toString f
    if s.endsWith ".000000" then (s.dropEnd 7).toString
    else if s.contains '.' then
      let rec trim (cs : List Char) : List Char :=
        match cs with
        | '0' :: rest => trim rest
        | '.' :: rest => rest
        | other => other
      String.ofList (trim s.toList.reverse).reverse
    else s

partial def render : Json → String
  | .null => "null"
  | .bool true => "true"
  | .bool false => "false"
  | .num n => renderNum n
  | .str s => escapeStr s
  | .arr xs =>
    let parts := xs.toList.map render
    "[" ++ ",".intercalate parts ++ "]"
  | .obj fs =>
    let parts := fs.toList.map fun (k, v) => escapeStr k ++ ":" ++ render v
    "{" ++ ",".intercalate parts ++ "}"

instance : ToString Json := ⟨render⟩

def get? (j : Json) (key : String) : Option Json :=
  match j with
  | .obj fs => (fs.find? (·.1 == key)).map (·.2)
  | _ => none

def str? : Json → Option String | .str s => some s | _ => none
def bool? : Json → Option Bool | .bool b => some b | _ => none
def num? : Json → Option Float | .num n => some n | _ => none
def arr? : Json → Option (Array Json) | .arr xs => some xs | _ => none
def obj? : Json → Option (Array (String × Json)) | .obj fs => some fs | _ => none

def u32? : Json → Option UInt32
  | .num n => if n >= 0.0 && n <= 4294967295.0 then some n.toUInt32 else none
  | _ => none

def i32? : Json → Option Int32
  | .num n => some n.toInt32
  | _ => none

private structure PState where
  bs  : ByteArray
  pos : Nat

private abbrev P := ExceptT String (StateM PState)

private def peek? : P (Option UInt8) := do
  let st ← get
  if h : st.pos < st.bs.size then return some st.bs[st.pos]
  else return none

private def bump : P UInt8 := do
  let st ← get
  if h : st.pos < st.bs.size then
    let b := st.bs[st.pos]
    set { st with pos := st.pos + 1 }
    return b
  else throw "unexpected end of JSON"

private partial def skipWs : P Unit := do
  match ← peek? with
  | some 0x20 | some 0x09 | some 0x0A | some 0x0D =>
    discard bump; skipWs
  | _ => pure ()

private def expectByte (b : UInt8) (msg : String) : P Unit := do
  let got ← bump
  if got != b then throw msg

private def expectAscii (s : String) : P Unit := do
  for b in s.toUTF8.toList do
    expectByte b s!"expected '{s}'"

private def hexVal (b : UInt8) : P Nat := do
  if b >= 48 && b <= 57 then return (b - 48).toNat
  else if b >= 65 && b <= 70 then return (b - 55).toNat
  else if b >= 97 && b <= 102 then return (b - 87).toNat
  else throw "invalid hex escape in JSON string"

private def parseHex4 : P Nat := do
  let a ← hexVal (← bump)
  let b ← hexVal (← bump)
  let c ← hexVal (← bump)
  let d ← hexVal (← bump)
  return (a <<< 12) ||| (b <<< 8) ||| (c <<< 4) ||| d

private partial def parseString : P String := do
  expectByte 0x22 "expected '\"'"
  let mut out := ByteArray.empty
  let mut done := false
  while !done do
    let b ← bump
    if b == 0x22 then
      done := true
    else if b == 0x5C then
      let esc ← bump
      match esc with
      | 0x22 => out := out.push 0x22
      | 0x5C => out := out.push 0x5C
      | 0x2F => out := out.push 0x2F
      | 0x62 => out := out.push 0x08
      | 0x66 => out := out.push 0x0C
      | 0x6E => out := out.push 0x0A
      | 0x72 => out := out.push 0x0D
      | 0x74 => out := out.push 0x09
      | 0x75 =>
        let cp ← parseHex4
        let c := Char.ofNat cp
        out := out ++ (String.singleton c).toUTF8
      | _ => throw "invalid escape sequence in JSON string"
    else if b < 0x20 then
      throw "unescaped control character in JSON string"
    else
      out := out.push b
  match String.fromUTF8? out with
  | some s => return s
  | none => throw "invalid UTF-8 in JSON string"

private def pow10 (n : Nat) : Float := Id.run do
  let mut acc : Float := 1.0
  let mut base : Float := 10.0
  let mut e := n
  while e > 0 do
    if e % 2 == 1 then acc := acc * base
    base := base * base
    e := e / 2
  return acc

private partial def parseNumber : P Float := do
  let mut neg := false
  if (← peek?) == some 0x2D then
    discard bump; neg := true
  let mut intPart : Float := 0.0
  let mut digits := 0
  let mut looping := true
  while looping do
    match ← peek? with
    | some b =>
      if b >= 48 && b <= 57 then
        discard bump
        intPart := intPart * 10.0 + Float.ofNat (b - 48).toNat
        digits := digits + 1
      else looping := false
    | none => looping := false
  if digits == 0 then throw "invalid JSON number"
  let mut val := intPart
  if (← peek?) == some 0x2E then
    discard bump
    let mut frac : Float := 0.0
    let mut fdigits := 0
    let mut fl := true
    while fl do
      match ← peek? with
      | some b =>
        if b >= 48 && b <= 57 then
          discard bump
          frac := frac * 10.0 + Float.ofNat (b - 48).toNat
          fdigits := fdigits + 1
        else fl := false
      | none => fl := false
    if fdigits == 0 then throw "invalid JSON fraction"
    val := val + frac / pow10 fdigits
  match ← peek? with
  | some 0x65 | some 0x45 =>
    discard bump
    let mut expNeg := false
    match ← peek? with
    | some 0x2D => discard bump; expNeg := true
    | some 0x2B => discard bump
    | _ => pure ()
    let mut exp : Nat := 0
    let mut edigits := 0
    let mut el := true
    while el do
      match ← peek? with
      | some b =>
        if b >= 48 && b <= 57 then
          discard bump
          exp := exp * 10 + (b - 48).toNat
          edigits := edigits + 1
        else el := false
      | none => el := false
    if edigits == 0 then throw "invalid JSON exponent"
    let scale := pow10 exp
    val := if expNeg then val / scale else val * scale
  | _ => pure ()
  return if neg then -val else val

private partial def parseValue : P Json := do
  skipWs
  match ← peek? with
  | some 0x6E => expectAscii "null"; return .null
  | some 0x74 => expectAscii "true"; return .bool true
  | some 0x66 => expectAscii "false"; return .bool false
  | some 0x22 => return .str (← parseString)
  | some 0x5B =>
    discard bump
    skipWs
    if (← peek?) == some 0x5D then discard bump; return .arr #[]
    let mut xs := #[]
    let mut more := true
    while more do
      xs := xs.push (← parseValue)
      skipWs
      match ← peek? with
      | some 0x2C => discard bump
      | some 0x5D => discard bump; more := false
      | _ => throw "expected ',' or ']' in JSON array"
    return .arr xs
  | some 0x7B =>
    discard bump
    skipWs
    if (← peek?) == some 0x7D then discard bump; return .obj #[]
    let mut fs := #[]
    let mut more := true
    while more do
      skipWs
      let k ← parseString
      skipWs
      expectByte 0x3A "expected ':' in JSON object"
      let v ← parseValue
      fs := fs.push (k, v)
      skipWs
      match ← peek? with
      | some 0x2C => discard bump
      | some 0x7D => discard bump; more := false
      | _ => throw "expected ',' or '}' in JSON object"
    return .obj fs
  | some b =>
    if b == 0x2D || (b >= 48 && b <= 57) then return .num (← parseNumber)
    else throw "unexpected character in JSON"
  | none => throw "unexpected end of JSON"

def parse (s : String) : Except String Json :=
  let (r, st) := (do let v ← parseValue; skipWs; pure v).run { bs := s.toUTF8, pos := 0 }
  match r with
  | .error e => .error e
  | .ok v => if st.pos == st.bs.size then .ok v else .error "trailing data after JSON value"

end Json

class ToJson (α : Type) where
  toJson : α → Json

class FromJson (α : Type) where
  fromJson? : Json → Except String α

instance : ToJson Json := ⟨id⟩
instance : FromJson Json := ⟨.ok⟩
instance : ToJson String := ⟨Json.str⟩
instance : FromJson String := ⟨fun j => match j with | .str s => .ok s | _ => .error "expected string"⟩
instance : ToJson Bool := ⟨Json.bool⟩
instance : FromJson Bool := ⟨fun j => match j with | .bool b => .ok b | _ => .error "expected bool"⟩
instance : ToJson Float := ⟨Json.num⟩
instance : FromJson Float := ⟨fun j => match j with | .num n => .ok n | _ => .error "expected number"⟩
instance : ToJson UInt32 := ⟨fun n => Json.num (Float.ofNat n.toNat)⟩
instance : FromJson UInt32 := ⟨fun j => match j.u32? with | some n => .ok n | none => .error "expected UInt32"⟩
instance : ToJson Int32 := ⟨fun n => Json.num (if n < 0 then -(Float.ofNat (-n).toInt.toNat) else Float.ofNat n.toInt.toNat)⟩
instance : FromJson Int32 := ⟨fun j => match j.i32? with | some n => .ok n | none => .error "expected Int32"⟩
instance : ToJson Nat := ⟨fun n => Json.num (Float.ofNat n)⟩
instance : FromJson Nat := ⟨fun j => match j.u32? with | some n => .ok n.toNat | none => .error "expected Nat"⟩
instance {α : Type} [ToJson α] : ToJson (Option α) := ⟨fun | none => .null | some a => ToJson.toJson a⟩
instance {α : Type} [FromJson α] : FromJson (Option α) := ⟨fun
  | .null => .ok none
  | j => some <$> FromJson.fromJson? j⟩
instance {α : Type} [ToJson α] : ToJson (Array α) := ⟨fun xs => .arr (xs.map ToJson.toJson)⟩
instance {α : Type} [FromJson α] : FromJson (Array α) := ⟨fun
  | .arr xs => xs.mapM FromJson.fromJson?
  | _ => .error "expected JSON array"⟩

def Json.fieldAs? {α : Type} [FromJson α] (j : Json) (key : String) : Except String α :=
  match j.get? key with
  | some v => FromJson.fromJson? v
  | none => .error s!"missing JSON field '{key}'"

end Shief
