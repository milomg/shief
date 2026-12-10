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

/-! Parsing: plain recursion over the bytes, one result type, no monad stack. -/

private inductive R where
  | ok  (v : Json) (i : Nat)
  | err (msg : String)

private instance : Inhabited R := ⟨.err ""⟩

/-- The byte at `i`, or 0 past the end (0 never starts or continues a JSON token). -/
@[inline] private def byteAt (bs : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs[i] else 0

private partial def skipWs (bs : ByteArray) (i : Nat) : Nat :=
  let b := byteAt bs i
  if b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D then skipWs bs (i + 1) else i

private partial def skipDigits (bs : ByteArray) (i : Nat) : Nat :=
  let b := byteAt bs i
  if b >= 0x30 && b <= 0x39 then skipDigits bs (i + 1) else i

private partial def digitsToFloat (bs : ByteArray) (i stop : Nat) (acc : Float) : Float :=
  if i < stop then digitsToFloat bs (i + 1) stop (acc * 10.0 + (byteAt bs i - 0x30).toFloat)
  else acc

/-- Exponent digits, saturating: anything past 9999 is ±infinity or 0 anyway. -/
private partial def digitsToExp (bs : ByteArray) (i stop : Nat) (acc : Nat) : Nat :=
  if i < stop then
    digitsToExp bs (i + 1) stop (if acc < 10000 then acc * 10 + (byteAt bs i - 0x30).toNat else acc)
  else acc

private def pow10 (n : Nat) : Float := Id.run do
  let mut acc : Float := 1.0
  let mut base : Float := 10.0
  let mut e := n
  while e > 0 do
    if e % 2 == 1 then acc := acc * base
    base := base * base
    e := e / 2
  return acc

/-- `bs[i] = '-'` or a digit. All digits form one mantissa, then a single scale by 10^k
(exact, so correctly rounded, for up to 15 significant digits and |k| ≤ 22). -/
private def parseNumber (bs : ByteArray) (i : Nat) : R :=
  let neg := byteAt bs i == 0x2D
  let i0 := if neg then i + 1 else i
  let i1 := skipDigits bs i0
  if i1 == i0 then .err "invalid JSON number" else
  let hasFrac := byteAt bs i1 == 0x2E
  let i2 := if hasFrac then skipDigits bs (i1 + 1) else i1
  if hasFrac && i2 == i1 + 1 then .err "invalid JSON fraction" else
  let m := digitsToFloat bs i0 i1 0.0
  let m := if hasFrac then digitsToFloat bs (i1 + 1) i2 m else m
  let fracDigits := if hasFrac then i2 - (i1 + 1) else 0
  let e := byteAt bs i2
  let (expNeg, ex, stop) :=
    if e == 0x65 || e == 0x45 then
      let s := byteAt bs (i2 + 1)
      let j := if s == 0x2D || s == 0x2B then i2 + 2 else i2 + 1
      let k := skipDigits bs j
      (s == 0x2D, if k == j then none else some (digitsToExp bs j k 0), k)
    else (false, some 0, i2)
  match ex with
  | none => .err "invalid JSON exponent"
  | some ex =>
    let v :=
      if expNeg then m / pow10 (ex + fracDigits)
      else if ex >= fracDigits then m * pow10 (ex - fracDigits)
      else m / pow10 (fracDigits - ex)
    .ok (.num (if neg then -v else v)) stop

@[inline] private def hexVal (b : UInt8) : UInt32 :=
  if b >= 0x30 && b <= 0x39 then (b - 0x30).toUInt32
  else if b >= 0x41 && b <= 0x46 then (b - 0x37).toUInt32
  else if b >= 0x61 && b <= 0x66 then (b - 0x57).toUInt32
  else 16

/-- The four hex digits at `i`, or `none`. -/
private def hex4 (bs : ByteArray) (i : Nat) : Option UInt32 :=
  let a := hexVal (byteAt bs i)
  let b := hexVal (byteAt bs (i + 1))
  let c := hexVal (byteAt bs (i + 2))
  let d := hexVal (byteAt bs (i + 3))
  if a < 16 && b < 16 && c < 16 && d < 16 then some ((a <<< 12) ||| (b <<< 8) ||| (c <<< 4) ||| d)
  else none

private def pushUtf8 (out : ByteArray) (c : UInt32) : ByteArray :=
  let cont (s : UInt32) : UInt8 := ((0x80 : UInt32) ||| ((c >>> s) &&& 0x3F)).toUInt8
  if c < 0x80 then out.push c.toUInt8
  else if c < 0x800 then (out.push ((0xC0 : UInt32) ||| (c >>> 6)).toUInt8).push (cont 0)
  else if c < 0x10000 then ((out.push ((0xE0 : UInt32) ||| (c >>> 12)).toUInt8).push (cont 6)).push (cont 0)
  else (((out.push ((0xF0 : UInt32) ||| (c >>> 18)).toUInt8).push (cont 12)).push (cont 6)).push (cont 0)

/-- `\u` escape whose digits start at `i`: a code point (surrogate pairs joined, a lone
surrogate becomes U+FFFD) and the index after it. -/
private def unicodeEscape (bs : ByteArray) (i : Nat) : Option (UInt32 × Nat) :=
  match hex4 bs i with
  | none => none
  | some hi =>
    if hi >= 0xD800 && hi <= 0xDBFF && byteAt bs (i + 4) == 0x5C && byteAt bs (i + 5) == 0x75 then
      match hex4 bs (i + 6) with
      | some lo =>
        if lo >= 0xDC00 && lo <= 0xDFFF then
          some ((0x10000 : UInt32) + ((hi - 0xD800) <<< 10) + (lo - 0xDC00), i + 10)
        else some (0xFFFD, i + 4)
      | none => some (0xFFFD, i + 4)
    else if hi >= 0xD800 && hi <= 0xDFFF then some (0xFFFD, i + 4)
    else some (hi, i + 4)

/-- String body from `i` (just past the opening quote); unescaped runs are copied whole. -/
private partial def parseStringFrom (bs : ByteArray) (i : Nat) (start : Nat) (out : ByteArray) : R :=
  if h : i < bs.size then
    let b := bs[i]
    if b == 0x22 then
      match String.fromUTF8? (bs.copySlice start out out.size (i - start)) with
      | some s => .ok (.str s) (i + 1)
      | none => .err "invalid UTF-8 in JSON string"
    else if b == 0x5C then
      let out := bs.copySlice start out out.size (i - start)
      let e := byteAt bs (i + 1)
      let simple : UInt8 :=
        match e with
        | 0x22 => 0x22 | 0x5C => 0x5C | 0x2F => 0x2F
        | 0x62 => 0x08 | 0x66 => 0x0C | 0x6E => 0x0A | 0x72 => 0x0D | 0x74 => 0x09
        | _ => 0
      if simple != 0 then parseStringFrom bs (i + 2) (i + 2) (out.push simple)
      else if e == 0x75 then
        match unicodeEscape bs (i + 2) with
        | some (c, j) => parseStringFrom bs j j (pushUtf8 out c)
        | none => .err "invalid hex escape in JSON string"
      else if i + 1 < bs.size then .err "invalid escape sequence in JSON string"
      else .err "unexpected end of JSON"
    else if b < 0x20 then .err "unescaped control character in JSON string"
    else parseStringFrom bs (i + 1) start out
  else .err "unexpected end of JSON"

/-- A string whose opening quote is at `i`. -/
@[inline] private def parseString (bs : ByteArray) (i : Nat) : R :=
  if byteAt bs i == 0x22 then parseStringFrom bs (i + 1) (i + 1) .empty
  else if i < bs.size then .err "expected '\"'"
  else .err "unexpected end of JSON"

/-- The ASCII word `w` at `i`. -/
private def word (bs : ByteArray) (i : Nat) (w : String) (v : Json) : R :=
  let ws := w.toUTF8
  if (List.range ws.size).all (fun k => byteAt bs (i + k) == ws[k]!) then .ok v (i + ws.size)
  else .err s!"expected '{w}'"

mutual

private partial def parseValue (bs : ByteArray) (i : Nat) : R :=
  let i := skipWs bs i
  if h : i < bs.size then
    match bs[i] with
    | 0x22 => parseString bs i
    | 0x5B =>
      let j := skipWs bs (i + 1)
      if byteAt bs j == 0x5D then .ok (.arr #[]) (j + 1) else parseArray bs j #[]
    | 0x7B =>
      let j := skipWs bs (i + 1)
      if byteAt bs j == 0x7D then .ok (.obj #[]) (j + 1) else parseObject bs j #[]
    | 0x6E => word bs i "null" .null
    | 0x74 => word bs i "true" (.bool true)
    | 0x66 => word bs i "false" (.bool false)
    | b =>
      if b == 0x2D || (b >= 0x30 && b <= 0x39) then parseNumber bs i
      else .err "unexpected character in JSON"
  else .err "unexpected end of JSON"

/-- Elements from `i` (after `[` or `,`). -/
private partial def parseArray (bs : ByteArray) (i : Nat) (xs : Array Json) : R :=
  match parseValue bs i with
  | .ok v j =>
    let j := skipWs bs j
    match byteAt bs j with
    | 0x2C => parseArray bs (j + 1) (xs.push v)
    | 0x5D => .ok (.arr (xs.push v)) (j + 1)
    | _ => .err "expected ',' or ']' in JSON array"
  | r => r

/-- Members from `i` (after `{` or `,`). -/
private partial def parseObject (bs : ByteArray) (i : Nat) (fs : Array (String × Json)) : R :=
  match parseString bs (skipWs bs i) with
  | .ok (.str k) j =>
    let j := skipWs bs j
    if byteAt bs j != 0x3A then .err "expected ':' in JSON object" else
    match parseValue bs (j + 1) with
    | .ok v j =>
      let j := skipWs bs j
      match byteAt bs j with
      | 0x2C => parseObject bs (j + 1) (fs.push (k, v))
      | 0x7D => .ok (.obj (fs.push (k, v))) (j + 1)
      | _ => .err "expected ',' or '}' in JSON object"
    | r => r
  | .ok _ _ => .err "expected '\"'"
  | r => r

end

def parse (s : String) : Except String Json :=
  let bs := s.toUTF8
  match parseValue bs 0 with
  | .ok v i => if skipWs bs i == bs.size then .ok v else .error "trailing data after JSON value"
  | .err e => .error e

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
