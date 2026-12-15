import Shief.App

namespace Shief

opaque JsRefPointed : NonemptyType
def JsRef : Type := JsRefPointed.type
instance : Nonempty JsRef := JsRefPointed.property

inductive JsVal where
  | null
  | undefined
  | bool (b : Bool)
  | num (v : Float)
  | str (s : String)
  | ref (r : JsRef)
  deriving Inhabited

namespace JsRef
@[extern "shief_js_ref_null"] private opaque nullImpl (_ : Unit) : JsRef
def null : JsRef := nullImpl ()
instance : Inhabited JsRef := ⟨JsRef.null⟩
@[extern "shief_js_ref_id"] opaque id (r : @& JsRef) : UInt32
@[inline] def isNull (r : @& JsRef) : Bool := r.id == 0
instance : BEq JsRef := ⟨fun a b => a.id == b.id⟩
end JsRef

instance : Value JsRef := ⟨fun r => do Runtime.OpBuf.wireU32 7; Runtime.OpBuf.wireU32 r.id⟩

namespace JsVal

@[inline] def nat (n : Nat) : JsVal := .num n.toFloat
@[inline] def u32 (n : UInt32) : JsVal := .num n.toFloat
@[inline] def int (n : Int) : JsVal := .num n.toFloat

instance : Coe Bool JsVal := ⟨JsVal.bool⟩
instance : Coe Float JsVal := ⟨JsVal.num⟩
instance : Coe String JsVal := ⟨JsVal.str⟩
instance : Coe Nat JsVal := ⟨JsVal.nat⟩
instance : Coe UInt32 JsVal := ⟨JsVal.u32⟩
instance : Coe Int JsVal := ⟨JsVal.int⟩
instance : Coe JsRef JsVal := ⟨JsVal.ref⟩
instance {α : Type} [Coe α JsVal] : Coe (Option α) JsVal := ⟨fun | none => .null | some x => x⟩

def asBool? : JsVal → Option Bool
  | .bool b => some b
  | _ => none

def asNum? : JsVal → Option Float
  | .num v => some v
  | _ => none

def asStr? : JsVal → Option String
  | .str s => some s
  | _ => none

def asRef? : JsVal → Option JsRef
  | .ref r => some r
  | _ => none

def asBool (v : JsVal) (default : Bool := false) : Bool := v.asBool?.getD default
def asNum (v : JsVal) (default : Float := 0.0) : Float := v.asNum?.getD default
def asU32 (v : JsVal) (default : UInt32 := 0) : UInt32 := match v with | .num x => x.toUInt32 | _ => default
def asStr (v : JsVal) (default : String := "") : String := v.asStr?.getD default
def asRef (v : JsVal) : JsRef := v.asRef?.getD JsRef.null
def isNullish : JsVal → Bool | .null | .undefined => true | _ => false

end JsVal

namespace Js

@[extern "shief_js_call_op"]
opaque rawOp (op : UInt32) (target : UInt32) (args : @& Array JsVal) : BaseIO (Except String JsVal)

private def unwrap (r : BaseIO (Except String JsVal)) : BaseIO JsVal := do
  match ← r with
  | .ok v => return v
  | .error msg => panic! s!"shief js: {msg}"

private def unwrapRef (r : BaseIO (Except String JsVal)) : BaseIO JsRef :=
  return (← unwrap r).asRef

def global : BaseIO JsRef := unwrapRef (rawOp 0 0 #[])
def document : BaseIO JsRef := unwrapRef (rawOp 0 1 #[])
def root : BaseIO JsRef := unwrapRef (rawOp 0 2 #[])
def currentEvent : BaseIO (Option JsRef) := do
  match ← rawOp 0 3 #[] with
  | .ok (.ref r) => return some r
  | _ => return none
def currentElement : BaseIO (Option JsRef) := do
  match ← rawOp 0 4 #[] with
  | .ok (.ref r) => return some r
  | _ => return none
def newObject : BaseIO JsRef := unwrapRef (rawOp 0 5 #[])
def newArray (items : Array JsVal := #[]) : BaseIO JsRef := unwrapRef (rawOp 0 6 items)

def wire {χ ν : Type} (f : Option ν → Option χ → Option χ → BaseIO (Option (χ → χ))) : Wire χ ν :=
  .one fun _ wake (x, hs) => do
    let pending ← IO.mkRef (none : Option (χ → χ))
    let pull : Hook χ ν := .pull (fun s => do
      match ← pending.swap none with
      | some g => return g s
      | none => return s) (pure ())
    let eff : Hook χ ν := .effect (fun _ m o n => do
      if let some g ← f m o n then
        pending.set (some g)
        wake) (fun _ _ => pure none)
    return (x, hs.push pull |>.push eff)

end Js

namespace JsRef

def get? (r : @& JsRef) (key : JsVal) : BaseIO (Except String JsVal) :=
  Js.rawOp 1 r.id #[key]

def get (r : @& JsRef) (key : JsVal) : BaseIO JsVal := do
  match ← r.get? key with
  | .ok v => return v
  | .error msg => panic! s!"shief js get: {msg}"

def getAt (r : @& JsRef) (i : Nat) : BaseIO JsVal := r.get (JsVal.nat i)

def set? (r : @& JsRef) (key val : JsVal) : BaseIO (Except String Unit) := do
  match ← Js.rawOp 2 r.id #[key, val] with
  | .ok _ => return .ok ()
  | .error msg => return .error msg

def set (r : @& JsRef) (key val : JsVal) : BaseIO Unit := do
  match ← r.set? key val with
  | .ok () => return ()
  | .error msg => panic! s!"shief js set: {msg}"

def call? (r : @& JsRef) (method : String) (args : Array JsVal := #[]) : BaseIO (Except String JsVal) := do
  let mut full := Array.mkEmpty (args.size + 1)
  full := full.push (.str method)
  for a in args do full := full.push a
  Js.rawOp 3 r.id full

def call (r : @& JsRef) (method : String) (args : Array JsVal := #[]) : BaseIO JsVal := do
  match ← r.call? method args with
  | .ok v => return v
  | .error msg => panic! s!"shief js call '{method}': {msg}"

def invoke? (r : @& JsRef) (args : Array JsVal := #[]) : BaseIO (Except String JsVal) := do
  let mut full := Array.mkEmpty (args.size + 1)
  full := full.push .null
  for a in args do full := full.push a
  Js.rawOp 3 r.id full

def invoke (r : @& JsRef) (args : Array JsVal := #[]) : BaseIO JsVal := do
  match ← r.invoke? args with
  | .ok v => return v
  | .error msg => panic! s!"shief js invoke: {msg}"

def new? (r : @& JsRef) (args : Array JsVal := #[]) : BaseIO (Except String JsVal) :=
  Js.rawOp 4 r.id args

def new (r : @& JsRef) (args : Array JsVal := #[]) : BaseIO JsRef := do
  match ← r.new? args with
  | .ok v => return v.asRef
  | .error msg => panic! s!"shief js new: {msg}"

def delete? (r : @& JsRef) (key : JsVal) : BaseIO (Except String Bool) := do
  match ← Js.rawOp 5 r.id #[key] with
  | .ok v => return .ok v.asBool
  | .error msg => return .error msg

def has (r : @& JsRef) (key : JsVal) : BaseIO Bool := do
  match ← Js.rawOp 6 r.id #[key] with
  | .ok v => return v.asBool
  | .error _ => return false

def instanceOf (r ctor : @& JsRef) : BaseIO Bool := do
  match ← Js.rawOp 7 r.id #[.ref ctor] with
  | .ok v => return v.asBool
  | .error _ => return false

def typeOf (r : @& JsRef) : BaseIO String := do
  match ← Js.rawOp 8 r.id #[] with
  | .ok v => return v.asStr
  | .error _ => return "undefined"

def strictEq (r : @& JsRef) (other : JsVal) : BaseIO Bool := do
  match ← Js.rawOp 9 r.id #[other] with
  | .ok v => return v.asBool
  | .error _ => return false

end JsRef
end Shief

