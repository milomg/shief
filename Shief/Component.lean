import Shief.Runtime.Types
import Shief.Runtime.Host

namespace Shief

structure Context (α : Type) where
  default : α

/-- Reducible so typeclasses and shapes see `α`. -/
abbrev Context.Ty {α : Type} (_ : Context α) : Type := α

/-- Markers so `<Comp>`, `use Store`, etc. resolve through Lean's name resolution and go-to-definition. -/
structure CompMarker where
structure TemplateMarker where
structure SharedMarker where

structure Signal (σ α : Type) where
  read  : σ → α
  write : σ → α → σ

@[inline] def Signal.get {σ α : Type} (s : Signal σ α) : StateT σ BaseIO α :=
  fun st => pure (s.read st, st)

@[inline] def Signal.set {σ α : Type} (s : Signal σ α) (v : α) : StateT σ BaseIO Unit :=
  fun st => pure ((), s.write st v)

@[inline] def Signal.modify {σ α : Type} (s : Signal σ α) (f : α → α) : StateT σ BaseIO Unit :=
  fun st => pure ((), s.write st (f (s.read st)))

structure ReadOnly (σ α : Type) where
  read : σ → α

@[inline] def ReadOnly.get {σ α : Type} (r : ReadOnly σ α) : StateT σ BaseIO α :=
  fun st => pure (r.read st, st)

structure SharedSig (σ α : Type) where
  readIO   : BaseIO α
  writeIO  : α → BaseIO Unit
  modifyIO : (α → α) → BaseIO Unit

@[inline] def SharedSig.get {σ α : Type} (s : SharedSig σ α) : StateT σ BaseIO α :=
  fun st => do pure (← s.readIO, st)

@[inline] def SharedSig.set {σ α : Type} (s : SharedSig σ α) (v : α) : StateT σ BaseIO Unit :=
  fun st => do s.writeIO v; pure ((), st)

@[inline] def SharedSig.modify {σ α : Type} (s : SharedSig σ α) (f : α → α) : StateT σ BaseIO Unit :=
  fun st => do s.modifyIO f; pure ((), st)

structure SharedRo (σ α : Type) where
  readIO : BaseIO α

@[inline] def SharedRo.get {σ α : Type} (s : SharedRo σ α) : StateT σ BaseIO α :=
  fun st => do pure (← s.readIO, st)

structure Var (σ α : Type) where
  read  : σ → α
  write : σ → α → σ
  mod   : σ → (α → α) → σ

@[inline] def Var.get {σ α : Type} (v : Var σ α) : StateT σ BaseIO α :=
  fun st => pure (v.read st, st)

@[inline] def Var.set {σ α : Type} (v : Var σ α) (x : α) : StateT σ BaseIO Unit :=
  fun st => pure ((), v.write st x)

@[inline] def Var.modify {σ α : Type} (v : Var σ α) (f : α → α) : StateT σ BaseIO Unit :=
  fun st => pure ((), v.mod st f)

structure Emitter (σ α : Type) where
  send : α → StateT σ BaseIO Unit

@[inline] def Emitter.emit {σ α : Type} (e : Emitter σ α) (v : α) : StateT σ BaseIO Unit :=
  e.send v

structure UnitEmitter (σ : Type) where
  send : StateT σ BaseIO Unit

@[inline] def UnitEmitter.emit {σ : Type} (e : UnitEmitter σ) : StateT σ BaseIO Unit :=
  e.send

structure Ref (σ : Type) where
  read : σ → NodeRef

@[inline] def Ref.get {σ : Type} (r : Ref σ) : StateT σ BaseIO NodeRef :=
  fun st => pure (r.read st, st)

structure SharedSignal (α : Type) where
  get    : BaseIO α
  set    : α → BaseIO Unit
  modify : (α → α) → BaseIO Unit

structure SharedMemo (α : Type) where
  get : BaseIO α

structure SharedVar (α : Type) where
  get    : BaseIO α
  set    : α → BaseIO Unit
  modify : (α → α) → BaseIO Unit

class EventHandler (σ α β : Type) where
  dispatch : β → BaseIO α → StateT σ BaseIO Unit

instance {σ α : Type} : EventHandler σ α (StateT σ BaseIO Unit) where
  dispatch act _ := act

instance {σ α : Type} : EventHandler σ α (α → StateT σ BaseIO Unit) where
  dispatch act read := fun st => do act (← read) st

class PayloadHandler (σ α β : Type) where
  deliver : β → α → StateT σ BaseIO Unit

instance {σ α : Type} : PayloadHandler σ α (StateT σ BaseIO Unit) where
  deliver act _ := act

instance {σ α : Type} : PayloadHandler σ α (α → StateT σ BaseIO Unit) where
  deliver act v := act v

end Shief
