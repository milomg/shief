import Lean
import Shief.Effect

declare_syntax_cat shiefEvent (behavior := symbol)
syntax (priority := high) &"mount" : shiefEvent
syntax (priority := high) &"unmount" : shiefEvent
syntax (priority := high) &"posedge " term : shiefEvent
syntax (priority := high) &"negedge " term : shiefEvent
syntax (priority := high) &"msg " term : shiefEvent
syntax (priority := high) "while " term : shiefEvent
syntax term : shiefEvent

syntax shiefOnArm := "| " shiefEvent,+ " => " term

syntax "on! " term " => " shiefOnArm+ : term

namespace Shief.On
open Lean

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
    let mut steps : Array Term := #[]
    let mut i := 0
    for arm in arms do
      match arm with
      | `(shiefOnArm| | $evs,* => $body) =>
        let adding : Term := ⟨mkNode choiceKind #[← `(Array.push acc $body), ← `(Shief.On.append acc $body)]⟩
        let alone ← match evs.getElems with
          | #[ev] => match ev with
            | `(shiefEvent| msg $p) =>
              some <$> `(match m, cur with | some ($p), $pat => $adding | _, _ => acc)
            | `(shiefEvent| while $c) =>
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

example : Shief.Wire (Nat × Nat) Unit := on! (a, b) => | posedge a > b => #[]

