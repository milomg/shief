import Shief.Html
import Shief.Std

namespace TestApps.Contexts
open Shief

initialize a : Context Nat ← Context.new 0
initialize b : Context Nat ← Context.new 0
initialize c : Context Nat ← Context.new 0

structure Seen where
  a : Nat := 0
  b : Nat := 0
  c : Nat := 0
  deriving BEq, Inhabited

inductive Msg where | inc

abbrev Reads := Wire (Nat × Seen) Msg

def readA : Reads := a.read fun v s => { s with a := v }
def takeA : Reads := a.take (fun _ => ()) fun v s => { s with a := v }
def readB : Reads := b.read fun v s => { s with b := v }
def readC : Reads := c.read fun v s => { s with c := v }

def box (on : Reads) (view : View (Nat × Seen) Msg) : Component Nat Seen Msg Msg :=
  { init _ := {}, on, view }

def probe (name : String) (on : Reads) : Component Nat Seen Msg Msg :=
  box (on ++ Wire.onChange id fun (p, s) => { fn := "record", args := #[name, p, s.a, s.b, s.c] })
    (html! (p, _) => <i>{p}</i>)

def diamond := box (readA ++ b.provide (·.2.a * 10)) (html! _ =>
  <div><Mount component={probe "diamond" (takeA ++ readB)} props={0}/></div>)

def nested := box (readA ++ b.provide (·.2.a * 10)) (html! _ =>
  <div><Mount component={box (readA ++ c.provide (·.2.a * 100)) (html! _ =>
    <div><Mount component={probe "nested" (readB ++ readC)} props={0}/></div>)} props={0}/></div>)

def again := box (readA ++ b.provide (·.2.a * 10)) (html! _ =>
  <div><Mount component={box (readA ++ a.provide (·.2.a + 1)) (html! _ =>
    <div><Mount component={box (readA ++ a.provide (·.2.a + 1)) (html! _ =>
      <div><Mount component={probe "again" (takeA ++ readB)} props={0}/></div>)} props={0}/></div>)} props={0}/></div>)

def passed := box readA (html! (_, s) =>
  <div><Mount component={probe "passed" takeA} props={s.a}/></div>)

def odd := box readA (html! (_, s) =>
  <div id="odd"><Show when={s.a % 2 == 1}><Mount component={probe "odd" takeA} props={0}/></Show></div>)

def top : Component Unit Nat Msg Msg where
  init _ := 1
  update | .inc, _, n => n + 1
  on := a.provide (·.2)
  view := html! _ =>
    <main>
      <button id="inc" type="button" on:click={.inc}>"Inc"</button>
      <Mount component={diamond} props={0}/>
      <Mount component={nested} props={0}/>
      <Mount component={again} props={0}/>
      <Mount component={passed} props={0}/>
      <Mount component={odd} props={0}/>
    </main>

initialize App.run {
  init := (), update := fun _ _ => ()
  view := html! s => <div><Mount component={top} props={s}/></div> : App Unit Msg }

end TestApps.Contexts
