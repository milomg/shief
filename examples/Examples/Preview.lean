import Examples.Widgets
import ShiefStudio

namespace Examples.Preview
open Shief Examples.Widgets

inductive Msg where
  | inc | reset

def counter : App UInt32 Msg where
  init := 0
  update
    | .inc, n => n + 1
    | .reset, _ => 0
  view := html! n =>
    <div class:big={n >= 5}>
      <button type="button" on:click={.inc}>"Clicked " {n} " times"</button>
      <button type="button" on:click={.reset}>"Reset"</button>
    </div>

#preview counter

#preview App.run { init := {}, update := TodoList.update, view := TodoList.view : App TodoList.Model TodoList.Msg } TodoList.css

#preview badge at (12 : UInt32)

end Examples.Preview
