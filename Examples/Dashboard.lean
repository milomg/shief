import Examples.Widgets

/-! Two counters and a todo list, each a component whose model the dashboard keeps; the dashboard shows
what it works out from them. -/

namespace Examples.Dashboard
open Shief Examples.Widgets

structure Model where
  apples : UInt32 := 0
  pears  : UInt32 := 0
  big    : Bool := false
  list   : TodoList.Model := {}
  deriving Inhabited

inductive Msg where
  | apples (m : Counter.Msg) | pears (m : Counter.Msg) | toggleBig | list (m : TodoList.Msg)

def update : Msg → Model → Model
  | .apples m, s => { s with apples := Counter.update 1 m s.apples }
  | .pears m, s => { s with pears := Counter.update (if s.big then 10 else 1) m s.pears }
  | .toggleBig, s => { s with big := !s.big }
  | .list m, s => { s with list := TodoList.update m s.list }

def Model.total (s : Model) : UInt32 := s.apples + s.pears

def view : View Model Msg := html! s =>
  <main id="dash">
    <p>
      "Total: "<span id="total">{s.total}</span>
      <Show when={s.total % 2 == 0}><span id="even-badge" class="badge">"even"</span></Show>
      " · Todos: "<span id="todo-count">{s.list.items.size.toUInt32}</span>
    </p>
    <button id="big" type="button" on:click={.toggleBig}>"Toggle step"</button>
    <div id="apples"><Mount view={Counter.view} state={("Apples", s.apples)} msg={Msg.apples}/></div>
    <div id="pears"><Mount view={Counter.view} state={("Pears", s.pears)} msg={Msg.pears}/></div>
    <div id="list"><Mount view={TodoList.view} state={s.list} msg={Msg.list}/></div>
  </main>

initialize App.run {
  init := fun _ => {}, update, view
  : App Model Msg } (css := "
#dash { background: #fff; border-radius: 10px; padding: 24px; box-shadow: 0 2px 12px rgba(0,0,0,.08); }
#dash > div { margin-top: 16px; }" ++ Counter.css ++ badgeCss ++ TodoList.css)

end Examples.Dashboard
