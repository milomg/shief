import Shief.Html

/-! Components shared by the examples. One whose parent should own its state has a `Model`, `Msg`, `update`
and `view`, and the parent keeps the model (`Counter`, `TodoList`); one without state is a function
returning a view, its slots views of the parent's state. One that keeps its state to itself is a
`Component` (`Examples/Editable.lean`). -/

namespace Examples.Widgets
open Shief

/-- A number, highlighted from 10. -/
def badge {μ : Type} : View UInt32 μ := html! n =>
  <span class="badge" class:big={n >= 10}>{n}</span>

def badgeCss : String := "
.badge { padding: 1px 8px; border-radius: 999px; background: #e5e7eb; font-size: 12px; }
.badge.big { background: #2563eb; color: #fff; }"

namespace Counter

inductive Msg where
  | inc | dec

def update (step : UInt32) : Msg → UInt32 → UInt32
  | .inc, c => c + step
  | .dec, c => if c > step then c - step else 0

def css : String := "
.counter { display: flex; align-items: center; gap: 10px; }
.counter h3 { margin: 0; width: 70px; font-size: 16px; }
.count { min-width: 2ch; font-weight: 600; }"

/-- A label and a count. -/
def view : View (String × UInt32) Msg := html! s =>
  <div class="counter">
    <h3>{s.1}</h3>
    <span class="count">{s.2}</span>
    <button class="inc" type="button" on:click={.inc}>"+"</button>
    <button class="dec" type="button" on:click={.dec}>"-"</button>
    <Mount view={badge} state={s.2}/>
  </div>

end Counter

namespace TodoList

structure Todo where
  id    : UInt32
  title : String
  done  : Bool
  deriving BEq, Inhabited

structure Model where
  draft  : String := ""
  items  : Array Todo := #[]
  nextId : UInt32 := 1
  deriving Inhabited

inductive Msg where
  | draft (s : String) | add | toggle (id : UInt32) (on : Bool) | remove (id : UInt32) | sort

def update : Msg → Model → Model
  | .draft d, s => { s with draft := d }
  | .add, s => if s.draft == "" then s
    else { s with items := s.items.push ⟨s.nextId, s.draft, false⟩, nextId := s.nextId + 1, draft := "" }
  | .toggle id on, s => { s with items := s.items.map fun t => if t.id == id then { t with done := on } else t }
  | .remove id, s => { s with items := s.items.filter (·.id != id) }
  -- Open todos first: rows are keyed by `id`, so only the rows that move touch the DOM
  | .sort, s => { s with items := s.items.filter (!·.done) ++ s.items.filter (·.done) }

def css : String := "
.todos ul { padding-left: 0; list-style: none; }
.todos li.done span { text-decoration: line-through; color: #9ca3af; }"

def view : View Model Msg := html! s =>
  <div class="todos">
    <input class="draft" type="text" prop:value={s.draft} on:input={.draft ev.value} />
    <button class="add" type="button" on:click={.add}>"Add"</button>
    <button class="sort" type="button" on:click={.sort}>"Open first"</button>
    <ul>
      <For each={s.items} key={t.id} as=t>
        <li class:done={t.done}>
          <input type="checkbox" prop:checked={t.done} on:change={.toggle t.id ev.checked} />
          <span>{t.title}</span>
          <button class="rm" type="button" on:click={.remove t.id}>"×"</button>
        </li>
      </For>
    </ul>
  </div>

end TodoList

section
variable {σ μ : Type}

/-- A card with a title, `actions` in its header and `body` below, folded away while `isOpen` is false. -/
def card (title : σ → String) (isOpen : σ → Bool) (fold : σ → μ) (actions body : View σ μ) : View σ μ := html! s =>
  <div class="card">
    <header>
      <h3>{title s}</h3>
      <Mount view={actions}/>
      <button class="fold" type="button" on:click={fold s}>{if isOpen s then "−" else "+"}</button>
    </header>
    <Show when={isOpen s}>
      <div class="card-body"><Mount view={body}/></div>
    </Show>
  </div>

/-- A card with an introduction above `body`, and `tools` among its actions. -/
def panel (heading : σ → String) (isOpen : σ → Bool) (fold : σ → μ) (tools body : View σ μ) : View σ μ :=
  let inner : View σ μ := html! s => <span><p class="intro">"Panel"</p><Mount view={body}/></span>
  html! s => <div class="panel"><Mount view={card heading isOpen fold tools inner}/></div>

/-- The items of a list, each shown by `item` with the part of the state it reads, `part s x`, and a count;
`empty` when there are none. (A row's state is worked out from the item and `s`, so items are compared
by `PropsEq` to skip unchanged rows.) -/
def dataList {α δ κ : Type} [BEq κ] [Hashable κ] [PropsEq α] [PropsEq δ]
    (items : σ → Array α) (key : α → κ) (part : σ → α → δ) (empty : σ → String) (item : View (α × δ) μ) :
    View σ μ := html! s =>
  <div class="data-list">
    <p class="count">{(items s).size.toUInt32}</p>
    <Show when={(items s).isEmpty}><p class="empty">{empty s}</p></Show>
    <ul>
      <For each={items s} key={key x} as=x>
        <li class="item"><Mount view={item} state={(x, part s x)}/></li>
      </For>
    </ul>
  </div>

/-- Each item, shown by `item`. -/
def each {α κ : Type} [BEq κ] [Hashable κ] (items : σ → Array α) (key : α → κ) (item : View α μ) :
    View σ μ := html! s =>
  <div class="each">
    <For each={items s} key={key x} as=x><Mount view={item} state={x}/></For>
  </div>

/-- A button per item; `chosen` gets the one clicked. -/
def chips {α κ : Type} [BEq κ] [Hashable κ] (items : σ → Array α) (key : α → κ) (name : α → String)
    (chosen : κ → μ) : View σ μ := html! s =>
  <div class="chips">
    <For each={items s} key={key c} as=c>
      <button class="chip" type="button" on:click={chosen (key c)}>{name c}</button>
    </For>
  </div>

end

end Examples.Widgets
