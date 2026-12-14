import Shief.Html
import Shief.Std

/-! A text edited in place: a component that keeps its state to itself, wherever it is mounted. -/

namespace Examples.Editable
open Shief

inductive Msg where
  | edit | draft (s : String) | cancel | save | settled

structure Model where
  /-- The text being typed, while editing. -/
  draft : Option String := none
  /-- A save was just sent. -/
  saved : Bool := false
  deriving Inhabited

/-- A text edited in place. Whether it is being edited, the draft and the note that it was just saved are
its own state, wherever it is mounted (in a list, one per row): the parent only hears of a save, as
`save p text` for what it gave the component, `p`. -/
def view {π : Type} : View (π × Model) Msg := html! (_, s) =>
  <span class="editable">
    <Match on={s.draft}>
      <Case pat={some d}>
        <span class="editing">
          <input class="draft" type="text" prop:value={d} on:input={.draft ev.value} />
          <button class="save" type="button" on:click={.save}>"save"</button>
          <button class="cancel" type="button" on:click={.cancel}>"cancel"</button>
        </span>
      </Case>
      <Case pat={none}><button class="edit" type="button" on:click={.edit}>"✎"</button></Case>
    </Match>
    <Show when={s.saved}><span class="saved">"saved"</span></Show>
  </span>

def component {π μ : Type} (text : π → String) (save : π → String → μ) : Component π Model Msg μ where
  init _ := {}
  update
    | .edit, p, s => { s with draft := some (text p) }
    | .draft d, _, s => { s with draft := some d }
    | .cancel, _, s => { s with draft := none }
    | .save, _, s => { draft := none, saved := s.draft.isSome }
    | .settled, _, s => { s with saved := false }
  emit
    | .save, p, s => s.draft.map (save p)
    | _, _, _ => none
  view := view
  -- The note goes a moment after it appears; the timer is this instance's, so it goes with it
  on := on! (_, s) =>
    | posedge s.saved => after 1500 .settled

end Examples.Editable
