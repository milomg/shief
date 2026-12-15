import Shief.Html
import Shief.Std

namespace TestApps.Editable
open Shief

inductive Msg where
  | edit | draft (s : String) | cancel | save | settled

structure Model where
  draft : Option String := none
  saved : Bool := false
  deriving Inhabited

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
  on := on! (_, s) =>
    | posedge s.saved => after 1500 .settled

end TestApps.Editable

