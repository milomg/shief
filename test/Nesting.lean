import Shief.Html
open Shief Template

/-- error: html!: <tr> must be directly in <tbody> or <thead> or <tfoot> -/
#guard_msgs in example : View Unit Unit := html! _ => <table><tr><td>"x"</td></tr></table>

/-- error: html!: <div> cannot be in <p>, which it would close: make the <p> a <div> -/
#guard_msgs in example : View Unit Unit := html! _ => <p><span><div></div></span></p>

/-- error: html!: text cannot be directly in <tr>, which holds <td>, <th>, <script>, <style>, <template> -/
#guard_msgs in example : View Unit Unit := html! _ => <tr>"x"</tr>

/-- error: html!: <span> cannot be in <svg>, which it would end: put it in a <foreignObject> -/
#guard_msgs in example : View Unit Unit := html! _ => <svg><Show when={true}><g><span></span></g></Show></svg>

/-- error: html!: <style> holds only text: write all of it as one {…} -/
#guard_msgs in example : View Unit Unit := html! _ => <style>"a::before { content: \"x\" }"</style>

-- Each row, <Show> and <Case> is its own template; `{x}` is a space until it is bound.
#guard_msgs in example : View (Array String) Unit := html! xs =>
  <table>"\n" <tbody><For each={xs} as=x><tr><td><p>{x}</p><button><Show when={true}><button></button></Show></button></td></tr></For></tbody></table>
  <ul><li><ul><li>"x"</li></ul></li></ul>
  <select><option>"x"</option><hr/></select>
  <svg><foreignObject><p><svg><desc><p></p></desc></svg></p></foreignObject></svg>

#guard ((Node.el .missing "pre" #[] #[] #[.str "\n\r<"] : Node Unit) |> (Node.shape (fun _ => .bind) #[·])).html == "<pre>\n\n&#13;&lt;</pre>"
