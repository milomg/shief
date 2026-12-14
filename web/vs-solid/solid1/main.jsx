// The js-framework-benchmark table in Solid 1: a signal per label, a selector for the selected row.
import { createSignal, createSelector, batch, For } from "solid-js";
import { render } from "solid-js/web";
import { label } from "../data.js";

let nextId = 1;
const build = (n) => {
  const rows = new Array(n);
  for (let i = 0; i < n; i++) {
    const [text, setText] = createSignal(label());
    rows[i] = { id: nextId++, text, setText };
  }
  return rows;
};

const Button = ({ id, text, fn }) => (
  <div class="col-sm-6 smallpad">
    <button id={id} class="btn btn-primary btn-block" type="button" onClick={fn}>{text}</button>
  </div>
);

const App = () => {
  const [rows, setRows] = createSignal([]), [selected, setSelected] = createSignal(null);
  const isSelected = createSelector(selected);
  const run = () => setRows(build(1000)), runLots = () => setRows(build(10000));
  const add = () => setRows((d) => [...d, ...build(1000)]);
  const update = () => batch(() => { for (let d = rows(), i = 0; i < d.length; i += 10) d[i].setText((t) => t + " !!!"); });
  const clear = () => setRows([]);
  const swap = () => {
    const d = rows().slice();
    if (d.length > 998) { [d[1], d[998]] = [d[998], d[1]]; setRows(d); }
  };
  const remove = (id) => setRows((d) => { const i = d.findIndex((r) => r.id === id); return [...d.slice(0, i), ...d.slice(i + 1)]; });
  return (
    <div class="container">
      <div class="jumbotron"><div class="row">
        <div class="col-md-6"><h1>Solid 1</h1></div>
        <div class="col-md-6"><div class="row">
          <Button id="run" text="Create 1,000 rows" fn={run} />
          <Button id="runlots" text="Create 10,000 rows" fn={runLots} />
          <Button id="add" text="Append 1,000 rows" fn={add} />
          <Button id="update" text="Update every 10th row" fn={update} />
          <Button id="clear" text="Clear" fn={clear} />
          <Button id="swaprows" text="Swap Rows" fn={swap} />
        </div></div>
      </div></div>
      <table class="table table-hover table-striped test-data"><tbody id="tbody">
        <For each={rows()}>{(row) => {
          const id = row.id;
          return (
            <tr class={isSelected(id) ? "danger" : ""}>
              <td class="col-md-1" textContent={id} />
              <td class="col-md-4"><a onClick={[setSelected, id]} textContent={row.text()} /></td>
              <td class="col-md-1"><a onClick={[remove, id]}><span class="glyphicon glyphicon-remove" aria-hidden="true" /></a></td>
              <td class="col-md-6" />
            </tr>
          );
        }}</For>
      </tbody></table>
    </div>
  );
};

render(() => <App />, document.getElementById("main"));
