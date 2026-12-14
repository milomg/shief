// The js-framework-benchmark table in Solid 2: a signal per label, a projection for the selected row. Updates are
// applied in a microtask, so the runner calls `settle` to apply them at once.
import { createSignal, createProjection, flush, For } from "solid-js";
import { render } from "@solidjs/web";
import { label } from "../data.js";

export const settle = flush;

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
  // Only the row that was selected and the one that now is read a key that changes
  let last = null;
  const isSelected = createProjection((s) => {
    const id = selected();
    if (last !== null) delete s[last];
    if (id !== null) s[id] = true;
    last = id;
  }, {});
  const run = () => setRows(build(1000)), runLots = () => setRows(build(10000));
  const add = () => setRows((d) => [...d, ...build(1000)]);
  const update = () => { for (let d = rows(), i = 0; i < d.length; i += 10) d[i].setText((t) => t + " !!!"); };
  const clear = () => setRows([]);
  const swap = () => {
    const d = rows().slice();
    if (d.length > 998) { [d[1], d[998]] = [d[998], d[1]]; setRows(d); }
  };
  const remove = (id) => setRows((d) => { const i = d.findIndex((r) => r.id === id); return [...d.slice(0, i), ...d.slice(i + 1)]; });
  return (
    <div class="container">
      <div class="jumbotron"><div class="row">
        <div class="col-md-6"><h1>Solid 2</h1></div>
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
            <tr class={isSelected[id] ? "danger" : ""}>
              <td class="col-md-1">{id}</td>
              <td class="col-md-4"><a onClick={() => setSelected(id)}>{row.text()}</a></td>
              <td class="col-md-1"><a onClick={() => remove(id)}><span class="glyphicon glyphicon-remove" aria-hidden="true" /></a></td>
              <td class="col-md-6" />
            </tr>
          );
        }}</For>
      </tbody></table>
    </div>
  );
};

render(() => <App />, document.getElementById("main"));
