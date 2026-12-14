// Examples/Stress.lean in Solid 1: the grid, the tree, the groups of rows and the tickers of web/bench-scenarios.mjs,
// with the same ids, classes, elements and text (markers aside), so the same scenarios drive both. bench.html?fw=solid1
// mounts it with mount(root, options); `options.setInterval`/`clearInterval` replace the timers, as for the Shief app.
// Where the Shief app does something only because of how Shief works, this does the natural Solid thing instead:
// the comments say which.
import { createSignal, createMemo, createSelector, createEffect, createContext, useContext, onCleanup, batch,
  For, Index, Show, Switch, Match } from "solid-js";
import { render } from "solid-js/web";

const nextRand = (seed) => { let x = (seed ^ (seed << 13)) >>> 0; x = (x ^ (x >>> 17)) >>> 0; return (x ^ (x << 5)) >>> 0; };
const ids = (start, n) => Array.from({ length: n }, (_, i) => start + i);
const WIDTH = 20;

// Grid: a row's cells are immutable values in one signal, shown with <Index>, Solid's list for values that change
// in place by position (the Shief grid's cells are an unkeyed list of values too). An update gives every row a new
// array; <Index> sets each position's item signal, and only the bindings whose value differs touch the DOM (a store
// with a path setter would be the other idiomatic choice; it saves re-checking `on` and `arm` on a value update).
const cell = (v) => ({ v, on: false, arm: 0 });
const row = (id, cells) => { const [get, set] = createSignal(cells); return { id, rank: nextRand(id) % 100000, cells: get, setCells: set }; };
const rows = (start, n) => ids(start, n).map((id) => row(id, ids(id * 100, WIDTH).map(cell)));

// Tree: nodes made once; a node's name is a signal, as the only thing renaming changes (the Shief model copies the
// path to the leaf instead, and its keyed list updates the props of those nodes)
const grow = (fan, depth, next) => {
  const id = next++, kids = [];
  for (let i = 0; depth > 0 && i < fan; i++) { const [k, n] = grow(fan, depth - 1, next); kids.push(k); next = n; }
  const [name, setName] = createSignal(depth === 0 ? `leaf ${id}` : `node ${id}`);
  return [{ id, name, setName, kids }, next];
};
const lastPath = (n) => { const p = [n.id]; while (n.kids.length > 0) { n = n.kids[n.kids.length - 1]; p.push(n.id); } return p; };

// The selection is given to the tree as a selector: each node asks whether it is the one, and a new selection
// wakes only the node that was and the node that is (the Shief nodes each copy the selected id from a context
// into their state, so every node hears of it). The depth is a context, as in the Shief app.
const Picked = createContext(() => false);
const Depth = createContext(0);

function TNode(props) {
  // A node's object never changes (<For> keys rows by object), so its fields are read once, not tracked
  const { id, name, kids } = props.node, depth = useContext(Depth), isPicked = useContext(Picked);
  return (
    <li class="tn" classList={{ sel: isPicked(id) }} data-id={id} data-depth={depth}>
      <span>{name()}</span>
      <ul><Depth.Provider value={depth + 1}><For each={kids}>{(k) => <TNode node={k} />}</For></Depth.Provider></ul>
    </li>
  );
}

// A group counts clicks on its rows itself: the handler is the group's own closure (the Shief click goes list →
// component → list → row and comes back as the group's message)
function Group(props) {
  const [hits, setHits] = createSignal(0), hit = () => setHits((n) => n + 1);
  return (
    <div class="rg">
      <p class="hits">{hits()}</p><p class="gen">{props.gen}</p>
      <ul><For each={props.rows}>{(r) => <li><a class="hit" onClick={hit}>{r}</a></li>}</For></ul>
    </div>
  );
}

export function mount(root, options = {}) {
  const setTimer = (fn, ms) => (options.setInterval ?? setInterval)(fn, ms);
  const clearTimer = (h) => (options.clearInterval ?? clearInterval)(h);

  // A ticker keeps a timer while it runs: an effect that starts one and clears it when it re-runs or goes
  function Ticker(props) {
    const [n, setN] = createSignal(0);
    createEffect(() => {
      if (!props.running) return;
      const h = setTimer(() => setN((x) => x + 1), 1000);
      onCleanup(() => clearTimer(h));
    });
    return <span class="tk">{n()}</span>;
  }

  function App() {
    const [grid, setGrid] = createSignal([]);
    const mapCells = (f) => batch(() => { for (const r of grid()) r.setCells(f(r.cells())); });

    const [roots, setRoots] = createSignal([]), [step, setStep] = createSignal(0), [epoch, setEpoch] = createSignal(0);
    let gen = 0, path = [];
    const sel = createMemo(() => (roots().length === 0 || step() === 0 ? 0 : path[(step() - 1) % path.length]));
    const isPicked = createSelector(sel);

    const [groups, setGroups] = createSignal([]), [give, setGive] = createSignal(0);
    const [tickers, setTickers] = createSignal([]), [running, setRunning] = createSignal(false), [got, setGot] = createSignal(0);

    const buttons = [
      ["g-create", () => setGrid(rows(1, 100))],
      ["g-update", () => mapCells((cs) => cs.map((c) => ({ v: c.v + 1, on: c.on, arm: c.arm })))],
      ["g-flip", () => mapCells((cs) => cs.map((c) => ({ v: c.v, on: !c.on, arm: (c.arm + 1) % 3 })))],
      ["g-sort", () => setGrid(grid().slice().sort((a, b) => a.rank - b.rank))],
      ["g-insert", () => { const g = grid(), h = g.length >> 1; setGrid([...g.slice(0, h), ...rows(101, 10), ...g.slice(h)]); }],
      ["g-remove-odd", () => setGrid(grid().filter((_, i) => i % 2 === 0))],
      ["g-narrow", () => mapCells((cs) => cs.slice(0, WIDTH / 2))],
      ["g-widen", () => batch(() => { for (const r of grid()) r.setCells([...r.cells(), ...ids(r.id * 100 + 10, WIDTH / 2).map(cell)]); })],
      ["g-clear", () => setGrid([])],
      ["t-create", () => { const [t] = grow(4, 5, 1); path = lastPath(t); batch(() => { setRoots([t]); setStep(0); }); }],
      ["t-select", () => setStep((s) => s + 1)],
      ["t-leaf", () => {
        gen++;
        for (let n of roots()) { while (n.kids.length > 0) n = n.kids[n.kids.length - 1]; n.setName(`leaf ${n.id} v${gen}`); }
      }],
      ["t-remount", () => setEpoch((e) => e + 1)],
      ["t-clear", () => setRoots([])],
      ["d-create", () => setGroups(ids(1, 20).map((g) => ids(g * 1000, 100)))],
      ["d-give", () => setGive((g) => g + 1)],
      ["d-clear", () => setGroups([])],
      ["h-create", () => setTickers(ids(1, 500))],
      ["h-start", () => setRunning(true)],
      ["h-stop", () => setRunning(false)],
      // A burst: 100 replies, each one state change of its own, as 100 promises settling would be: not batched,
      // so the text is written 100 times (the Shief app's `send` calls each report back as a message, and each
      // message is patched as it comes; Solid has no host round trip to make)
      ["h-burst", () => { for (let i = 0; i < 100; i++) setGot((n) => n + 1); }],
      ["h-clear", () => batch(() => { setTickers([]); setRunning(false); })],
    ];

    return (
      <main id="stress">
        <nav>{buttons.map(([id, fn]) => <button id={id} type="button" onClick={fn}>{id}</button>)}</nav>
        <table><tbody id="g">
          <For each={grid()}>{(r) => {
            const { id, rank, cells } = r;
            return (
              <tr data-rank={rank}><th>{id}</th>
                <Index each={cells()}>{(c) => (
                  <td classList={{ on: c().on }} data-v={c().v}>
                    <Show when={c().on}><b>on</b></Show>
                    <Switch>
                      <Match when={c().arm === 0}><i>{c().v}</i></Match>
                      <Match when={c().arm === 1}><u>{c().v}</u></Match>
                      <Match when={c().arm === 2}><em>{c().v}</em></Match>
                    </Switch>
                  </td>
                )}</Index>
              </tr>
            );
          }}</For>
        </tbody></table>
        <Picked.Provider value={isPicked}>
          <ul id="t">
            {/* A keyed <Show> on the epoch makes the root anew when it changes (the Shief app keys the root's <Mount>);
                its children must be a function of the value (one parameter) to be called again for each value */}
            <For each={roots()}>{(t) => <Show when={epoch() + 1} keyed>{(_epoch) => <TNode node={t} />}</Show>}</For>
          </ul>
        </Picked.Provider>
        <div id="d"><For each={groups()}>{(g) => <Group rows={g} gen={give()} />}</For></div>
        <p id="h-got">{got()}</p>
        <div id="h"><For each={tickers()}>{() => <Ticker running={running()} />}</For></div>
      </main>
    );
  }

  const dispose = render(() => <App />, root);
  // What the bench page reads of an app; Solid has no op stream to count
  return { stats: { opCount: 0, flushes: 0 }, destroy() { dispose(); root.textContent = ""; } };
}
