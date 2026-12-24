import * as React from "react";
import { useRpcSession } from "@leanprover/infoview";

const NAME_AT = 2048, INGRESS_AT = 4096, INGRESS_CAP = 1 << 20, FLUSH_AT = INGRESS_AT + INGRESS_CAP;

const studioBackend = (call, id, readNames, onError) => async (imports) => {
  const env = imports.env, enc = new TextEncoder();
  const { run, ops } = await call("Shief.Studio.openPreview", { id });
  const memory = { buffer: new ArrayBuffer(FLUSH_AT + (1 << 20)) };
  let flushEnd = FLUSH_AT, routeAt = FLUSH_AT;
  const grow = (need) => {
    let size = memory.buffer.byteLength;
    if (need <= size) return;
    while (size < need) size *= 2;
    const next = new ArrayBuffer(size);
    new Uint8Array(next).set(new Uint8Array(memory.buffer));
    memory.buffer = next;
  };
  const apply = (b64) => {
    const bytes = Uint8Array.from(atob(b64), (c) => c.charCodeAt(0)), dv = new DataView(bytes.buffer);
    for (let p = 0; p < bytes.length; ) {
      const [opWords, u32Len, f64Len, strLen] = [0, 4, 8, 12].map((o) => dv.getUint32(p + o, true));
      p += 16;
      const f64Ptr = FLUSH_AT, opPtr = f64Ptr + f64Len * 8, u32Ptr = opPtr + opWords * 4, strPtr = u32Ptr + u32Len * 4;
      grow(strPtr + strLen);
      const mem = new Uint8Array(memory.buffer);
      for (const [at, n] of [[opPtr, opWords * 4], [u32Ptr, u32Len * 4], [f64Ptr, f64Len * 8], [strPtr, strLen]]) {
        mem.set(bytes.subarray(p, p + n), at);
        p += n;
      }
      p += -strLen & 7;
      flushEnd = strPtr + strLen;
      try { env.shief_flush(opPtr, opWords, u32Ptr, u32Len, f64Ptr, strPtr); } finally { flushEnd = FLUSH_AT; }
    }
  };
  const readAll = () => {
    const out = [], dv = new DataView(memory.buffer);
    const u32 = (v) => out.push(v & 255, (v >>> 8) & 255, (v >>> 16) & 255, v >>> 24);
    for (const name of readNames) {
      const key = enc.encode(name);
      new Uint8Array(memory.buffer).set(key, NAME_AT);
      let count;
      try { count = env.shief_read(NAME_AT, key.length); } catch { continue; }
      let p = INGRESS_AT;
      for (let i = 0; i < count; i++) {
        const tag = dv.getUint32(p, true);
        p += tag === 0 ? 8 + (dv.getUint32(p + 4, true) & 0x7FFFFFFF) : tag === 5 ? 12 : 4;
      }
      u32(key.length); out.push(...key); u32(count); u32(p - INGRESS_AT);
      out.push(...new Uint8Array(memory.buffer, INGRESS_AT, p - INGRESS_AT));
    }
    return out;
  };
  let chain = Promise.resolve();
  return {
    memory,
    shief_route_ptr: (words) => { routeAt = (flushEnd + 3) & ~3; grow(routeAt + 4 * words); return routeAt; },
    shief_ingress_ptr: () => INGRESS_AT,
    shief_ingress_cap: () => INGRESS_CAP,
    shief_ingress_ensure: (n) => {
      if (n > INGRESS_CAP) throw new Error("shief preview: an event read is over 1 MB");
      return INGRESS_AT;
    },
    shief_init: () => apply(ops),
    shief_dispatch_event: (tag) => {
      const n = new Uint32Array(memory.buffer)[routeAt >> 2];
      const route = Array.from(new Uint8Array(memory.buffer, routeAt + 4, 8 * n)), reads = readAll();
      chain = chain
        .then(() => call("Shief.Studio.dispatchPreview", { run, route, tag: tag >>> 0, reads }))
        .then(apply)
        .catch((e) => onError(String(e?.message ?? e)));
    },
  };
};

export default function ShiefPreview(props) {
  const rs = useRpcSession();
  const box = React.useRef(null);
  const [error, setError] = React.useState(null);
  React.useEffect(() => {
    const shadow = box.current.shadowRoot ?? box.current.attachShadow({ mode: "open" });
    shadow.innerHTML = "<style>:host { all: initial; display: block; color: black; background: white; }</style><div></div>";
    const doc = {
      createElement: (t) => document.createElement(t),
      createDocumentFragment: () => document.createDocumentFragment(),
      head: shadow,
      addEventListener: (...a) => document.addEventListener(...a),
      removeEventListener: (...a) => document.removeEventListener(...a),
    };
    let app = null, dead = false;
    setError(null);
    mount(null, shadow.lastChild, { document: doc,
      instantiate: studioBackend((m, p) => rs.call(m, p), props.id, Object.keys(std.reads), setError) })
      .then((a) => { if (dead) a.destroy(); else app = a; }, (e) => setError(String(e?.message ?? e)));
    return () => { dead = true; app?.destroy(); };
  }, [rs, props.id]);
  return React.createElement("div", null,
    error === null ? null : React.createElement("pre", { style: { color: "var(--vscode-errorForeground)", whiteSpace: "pre-wrap" } }, error),
    React.createElement("div", { ref: box, style: { padding: "8px", borderRadius: "4px" } }));
}
