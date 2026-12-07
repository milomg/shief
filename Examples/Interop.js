// The JS side of Examples/Interop.lean.

export function measure(rt, el) {
  const r = typeof el.getBoundingClientRect === "function" ? el.getBoundingClientRect() : null;
  return { w: r?.width ?? 0, h: r?.height ?? 0 };
}

// `enter`: only Enter gets through; the payload is the field's value
export const enterValue = (rt, e, el) => (e.key === "Enter" ? el.value ?? "" : rt.SKIP);
