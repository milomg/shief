// The JS side of Examples/Whiteboard.lean.
import { pointer } from "../Shief/Std.js";

// `press`: a pointerdown on the canvas, with the shape (ShapeView instance) under it
export const press = (rt, e, el) => ({ p: pointer(rt, e, el), hit: rt.instanceAt(e.target, el) });
