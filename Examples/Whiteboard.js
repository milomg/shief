import { pointer } from "../Shief/Std.js";

export const press = (rt, e, el) => ({ p: pointer(rt, e, el), hit: rt.instanceAt(e.target, el) });
