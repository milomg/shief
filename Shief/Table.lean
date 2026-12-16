import Shief.Context

namespace Shief

inductive Trie (κ β : Type) where
  | nil
  | leaf (hash : UInt32) (key : κ) (val : β) (more : Trie κ β)
  | fork (pre bit : UInt32) (lo hi : Trie κ β)

namespace Trie
variable {κ β δ : Type}

instance : Inhabited (Trie κ β) := ⟨nil⟩

private def join (p : UInt32) (s : Trie κ β) (q : UInt32) (t : Trie κ β) : Trie κ β :=
  let d := p ^^^ q
  let m := d &&& (0 - d)
  if p &&& m == 0 then fork (p &&& (m - 1)) m s t else fork (p &&& (m - 1)) m t s

def find? (eq : κ → κ → Bool) (h : UInt32) (k : κ) : Trie κ β → Option β
  | nil => none
  | leaf h' k' v more => if h != h' then none else if eq k k' then some v else find? eq h k more
  | fork _ m lo hi => if h &&& m == 0 then find? eq h k lo else find? eq h k hi

def alter (eq : κ → κ → Bool) (h : UInt32) (k : κ) (f : Option β → Option β) : Trie κ β → Trie κ β
  | nil => match f none with | some v => leaf h k v nil | none => nil
  | t@(leaf h' k' v' more) =>
    if h != h' then match f none with | some v => join h (leaf h k v nil) h' t | none => t
    else if eq k k' then match f (some v') with | some v => if same v v' then t else leaf h k v more | none => more
    else let more' := alter eq h k f more; if same more' more then t else leaf h' k' v' more'
  | t@(fork p m lo hi) =>
    if h &&& (m - 1) != p then match f none with | some v => join h (leaf h k v nil) p t | none => t
    else if h &&& m == 0 then
      let lo' := alter eq h k f lo
      if same lo' lo then t else match lo' with | nil => hi | _ => fork p m lo' hi
    else
      let hi' := alter eq h k f hi
      if same hi' hi then t else match hi' with | nil => lo | _ => fork p m lo hi'

def fold (f : δ → κ → β → δ) (init : δ) : Trie κ β → δ
  | nil => init
  | leaf _ k v more => fold f (f init k v) more
  | fork _ _ lo hi => fold f (fold f init lo) hi

private def keys (t : Trie κ β) (acc : Array κ) : Array κ := t.fold (fun ks k _ => ks.push k) acc

partial def diff (eq : κ → κ → Bool) (eqv : β → β → Bool) (a b : Trie κ β) (acc : Array κ) : Array κ :=
  if same a b then acc else
  match a, b with
  | nil, t | t, nil => keys t acc
  | leaf h .., leaf h' .. =>
    if h != h' then keys a (keys b acc) else
    let acc := a.fold (fun ks k v => if (b.find? eq h k).any (eqv v) then ks else ks.push k) acc
    b.fold (fun ks k _ => if (a.find? eq h k).isSome then ks else ks.push k) acc
  | fork p m a0 a1, fork q n b0 b1 =>
    if m == n then if p == q then diff eq eqv a1 b1 (diff eq eqv a0 b0 acc) else keys a (keys b acc)
    else if m < n then under p m a0 a1 q b acc else under q n b0 b1 p a acc
  | fork p m a0 a1, leaf h .. => under p m a0 a1 h b acc
  | leaf h .., fork q n b0 b1 => under q n b0 b1 h a acc
where
  under (p m : UInt32) (lo hi : Trie κ β) (q : UInt32) (t : Trie κ β) (acc : Array κ) : Array κ :=
    if q &&& (m - 1) != p then keys t (keys lo (keys hi acc))
    else if q &&& m == 0 then diff eq eqv lo t (keys hi acc) else diff eq eqv hi t (keys lo acc)

end Trie

def Map (κ β : Type) := Trie κ β

namespace Map
variable {κ β δ : Type} [BEq κ] [Hashable κ]

instance : EmptyCollection (Map κ β) := ⟨Trie.nil⟩
instance : Inhabited (Map κ β) := ⟨Trie.nil⟩

@[inline] def alter (m : Map κ β) (k : κ) (f : Option β → Option β) : Map κ β := Trie.alter (· == ·) (hash k).toUInt32 k f m
@[inline] def insert (m : Map κ β) (k : κ) (v : β) : Map κ β := m.alter k fun _ => some v
@[inline] def erase (m : Map κ β) (k : κ) : Map κ β := m.alter k fun _ => none
@[inline] def find? (m : Map κ β) (k : κ) : Option β := Trie.find? (· == ·) (hash k).toUInt32 k m
@[inline] def fold (f : δ → κ → β → δ) (init : δ) (m : Map κ β) : δ := Trie.fold f init m
def of (kvs : Array (κ × β)) : Map κ β := kvs.foldl (fun m (k, v) => m.insert k v) ∅

instance [PropsEq β] : Table (Map κ β) κ (Option β) where
  get := find?
  diff a b := Trie.diff (· == ·) PropsEq.eq a b #[]

end Map

def ZSet (κ : Type) := Map κ Int32

namespace ZSet
variable {κ κ' : Type} [BEq κ] [Hashable κ]

instance : EmptyCollection (ZSet κ) := ⟨Trie.nil⟩
instance : Inhabited (ZSet κ) := ⟨Trie.nil⟩

def add (z : ZSet κ) (k : κ) (n : Int32 := 1) : ZSet κ :=
  Map.alter z k fun c => let c := c.getD 0 + n; if c == 0 then none else some c
def count (z : ZSet κ) (k : κ) : Int32 := (Map.find? z k).getD 0
def has (z : ZSet κ) (k : κ) : Bool := z.count k > 0
def one (k : κ) : ZSet κ := add ∅ k
def of (ks : Array κ) : ZSet κ := ks.foldl (add · ·) ∅

instance : Add (ZSet κ) := ⟨fun a b => Trie.fold (fun z k n => z.add k n) a b⟩
instance : Sub (ZSet κ) := ⟨fun a b => Trie.fold (fun z k n => z.add k (-n)) a b⟩
instance : Neg (ZSet κ) := ⟨fun a => Trie.fold (fun z k n => z.add k (-n)) ∅ a⟩

def map [BEq κ'] [Hashable κ'] (f : κ → κ') (z : ZSet κ) : ZSet κ' := Trie.fold (fun z k n => z.add (f k) n) ∅ z
def filter (p : κ → Bool) (z : ZSet κ) : ZSet κ := Trie.fold (fun z' k _ => if p k then z' else Map.erase z' k) z z

instance : Table (ZSet κ) κ Bool where
  get := has
  diff a b := Trie.diff (· == ·) (fun x y => (x > 0) == (y > 0)) a b #[]

end ZSet

end Shief

