import Shief.Context

namespace Shief

inductive Trie (κ β : Type) where
  | nil
  | leaf (hash : UInt32) (key : κ) (val : β) (more : Trie κ β)
  | fork (a b c d : Trie κ β)

namespace Trie
variable {κ β δ : Type}

instance : Inhabited (Trie κ β) := ⟨nil⟩

private def isFork (a b c d : @& Trie κ β) : Bool :=
  let w (x : @& Trie κ β) : UInt8 := match x with | nil => 0 | leaf .. => 1 | fork .. => 2
  w a + w b + w c + w d ≥ 2

private def onlyLeaf (a b c : Trie κ β) : Trie κ β :=
  match a with | nil => (match b with | nil => c | _ => b) | _ => a

@[inline] private def putSlot (i : UInt32) (v a b c d : Trie κ β) : Trie κ β :=
  match i with
  | 0 => fork v b c d
  | 1 => fork a v c d
  | 2 => fork a b v d
  | _ => fork a b c v

@[inline] private def putCollapse (i : UInt32) (v a b c d : Trie κ β) : Trie κ β :=
  match i, v with
  | 0, nil => if isFork nil b c d then fork nil b c d else onlyLeaf b c d | 0, _ => fork v b c d
  | 1, nil => if isFork a nil c d then fork a nil c d else onlyLeaf a c d | 1, _ => fork a v c d
  | 2, nil => if isFork a b nil d then fork a b nil d else onlyLeaf a b d | 2, _ => fork a b v d
  | _, nil => if isFork a b c nil then fork a b c nil else onlyLeaf a b c | _, _ => fork a b c v

private partial def join (sh h1 : UInt32) (t1 : Trie κ β) (h2 : UInt32) (t2 : Trie κ β) : Trie κ β :=
  let i1 := (h1 >>> sh) &&& 3
  let i2 := (h2 >>> sh) &&& 3
  if i1 == i2 then
    putSlot i1 (join (sh + 2) h1 t1 h2 t2) nil nil nil nil
  else
    let pick j := if i1 == j then t1 else if i2 == j then t2 else nil
    fork (pick 0) (pick 1) (pick 2) (pick 3)

def find? (eq : @& (κ → κ → Bool)) (h : UInt32) (k : @& κ) (t : @& Trie κ β) (sh : UInt32 := 0) : Option β :=
  match t with
  | nil => none
  | leaf h' k' v more => if h != h' then none else if eq k k' then some v else find? eq h k more sh
  | fork a b c d =>
    match (h >>> sh) &&& 3 with
    | 0 => find? eq h k a (sh + 2)
    | 1 => find? eq h k b (sh + 2)
    | 2 => find? eq h k c (sh + 2)
    | _ => find? eq h k d (sh + 2)

def insert (eq : @& (κ → κ → Bool)) (h : UInt32) (k : κ) (v : β)
    (t : Trie κ β) (sh : UInt32 := 0) : Trie κ β :=
  match t with
  | nil => leaf h k v nil
  | leaf h' k' v' more =>
    if h != h' then join sh h (leaf h k v nil) h' t
    else if eq k k' then if same v v' then t else leaf h k v more
    else let more' := insert eq h k v more sh; if same more' more then t else leaf h' k' v' more'
  | fork a b c d =>
    let sh' := sh + 2
    match (h >>> sh) &&& 3 with
    | 0 => let a' := insert eq h k v a sh'; if same a' a then t else fork a' b c d
    | 1 => let b' := insert eq h k v b sh'; if same b' b then t else fork a b' c d
    | 2 => let c' := insert eq h k v c sh'; if same c' c then t else fork a b c' d
    | _ => let d' := insert eq h k v d sh'; if same d' d then t else fork a b c d'

def alter (eq : @& (κ → κ → Bool)) (h : UInt32) (k : κ) (f : @& (Option β → Option β))
    (t : Trie κ β) (sh : UInt32 := 0) : Trie κ β :=
  match t with
  | nil => match f none with | some v => leaf h k v nil | none => nil
  | leaf h' k' v' more =>
    if h != h' then match f none with | some v => join sh h (leaf h k v nil) h' t | none => t
    else if eq k k' then match f (some v') with | some v => if same v v' then t else leaf h k v more | none => more
    else let more' := alter eq h k f more sh; if same more' more then t else leaf h' k' v' more'
  | fork a b c d =>
    let sh' := sh + 2
    match (h >>> sh) &&& 3 with
    | 0 => let a' := alter eq h k f a sh'; if same a' a then t else putCollapse 0 a' a b c d
    | 1 => let b' := alter eq h k f b sh'; if same b' b then t else putCollapse 1 b' a b c d
    | 2 => let c' := alter eq h k f c sh'; if same c' c then t else putCollapse 2 c' a b c d
    | _ => let d' := alter eq h k f d sh'; if same d' d then t else putCollapse 3 d' a b c d

/-- `alter` without its no-op checks: it updates unshared nodes in place, so use it for bulk edits. -/
def edit (eq : @& (κ → κ → Bool)) (h : UInt32) (k : κ) (f : @& (Option β → Option β))
    (t : Trie κ β) (sh : UInt32 := 0) : Trie κ β :=
  match t with
  | nil => match f none with | some v => leaf h k v nil | none => nil
  | leaf h' k' v' more =>
    if h != h' then match f none with | some v => join sh h (leaf h k v nil) h' t | none => t
    else if eq k k' then match f (some v') with | some v => leaf h k v more | none => more
    else leaf h' k' v' (edit eq h k f more sh)
  | fork a b c d =>
    let sh' := sh + 2
    match (h >>> sh) &&& 3 with
    | 0 => putCollapse 0 (edit eq h k f a sh') a b c d
    | 1 => putCollapse 1 (edit eq h k f b sh') a b c d
    | 2 => putCollapse 2 (edit eq h k f c sh') a b c d
    | _ => putCollapse 3 (edit eq h k f d sh') a b c d

def fold (f : @& (δ → κ → β → δ)) (init : δ) (t : @& Trie κ β) : δ :=
  match t with
  | nil => init
  | leaf _ k v more => fold f (f init k v) more
  | fork a b c d => fold f (fold f (fold f (fold f init a) b) c) d

private def keys (t : @& Trie κ β) (acc : Array κ) : Array κ := t.fold (fun ks k _ => ks.push k) acc

partial def diff (eq : @& (κ → κ → Bool)) (eqv : @& (β → β → Bool)) (a b : @& Trie κ β) (acc : Array κ) (sh : UInt32 := 0) : Array κ :=
  if same a b then acc else
  match a, b with
  | nil, t | t, nil => keys t acc
  | leaf h k v nil, leaf h' k' v' nil =>
    if h == h' && eq k k' then if eqv v v' then acc else acc.push k
    else (acc.push k).push k'
  | leaf h .., leaf h' .. =>
    if h != h' then keys a (keys b acc) else
    let acc := a.fold (fun ks k v => if (b.find? eq h k).any (eqv v) then ks else ks.push k) acc
    b.fold (fun ks k _ => if (a.find? eq h k).isSome then ks else ks.push k) acc
  | fork a0 a1 a2 a3, fork b0 b1 b2 b3 =>
    let sh' := sh + 2
    let acc := if same a0 b0 then acc else diff eq eqv a0 b0 acc sh'
    let acc := if same a1 b1 then acc else diff eq eqv a1 b1 acc sh'
    let acc := if same a2 b2 then acc else diff eq eqv a2 b2 acc sh'
    if same a3 b3 then acc else diff eq eqv a3 b3 acc sh'
  | fork a0 a1 a2 a3, leaf h .. => under sh a0 a1 a2 a3 h b acc
  | leaf h .., fork b0 b1 b2 b3 => under sh b0 b1 b2 b3 h a acc
where
  under (sh : UInt32) (a0 a1 a2 a3 : @& Trie κ β) (h : UInt32) (t : @& Trie κ β) (acc : Array κ) : Array κ :=
    let sh' := sh + 2
    match (h >>> sh) &&& 3 with
    | 0 => diff eq eqv a0 t (keys a3 (keys a2 (keys a1 acc))) sh'
    | 1 => diff eq eqv a1 t (keys a3 (keys a2 (keys a0 acc))) sh'
    | 2 => diff eq eqv a2 t (keys a3 (keys a1 (keys a0 acc))) sh'
    | _ => diff eq eqv a3 t (keys a2 (keys a1 (keys a0 acc))) sh'

end Trie

def Map (κ β : Type) := Trie κ β

namespace Map
variable {κ β δ : Type} [BEq κ] [Hashable κ]

instance : EmptyCollection (Map κ β) := ⟨Trie.nil⟩
instance : Inhabited (Map κ β) := ⟨Trie.nil⟩

@[inline] def alter (m : Map κ β) (k : κ) (f : Option β → Option β) : Map κ β := Trie.alter (· == ·) (hash k).toUInt32 k f m
@[inline] def edit (m : Map κ β) (k : κ) (f : Option β → Option β) : Map κ β := Trie.edit (· == ·) (hash k).toUInt32 k f m
@[inline] def insert (m : Map κ β) (k : κ) (v : β) : Map κ β := Trie.insert (· == ·) (hash k).toUInt32 k v m
@[inline] def erase (m : Map κ β) (k : κ) : Map κ β := m.alter k fun _ => none
@[inline] def find? (m : Map κ β) (k : κ) : Option β := Trie.find? (· == ·) (hash k).toUInt32 k m
@[inline] def fold (f : δ → κ → β → δ) (init : δ) (m : Map κ β) : δ := Trie.fold f init m
def of (kvs : Array (κ × β)) : Map κ β :=
  kvs.foldl (fun m (k, v) => m.edit k fun _ => some v) ∅

instance [PropsEq β] : Table (Map κ β) κ (Option β) where
  get := find?
  diff a b := Trie.diff (· == ·) PropsEq.eq a b #[]

end Map

def ZSet (κ : Type) := Map κ Int32

namespace ZSet
variable {κ κ' : Type} [BEq κ] [Hashable κ]

instance : EmptyCollection (ZSet κ) := ⟨Trie.nil⟩
instance : Inhabited (ZSet κ) := ⟨Trie.nil⟩

private def bump (n : Int32) (c : Option Int32) : Option Int32 :=
  let c := c.getD 0 + n; if c == 0 then none else some c
private def addTo (z : ZSet κ) (k : κ) (n : Int32) : ZSet κ := Map.edit z k (bump n)

def add (z : ZSet κ) (k : κ) (n : Int32 := 1) : ZSet κ := Map.alter z k (bump n)
def count (z : ZSet κ) (k : κ) : Int32 := (Map.find? z k).getD 0
def has (z : ZSet κ) (k : κ) : Bool := z.count k > 0
def one (k : κ) : ZSet κ := add ∅ k
def of (ks : Array κ) : ZSet κ := ks.foldl (addTo · · 1) ∅

instance : Add (ZSet κ) := ⟨fun a b => Trie.fold (fun z k n => z.addTo k n) a b⟩
instance : Sub (ZSet κ) := ⟨fun a b => Trie.fold (fun z k n => z.addTo k (-n)) a b⟩
instance : Neg (ZSet κ) := ⟨fun a => Trie.fold (fun z k n => z.addTo k (-n)) ∅ a⟩

def map [BEq κ'] [Hashable κ'] (f : κ → κ') (z : ZSet κ) : ZSet κ' := Trie.fold (fun z k n => z.addTo (f k) n) ∅ z
def filter (p : κ → Bool) (z : ZSet κ) : ZSet κ := Trie.fold (fun z' k _ => if p k then z' else Map.edit z' k fun _ => none) z z

instance : Table (ZSet κ) κ Bool where
  get := has
  diff a b := Trie.diff (· == ·) (· == ·) a b #[]

end ZSet

end Shief

