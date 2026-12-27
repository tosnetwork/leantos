import QueueLabels

namespace QueueSelection

open QueueLabels NeighborQueue

-- Each cursor already contains the accumulated bits, including the label.
inductive Trie where
  | leaf (atKey : Cursor) (m : Msg)
  | fork (atKey : Cursor) (l r : Trie)

def cursor : Trie → Cursor
  | .leaf c _ | .fork c _ _ => c

def erase : Trie → Tree
  | .leaf _ m => .leaf m
  | .fork _ l r =>
    let a := erase l
    let b := erase r
    .fork (min (stamp a) (stamp b)) a b

def valid : Trie → Prop
  | .leaf c m => c.left = 0 ∧ m.key.hash = value (c.key.drop 96)
  | .fork c l r => Child c false (cursor l) ∧ Child c true (cursor r) ∧ valid l ∧ valid r

theorem built {t : Trie} (h : valid t) : Built (cursor t) (erase t) := by
  induction t with
  | leaf c m => exact .leaf h.1 h.2
  | fork c l r il ir => exact .fork h.1 h.2.1 (il h.2.2.1) (ir h.2.2.2)

def entries : Trie → List (Bits × Msg)
  | .leaf c m => [(c.key,m)]
  | .fork _ l r => entries l ++ entries r

theorem eraseItems (t : Trie) : (erase t).items = (entries t).map Prod.snd := by
  induction t <;> simp [erase,Tree.items,entries, *]

theorem childPrefix {p a : Cursor} {b : Bool} (h : Child p b a) :
    List.IsPrefix (p.key ++ [b]) a.key := by
  obtain ⟨mid,wire,tail,step,ok⟩ := h
  unfold descend at step
  split at step
  · contradiction
  simp at step
  subst mid
  cases e : decode (p.left - 1) wire with
  | none => simp [extend,e] at ok
  | some x =>
    obtain ⟨bits,rest⟩ := x
    simp [extend,e] at ok
    rw [← ok.1]
    simp

theorem allBelow {t : Trie} (h : valid t) {x : Bits × Msg} (mem : x ∈ entries t) :
    List.IsPrefix (cursor t).key x.1 := by
  induction t with
  | leaf c m => simp [entries] at mem; subst x; exact List.prefix_refl _
  | fork c l r il ir =>
    rcases List.mem_append.mp mem with a | b
    · exact (List.prefix_append _ _).trans ((childPrefix h.1).trans (il h.2.2.1 a))
    · exact (List.prefix_append _ _).trans ((childPrefix h.2.1).trans (ir h.2.2.2 b))

def matchesKey (q : Bits) (x : Bits × Msg) := q.isPrefixOf x.1

-- A query not already covered by the current label can match a leaf
-- below an edge only if it contains that edge's direction bit.
theorem throughEdge {q k full : Bits} {b : Bool}
    (longer : ¬List.IsPrefix q k) (edge : List.IsPrefix (k ++ [b]) full)
    (hit : List.IsPrefix q full) : List.IsPrefix (k ++ [b]) q := by
  rcases List.prefix_or_prefix_of_prefix edge hit with done | shorter
  · exact done
  have len := shorter.length_le
  simp at len
  by_cases same : q.length = (k ++ [b]).length
  · rw [shorter.eq_of_length same]
    exact List.prefix_refl _
  rcases List.prefix_or_prefix_of_prefix shorter (List.prefix_append k [b]) with hk | kh
  · contradiction
  have lo := kh.length_le
  simp at same
  exact (longer (by rw [kh.eq_of_length (by omega)]; exact List.prefix_refl _)).elim

def select (q : Bits) : Trie → Option Trie
  | .leaf c m => if q.isPrefixOf c.key then some (.leaf c m) else none
  | .fork c l r =>
    if q.isPrefixOf c.key then some (.fork c l r)
    else if (c.key ++ [false]).isPrefixOf q then select q l
    else if (c.key ++ [true]).isPrefixOf q then select q r
    else none

theorem miss {q : Bits} {p : Cursor} {t : Trie} {b : Bool} (h : valid t)
    (step : Child p b (cursor t)) (longer : ¬List.IsPrefix q p.key)
    (wrong : ¬List.IsPrefix (p.key ++ [b]) q) : (entries t).filter (matchesKey q) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x mem hit
  apply wrong
  exact throughEdge longer ((childPrefix step).trans (allBelow h mem))
    (List.isPrefixOf_iff_prefix.mp hit)

theorem distinctEdges {k q : Bits} (h : List.IsPrefix (k ++ [false]) q) :
    ¬List.IsPrefix (k ++ [true]) q := by
  intro other
  rcases List.prefix_or_prefix_of_prefix h other with v | v <;>
    have eq := v.eq_of_length (by simp) <;> simp at eq

def selected (q : Bits) (t : Trie) := (select q t).toList.flatMap entries

theorem selectExact (q : Bits) {t : Trie} (h : valid t) :
    selected q t = (entries t).filter (matchesKey q) := by
  induction t with
  | leaf c m =>
    cases e : q.isPrefixOf c.key <;> simp [selected,select,entries,matchesKey,e]
  | fork c l r il ir =>
    obtain ⟨left,right,vl,vr⟩ := h
    by_cases hit : q.isPrefixOf c.key = true
    · have cover : ∀ x ∈ entries (.fork c l r), matchesKey q x = true := by
        intro x mem
        exact List.isPrefixOf_iff_prefix.mpr ((List.isPrefixOf_iff_prefix.mp hit).trans
          (allBelow (t := .fork c l r) ⟨left,right,vl,vr⟩ mem))
      rw [List.filter_eq_self.mpr cover]
      simp [selected,select,hit]
    have notHit := mt List.isPrefixOf_iff_prefix.mpr hit
    rw [entries,List.filter_append]
    by_cases a : (c.key ++ [false]).isPrefixOf q = true
    · rw [miss vr right notHit (distinctEdges (List.isPrefixOf_iff_prefix.mp a)),List.append_nil]
      simpa only [selected,select,ite_eq_right hit,ite_eq_left a] using il vl
    rw [miss vl left notHit (mt List.isPrefixOf_iff_prefix.mpr a),List.nil_append]
    by_cases b : (c.key ++ [true]).isPrefixOf q = true
    · simpa only [selected,select,ite_eq_right hit,ite_eq_right a,ite_eq_left b] using ir vr
    rw [miss vr right notHit (mt List.isPrefixOf_iff_prefix.mpr b)]
    simp only [selected,select,ite_eq_right hit,ite_eq_right a,ite_eq_right b]
    rfl

theorem selectedValid (q : Bits) {t sub : Trie} (ok : valid t) (p : Path (cursor t))
    (got : select q t = some sub) : valid sub ∧ Path (cursor sub) := by
  induction t with
  | leaf c m =>
    rw [select] at got
    split at got
    · cases got; exact ⟨ok,p⟩
    · contradiction
  | fork c l r il ir =>
    rw [select] at got
    split at got
    · cases got; exact ⟨ok,p⟩
    split at got
    · exact il ok.2.2.1 (childPath p ok.1).1 got
    split at got
    · exact ir ok.2.2.2 (childPath p ok.2.1).1 got
    contradiction

structure Source where
  enabled : Bool
  root : Option Trie

def ready (s : Source) :=
  s.enabled = true → ∀ t, s.root = some t → valid t ∧ Path (cursor t)

def pick (q : Bits) (s : Source) : Option Tree :=
  if s.enabled then (s.root.bind (select q)).map erase else none

def wanted (q : Bits) (s : Source) : List Msg :=
  if s.enabled then
    ((s.root.toList.flatMap entries).filter (matchesKey q)).map Prod.snd
  else []

theorem pickExact (q : Bits) (s : Source) (ok : ready s) :
    contents (pick q s).toList = wanted q s := by
  cases e : s.enabled
  · simp [pick,wanted,e,contents]
  cases h : s.root with
  | none => simp [pick,wanted,e,h,contents]
  | some t =>
    have eq := selectExact q (ok e t h).1
    simp [pick,wanted,e,h,contents,← eq,selected]
    cases select q t <;> simp [eraseItems]

theorem pickGood (q : Bits) (s : Source) (ok : ready s) {t : Tree}
    (found : pick q s = some t) : Good t := by
  unfold pick at found
  split at found
  · rename_i enabled
    obtain ⟨sub,got,rfl⟩ := Option.map_eq_some_iff.mp found
    cases h : s.root with
    | none => simp [h] at got
    | some x =>
      rw [h] at got
      exact builtGood (built (selectedValid q (ok enabled x h).1 (ok enabled x h).2 got).1)
  · contradiction

def roots (q : Bits) (ss : List Source) := ss.filterMap (pick q)
def target (q : Bits) (ss : List Source) := ss.flatMap (wanted q)

theorem rootsExact (q : Bits) {ss : List Source} (ok : ∀ s ∈ ss, ready s) :
    contents (roots q ss) = target q ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at ok
    change contents (roots q (s::ss)) = wanted q s ++ target q ss
    rw [← pickExact q s ok.1,← ih ok.2]
    cases h : pick q s <;> simp [roots,contents,h]

theorem stackContents {stack : List Tree} {q : Bits} {ss : List Source}
    (ok : ∀ s ∈ ss, ready s) (perm : stack.Perm (roots q ss)) :
    (contents stack.reverse).Perm (target q ss) := by
  rw [← rootsExact q ok]
  exact (((List.reverse_perm stack).trans perm).map Tree.items).flatten

theorem completeSelection {stack : List Tree} {q : Bits} {ss : List Source} {ys : List Msg}
    (ok : ∀ s ∈ ss, ready s) (perm : stack.Perm (roots q ss))
    (trace : Trace stack.reverse ys) : ys.Perm (target q ss) :=
  (complete trace).trans (stackContents ok perm)

theorem selectedImports {stack : List Tree} {q : Bits} {ss : List Source} {seen rest}
    (ok : ∀ s ∈ ss, ready s) (perm : stack.Perm (roots q ss))
    (order : stack.Pairwise (fun a b => edge b a))
    (steps : Pops stack.reverse seen rest)
    (unique : ((target q ss).map Msg.key).Nodup) (c : Place)
    (law : ∀ m ∈ target q ss, legal c m) (records : List Entry)
    (accepted : early c seen (countedKeys records).length = true)
    (time : Nat → Nat) (lookup : Nat → Entry)
    (found : ∀ m ∈ seen, checked c m = true → m.got = true →
      let e := lookup m.key.hash
      e ∈ records ∧ e.key = m.key.hash ∧ e.counted = true ∧ m.key.time = time e.envelope) :
    (countedKeys records).Perm (due (target q ss)) := by
  have p := stackContents ok perm
  have g : ∀ t ∈ stack, Good t := by
    intro t ht
    obtain ⟨s,mem,picked⟩ := List.mem_filterMap.mp (perm.mem_iff.mp ht)
    exact pickGood q s (ok s mem) picked
  have a := popImports steps order g ((p.map Msg.key).nodup_iff.mpr unique) c
    (fun m hm => law m (p.mem_iff.mp hm)) records accepted time lookup found
  exact a.trans ((p.filter fresh).map (fun m : Msg => m.key.hash))

#print axioms built
#print axioms eraseItems
#print axioms childPrefix
#print axioms allBelow
#print axioms throughEdge
#print axioms miss
#print axioms distinctEdges
#print axioms selectExact
#print axioms selectedValid
#print axioms pickExact
#print axioms pickGood
#print axioms rootsExact
#print axioms stackContents
#print axioms completeSelection
#print axioms selectedImports

-- Rebuilding a projected root writes the entire accumulated label.
theorem reroot {c : Cursor} (whole : Whole c) (tail : Bits) :
    extend start (long 352 c.key ++ tail) = some (c,tail) := by
  cases c with
  | mk key left =>
    change key.length + left = 352 at whole
    have ok : key.length ≤ 352 := by omega
    have eq : 352 - key.length = left := by omega
    simp [extend,start,readLong key tail ok,eq]

theorem projectedPath (q : Bits) {t sub : Trie} (ok : valid t) (p : Path (cursor t))
    (got : select q t = some sub) :
    Path (cursor sub) ∧ Built (cursor sub) (erase sub) := by
  obtain ⟨v,path⟩ := selectedValid q ok p got
  exact ⟨.root (reroot (pathWhole path) []),built v⟩

theorem legalEdge {p c : Cursor} {b : Bool} (hp : Whole p) (hc : Whole c)
    (pre : List.IsPrefix (p.key ++ [b]) c.key) : Child p b c := by
  obtain ⟨suffix,eq⟩ := pre
  unfold Whole at hp hc
  rw [← eq,List.length_append,List.length_append,List.length_singleton] at hc
  have pos : p.left ≠ 0 := by omega
  have fits : suffix.length ≤ p.left - 1 := by omega
  have rest : p.left - 1 - suffix.length = c.left := by omega
  refine ⟨⟨p.key ++ [b],p.left - 1⟩,long (p.left - 1) suffix ++ [],[],?_,?_⟩
  · simp [descend,pos]
  · unfold extend
    rw [show (Cursor.mk (p.key ++ [b]) (p.left-1)).left = p.left - 1 from rfl,
      readLong suffix [] fits]
    change some (Cursor.mk ((p.key ++ [b]) ++ suffix) (p.left-1-suffix.length), []) = some (c,[])
    rw [eq,rest]

#print axioms reroot
#print axioms projectedPath
#print axioms legalEdge

-- The query can end inside a compressed label. Each leaf uses a full key.
private def sample : Trie :=
  .fork ⟨[true],351⟩
    (.leaf ⟨[true,false,true] ++ List.replicate 93 false ++ pack 256 2,0⟩ ⟨⟨1,2⟩,false,false,false⟩)
    (.leaf ⟨[true,true,false] ++ List.replicate 93 false ++ pack 256 3,0⟩ ⟨⟨1,3⟩,false,false,false⟩)

private def ids (q : Bits) :=
  (selected q sample).map (fun x => x.2.key.hash)

#guard ids [] == [2,3]
#guard ids [true] == [2,3]
#guard ids [false] == []
#guard ids [true,false] == [2]
#guard ids [true,true,false] == [3]
#guard ids [true,true,true] == []
#guard (roots [] [⟨false,some sample⟩,⟨true,none⟩]).isEmpty
#guard (contents (roots [true,false] [⟨true,some sample⟩,⟨true,some sample⟩])).length == 2

end QueueSelection
