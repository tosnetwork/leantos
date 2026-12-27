import Reencode

namespace Cells.SharedGraph.Multiple.SharedView
open Reencode (Packet)
open Reindex (Table Valid slot)

variable {cs ds : List Record} {rs ss : List Nat} {t u : Table}

theorem fixed (h : Valid cs ds rs ss t) (k : Valid ds cs ss rs u)
    {i : Nat} (hi : i < cs.length) : slot u (slot t i) = i := by
  induction Reindex.noDead k hi with
  | root r =>
    obtain ⟨j,hj⟩ := List.getElem?_of_mem r
    have a := Reindex.rootOrder h j hj
    have b := Reindex.rootOrder k j a
    rw [hj] at b
    exact (Option.some.inj b).symm
  | edge a e hj ih =>
    obtain ⟨c,src,dst,_⟩ := Reindex.assigned h (Reindex.retained h a)
    rw [e] at src
    cases src
    obtain ⟨d,s,r,_⟩ := Reindex.assigned k (Reindex.retained k (Reindex.mapped h a))
    rw [dst] at s
    cases s
    rw [ih (Reindex.retained h a).1,e] at r
    have z := congrArg Record.refs (Option.some.inj r)
    obtain ⟨j,hj⟩ := List.getElem?_of_mem hj
    have w := congrArg (fun l => l[j]?) z
    simp [Reindex.move,hj] at w
    exact w.symm

structure Agreement (p q : Packet) where
  toRight : Table
  toLeft : Table
  right : Valid (Reachable.keys p.rows) (Reachable.keys q.rows) p.roots q.roots toRight
  left : Valid (Reachable.keys q.rows) (Reachable.keys p.rows) q.roots p.roots toLeft

def certify (p q : Packet) : Except String (Agreement p q) :=
  let c := Reachable.keys p.rows
  let d := Reachable.keys q.rows
  let a := Reindex.infer c d p.roots q.roots
  let b := Reindex.infer d c q.roots p.roots
  if h : Reindex.verify c d p.roots q.roots a then
    if k : Reindex.verify d c q.roots p.roots b then
      .ok ⟨a,b,Reindex.validIff.mp h,Reindex.validIff.mp k⟩
    else .error "back"
  else .error "forward"

def follow (p : Packet) (i : Nat) : List Nat → Option Nat
  | [] => some i
  | j::js => do
    let c ← (Reachable.keys p.rows)[i]?
    let k ← c.refs[j]?
    follow p k js

def target (p : Packet) (root : Nat) (js : List Nat) :=
  p.roots[root]?.bind fun i => follow p i js

variable {p q : Packet}

theorem forward (h : Valid (Reachable.keys p.rows) (Reachable.keys q.rows) p.roots q.roots t)
    (i : Nat) (live : Reindex.Live (Reachable.keys p.rows) t i) (js : List Nat) :
    follow q (slot t i) js = (follow p i js).map (slot t) := by
  induction js generalizing i with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨c,src,dst,children⟩ := Reindex.assigned h live
    simp only [follow,src,dst,Reindex.move,bind,Option.bind,List.getElem?_map]
    cases got : c.refs[j]? with
    | none => rfl
    | some k =>
      exact ih k (children k (List.mem_of_getElem? got)).1

theorem route (h : Valid (Reachable.keys p.rows) (Reachable.keys q.rows) p.roots q.roots t)
    (root : Nat) (js : List Nat) :
    target q root js = (target p root js).map (slot t) := by
  unfold target
  rw [←h.roots,List.getElem?_map]
  cases got : p.roots[root]? with
  | none => rfl
  | some k => exact forward h k (h.starts k (List.mem_of_getElem? got)) js

theorem sharedPaths (h : Valid (Reachable.keys p.rows) (Reachable.keys q.rows) p.roots q.roots t)
    (k : Valid (Reachable.keys q.rows) (Reachable.keys p.rows) q.roots p.roots u)
    (i j : Nat) (a b : List Nat) :
    (target p i a).isSome = true ∧ target p i a = target p j b ↔
    (target q i a).isSome = true ∧ target q i a = target q j b := by
  constructor
  · rintro ⟨e,m⟩
    rw [route h,route h,m]
    simp [←m,e]
  · rintro ⟨e,m⟩
    rw [route k,route k,m]
    simp [←m,e]

abbrev Path := Nat × List Nat
abbrev Content := Bool × Bool × List Nat × Nat
def readAt (p : Packet) (i : Nat) : List Nat → Option Content
  | [] => (Reachable.keys p.rows)[i]?.map (fun r => (r.special,r.odd,r.payload,r.refs.length))
  | j::js => do
    let c ← (Reachable.keys p.rows)[i]?
    let k ← c.refs[j]?
    readAt p k js

theorem contents (h : Valid (Reachable.keys p.rows) (Reachable.keys q.rows) p.roots q.roots t)
    (i : Nat) (live : Reindex.Live (Reachable.keys p.rows) t i) (js : List Nat) :
    readAt p i js = readAt q (slot t i) js := by
  induction js generalizing i with
  | nil =>
    obtain ⟨c,src,dst,_⟩ := Reindex.assigned h live
    simp [readAt,src,dst,Reindex.move]
  | cons j js ih =>
    obtain ⟨c,src,dst,children⟩ := Reindex.assigned h live
    simp only [readAt,src,dst,Reindex.move,bind,Option.bind,List.getElem?_map]
    cases got : c.refs[j]? with
    | none => rfl
    | some k => exact ih k (children k (List.mem_of_getElem? got)).1

structure View where
  read : Path → Option Content
  aliasAt : Path → Path → Prop

def view (p : Packet) : View :=
  ⟨fun (i,a) => p.roots[i]?.bind fun k => readAt p k a,
   fun (i,a) (j,b) => (target p i a).isSome = true ∧ target p i a = target p j b⟩

theorem identical (cert : Agreement p q) : view p = view q := by
  unfold view
  congr 1
  · funext ⟨i,a⟩
    simp only [←cert.right.roots,List.getElem?_map]
    cases got : p.roots[i]? with
    | none => rfl
    | some k => exact contents cert.right k (cert.right.starts k (List.mem_of_getElem? got)) a
  · funext ⟨i,a⟩ ⟨j,b⟩
    exact propext (sharedPaths cert.right cert.left i j a b)

end Cells.SharedGraph.Multiple.SharedView
#print axioms Cells.SharedGraph.Multiple.SharedView.fixed
#print axioms Cells.SharedGraph.Multiple.SharedView.forward
#print axioms Cells.SharedGraph.Multiple.SharedView.route
#print axioms Cells.SharedGraph.Multiple.SharedView.sharedPaths
#print axioms Cells.SharedGraph.Multiple.SharedView.contents
#print axioms Cells.SharedGraph.Multiple.SharedView.identical

namespace Cells.SharedGraph.Multiple.SharedView
private def leaf : Layered.Item := (⟨false,false,[1],[]⟩,0,[])
private def twin : Reencode.Packet := ⟨false,false,1,1,[0,1],[leaf,leaf]⟩
private def aliasPair : Reencode.Packet := ⟨false,false,1,1,[0,0],[leaf]⟩
private def verdict (p q : Reencode.Packet) :=
  match certify p q with
  | .ok _ => "accepted"
  | .error e => e

-- Collapsing equal leaves preserves individual payloads but loses sharing information.
#guard verdict twin aliasPair == "back"
#guard verdict aliasPair twin == "forward"
#guard verdict twin { twin with roots := [1,0] } == "accepted"
end Cells.SharedGraph.Multiple.SharedView
