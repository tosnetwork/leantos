import ReplayRows
namespace Cells.SharedGraph.Multiple
open Layered (Item Wire)
open Cells.Union (Child)
variable {h : Roots.Hash} {lim : Nat} {cs : List Item} {xs : List Child}
  {raw dst rs : List Nat} {back : Bool}

inductive SinkEvent where
  | begin
  | persist (row : Child)
  | abort
  | finish
  deriving DecidableEq

-- Remaining callback count is one-based. Zero disables the requested stop.
def drive : Nat → List Child → List SinkEvent
  | _,[] => [.finish]
  | 1,x::_ => [.persist x,.abort]
  | n,x::rest => .persist x :: drive (n-1) rest

theorem aborted (ys : List Child) (k : Nat) (hk : k < ys.length) :
    drive (k+1) ys = (ys.take (k+1)).map SinkEvent.persist ++ [.abort] := by
  induction k generalizing ys with
  | zero => cases ys with
    | nil => contradiction
    | cons => rfl
  | succ k ih =>
    cases ys with
    | nil => contradiction
    | cons x rest =>
      simp only [List.length_cons] at hk
      rw [drive] <;> try omega
      simp [ih rest (by omega)]

theorem finished (ys : List Child) :
    drive 0 ys = ys.map SinkEvent.persist ++ [.finish] := by
  induction ys with
  | nil => rfl
  | cons x rest ih => simp [drive,ih]

def internal (rs : List Nat) (p : Item × Nat) : Bool :=
  !p.1.2.2.isEmpty && !rs.contains p.2

def interruptedFlags (rs : List Nat) (cs : List Item) (n : Nat) :=
  let seen := cs.zipIdx.reverse.take n
  19 + (if seen.any (internal rs) then 8 else 0)

theorem flagsIff (rs : List Nat) (cs : List Item) (n : Nat) :
    interruptedFlags rs cs n = 27 ↔
      ∃ p ∈ cs.zipIdx.drop (cs.length - n), p.1.2.2 ≠ [] ∧ p.2 ∉ rs := by
  simp only [interruptedFlags,List.take_reverse,List.length_zipIdx,List.any_reverse]
  split <;> simp_all [List.any_eq_true,internal]
  assumption

structure StreamReceipt where
  ended : Bool
  roots : List Child
  flags : Nat
  cursor : Nat
  delivered : List Child
  deriving DecidableEq

def stopped (h : Roots.Hash) (dir : Bool) (lim start n : Nat)
    (rs : List Nat) (cs : List Item) (ws : List Wire) : Option StreamReceipt := do
  let (_,log) ← partialPass h dir lim ws n
  if n == 0 || n > ws.length then none else
    return ⟨true,[],interruptedFlags rs cs n,start + (comesFrom rs cs).total,log⟩

theorem cursorEnd (ss : List Nat) (out : List Item) :
    (comesFrom ss out).total = (Normal.emit true true true ss out).length := by
  unfold Normal.emit
  rw [Prefixes.size]
  rfl

theorem stoppedReceipt (bytes : Inverse.Bytes raw)
    (read : decode h back lim raw = some (rs,cs,xs))
    (ok : structural h back lim raw = some dst) :
    ∃ ss out ys wires, out.mapM Layered.project = some wires ∧
      (∀ dir, decode h dir lim dst = some (ss,out,ys)) ∧
      Layered.lookup ys ss = Layered.lookup xs rs ∧
      wires.length = ys.length ∧
      (.begin :: drive 0 ys.reverse) =
        .begin :: (ys.reverse.map SinkEvent.persist ++ [.finish]) ∧
      ∀ dir start k, k < wires.length →
        let n := k+1
        let log := ys.reverse.take n
        stopped h dir lim start n ss out wires =
          some ⟨true,[],interruptedFlags ss out n,start + dst.length,log⟩ ∧
        (.begin :: drive n ys.reverse) = .begin :: (log.map SinkEvent.persist ++ [.abort]) ∧
        log.length = n := by
  obtain ⟨ss,out,ys,e,_,_,_,_,_,p,r⟩ := produced bytes read ok
  obtain ⟨ws,w,len,pass⟩ := passComplete (p false)
  refine ⟨ss,out,ys,ws,w,p,r,len,by rw [finished],?_⟩
  intro dir start k bound
  have b : k < ys.reverse.length := by simp [←len,bound]
  refine ⟨?_,by rw [aborted _ _ b],by rw [List.length_take,Nat.min_eq_left b]⟩
  simp [stopped,prefixEq (pass dir) len,show ¬k+1 > ws.length by omega,cursorEnd,e]
end Cells.SharedGraph.Multiple
#print axioms Cells.SharedGraph.Multiple.aborted
#print axioms Cells.SharedGraph.Multiple.finished
#print axioms Cells.SharedGraph.Multiple.flagsIff
#print axioms Cells.SharedGraph.Multiple.cursorEnd
#print axioms Cells.SharedGraph.Multiple.stoppedReceipt

open Cells.SharedGraph in
#guard Multiple.drive 1 [(0,[])] == [.persist (0,[]),.abort]
open Cells.SharedGraph in
#guard Multiple.drive 0 [(0,[])] == [.persist (0,[]),.finish]
