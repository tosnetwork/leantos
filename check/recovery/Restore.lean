import ParcelHistory
import Reopen

namespace PairedHistory.Readback.Receipts.Reopen
open Inclusion.QueueValue

variable {x z : Snapshot} {ys : List Snapshot} {extra : List Row}

theorem checkpoint {catalog : History} {a b : Pair}
    (first : readPair catalog a = some (x.book,x.book))
    (last : readPair catalog b = some (z.book,z.book))
    (read : scan x ys = some (z,extra)) (same : a.shard = b.shard) :
    z = x ∧ extra = [] := by
  have l := (paired first).2.1
  have r := (paired last).2.1
  apply unchanged read
  rw [l,r,same]

theorem advancing {catalog : History} {a b : Pair}
    (first : readPair catalog a = some (x.book,x.book))
    (last : readPair catalog b = some (z.book,z.book))
    (read : scan x ys = some (z,extra)) :
    extra.map Row.tx = ledger ((through catalog b.shard).drop (through catalog a.shard).length) := by
  obtain ⟨init,fin,more,t,app⟩ := path read
  simp only [consistent,Bool.and_eq_true,beq_iff_eq] at init fin
  have eq := fin.1.1
  rw [more,List.map_append,init.1.1,app] at eq
  rw [← (paired first).2.1,← (paired last).2.1,app,List.drop_left]
  exact List.append_cancel_left (by simpa only [ledger,List.flatMap_append] using eq)

def outstanding (x : Snapshot) (keys : List String) :=
  keys.filter (fun k => !(paid x).contains k)

theorem reconcile (read : scan x ys = some (z,extra)) {keys : List String}
    (distinct : keys.Nodup) (covered : ∀ k ∈ keys, k ∈ paid z)
    (sourceKeys : ∀ k ∈ extra.filterMap credit, k ∈ keys) :
    (outstanding x keys).Perm (extra.filterMap credit) := by
  obtain ⟨eq,nd,old,_⟩ := effects read
  rw [eq,List.nodup_append] at nd
  apply (List.perm_ext_iff_of_nodup (distinct.sublist (List.filter_sublist)) nd.2.1).mpr
  intro k
  simp only [List.mem_filter,Bool.not_eq_true', ← Bool.not_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨h,n⟩
    have m := covered k h
    rw [eq,List.mem_append] at m
    exact m.resolve_left n
  · exact fun h => ⟨sourceKeys k h,fun m => old k m h⟩

theorem retained (read : scan x ys = some (z,extra)) {k : String}
    (done : k ∈ paid x) :
    k ∈ paid z ∧ k ∉ extra.filterMap credit := by
  obtain ⟨eq,_,old,_⟩ := effects read
  rw [eq]
  exact ⟨List.mem_append_left _ done,old k done⟩

variable {bits : Nat} {left right : List Delta} {s u v w : Inclusion.QueueValue.State}

def ids (ps : List Parcel) := ps.map Parcel.msg

theorem drain (ok : ∀ d ∈ left ++ right, test bits d = true)
    (a : Inclusion.QueueValue.linked s left u) (b : Inclusion.QueueValue.linked v right w)
    (empty : u.2 ++ w.2 = []) (noSend : (left ++ right).flatMap Delta.sent = []) :
    (s.2 ++ v.2).Perm ((left ++ right).flatMap Delta.removed) := by
  simpa only [empty,noSend,List.nil_append,List.append_nil] using combined ok a b

theorem resumed (read : scan x ys = some (z,extra))
    (ok : ∀ d ∈ left ++ right, test bits d = true)
    (a : Inclusion.QueueValue.linked s left u) (b : Inclusion.QueueValue.linked v right w)
    (empty : u.2 ++ w.2 = []) (noSend : (left ++ right).flatMap Delta.sent = [])
    (distinct : (ids (s.2 ++ v.2)).Nodup)
    (covered : ∀ k ∈ ids ((left ++ right).flatMap Delta.removed), k ∈ paid z)
    (sourceKeys : ∀ k ∈ extra.filterMap credit, k ∈ ids ((left ++ right).flatMap Delta.removed)) :
    (outstanding x (ids (s.2 ++ v.2))).Perm (extra.filterMap credit) ∧
    (∀ k ∈ paid x, k ∉ extra.filterMap credit) ∧
    charges z.book = charges x.book + (extra.map (fun r => r.tx.2)).sum := by
  have order := (drain ok a b empty noSend).map Parcel.msg
  obtain ⟨_,_,prior,_,fees⟩ := effects read
  exact ⟨reconcile read distinct (fun k h => covered k (order.mem_iff.mp h))
    (fun k h => order.mem_iff.mpr (sourceKeys k h)),prior,fees⟩

end PairedHistory.Readback.Receipts.Reopen
#print axioms PairedHistory.Readback.Receipts.Reopen.checkpoint
#print axioms PairedHistory.Readback.Receipts.Reopen.advancing
#print axioms PairedHistory.Readback.Receipts.Reopen.reconcile
#print axioms PairedHistory.Readback.Receipts.Reopen.retained
#print axioms PairedHistory.Readback.Receipts.Reopen.drain
#print axioms PairedHistory.Readback.Receipts.Reopen.resumed

namespace PairedHistory.Readback.Receipts.Reopen.RestoreExamples
open Inclusion.QueueValue
private def earlier : Row := ⟨("tx1",3),"F",false,"old"⟩
private def later : Row := ⟨("tx2",5),"F",false,"new"⟩
private def a : Block := ⟨(1,0,1,"a"),[earlier.tx],["old"],["old","new"]⟩
private def b : Block := ⟨(2,0,2,"b"),[later.tx],["new"],[]⟩
private def prior : Snapshot := ⟨[a],[earlier]⟩
private def finalBook : Snapshot := ⟨[a,b],[earlier,later]⟩
private def pending : List Parcel := [⟨"old","e",3,2,1⟩,⟨"new","f",4,1,2⟩]
private def replay (xs : List Snapshot) := (scan prior xs).map fun (z,extra) =>
  (paid z,extra.filterMap credit,charges z.book)

#guard replay [prior,prior] == some (["old"],[],3)
#guard replay [prior,finalBook,finalBook] == some (["old","new"],["new"],8)
#guard outstanding prior (ids pending) == ["new"]
#guard outstanding finalBook (ids pending) == []
#guard !decide ((ids pending).Perm ([later].filterMap credit))
#guard decide ((outstanding prior (ids pending)).Perm ([later].filterMap credit))
#guard outstanding prior ["new","old","new"] == ["new","new"]
#guard (replay [{finalBook with rows := [earlier,{later with inbound := "old"}]}]).isNone
#guard (replay [{finalBook with rows := [earlier,{later with tx := ("tx2",4)}]}]).isNone
#guard (replay [finalBook,prior]).isNone
end PairedHistory.Readback.Receipts.Reopen.RestoreExamples
