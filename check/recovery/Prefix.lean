import Receipts

namespace PairedHistory.Readback.Receipts

theorem owner_prefix {a b : List Row} {m : String}
    (mem : m ∈ a.filterMap credit) : owner (a ++ b) m = owner a m := by
  induction a with
  | nil => simp at mem
  | cons r rs ih =>
    by_cases hit : credit r = some m
    · simp [owner,hit]
    · have rest : m ∈ rs.filterMap credit := by
        obtain ⟨x,hx,h⟩ := List.mem_filterMap.mp mem
        rcases List.mem_cons.mp hx with eq|later
        · exact False.elim (hit (eq ▸ h))
        exact List.mem_filterMap.mpr ⟨x,later,h⟩
      have miss : (credit r == some m) = false := by simp [hit]
      simpa [owner,List.find?,miss] using ih rest

theorem smaller (a b : List Row) (h t : History)
    (ok : consistent (a ++ b) (h ++ t) = true) (size : a.length = (ledger h).length) :
    consistent a h = true := by
  simp only [consistent,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    Option.all_eq_true,List.map_append] at ok ⊢
  obtain ⟨⟨all,nd⟩,back⟩ := ok
  have eq := congrArg (List.take a.length) all
  have first : a.map Row.tx = ledger h := by
    have n : (a.map Row.tx).length = a.length := List.length_map _
    rw [show ledger (h ++ t) = ledger h ++ ledger t from List.flatMap_append] at eq
    rw [← n,List.take_left,n,size,List.take_left] at eq
    exact eq
  refine ⟨⟨first, (List.nodup_append.mp nd).1⟩,?_⟩
  intro r mem m hit
  rw [← owner_prefix (b:=b) (List.mem_filterMap.mpr ⟨r,mem,hit⟩)]
  exact back r (List.mem_append_left _ mem) m hit

theorem resume (rows : List Row) (h t : History)
    (ok : consistent rows (h ++ t) = true) :
    let start := rows.take (ledger h).length
    consistent start h = true ∧
    (h ++ t).flatMap (credited (source rows)) =
      h.flatMap (credited (source start)) ++ (rows.drop (ledger h).length).filterMap credit ∧
    ∀ m ∈ h.flatMap (credited (source start)),
      m ∉ (rows.drop (ledger h).length).filterMap credit := by
  have len : (ledger h).length ≤ rows.length := by
    have q := ok
    simp only [consistent,Bool.and_eq_true,beq_iff_eq] at q
    have n := congrArg List.length q.1.1
    simp [ledger] at n
    simp [ledger]
    omega
  have good := smaller (rows.take (ledger h).length) (rows.drop (ledger h).length) h t
    (by simpa using ok) (by simp [Nat.min_eq_left len])
  have combine : rows.filterMap credit = (rows.take (ledger h).length).filterMap credit ++
      (rows.drop (ledger h).length).filterMap credit := by
    rw [← List.filterMap_append,List.take_append_drop]
  obtain ⟨proj,nd⟩ := project ok
  rw [proj,combine] at nd
  dsimp only
  rw [proj,combine,(project good).1]
  exact ⟨good,rfl,fun m a b => (List.nodup_append.mp nd).2.2 m a m b rfl⟩

namespace Cuts
private def paid : Row := ⟨("x",5),"F",false,"m"⟩
private def skipped : Row := ⟨("y",7),"I",true,"s"⟩
private def extra : Row := ⟨("z",3),"I",false,"n"⟩
private def old : Block := ⟨(1,0,1,"a"),[paid.tx,skipped.tx],["m"],["n"]⟩
private def pause : Block := ⟨(2,0,2,"b"),[],[],["n"]⟩
private def nextRow : Block := ⟨(3,0,3,"c"),[extra.tx],["n"],[]⟩
private def rows := [paid,skipped,extra]
private def cut := (ledger [old,pause]).length

#guard consistent rows [old,pause,nextRow]
#guard consistent (rows.take cut) [old,pause]
#guard consistent (rows.take 0) []
#guard !consistent (rows.take [old].length) [old]
#guard !consistent (rows.take (cut+1)) [old,pause]
#guard owner (rows.take cut) "m" == owner rows "m"
#guard owner (rows.take cut) "n" == none
#guard (rows.take cut).filterMap credit == ["m"]
#guard (rows.drop cut).filterMap credit == ["n"]
#guard !(consistent [paid,skipped,{extra with inbound := "m"}] [old,pause,nextRow])

end Cuts

end PairedHistory.Readback.Receipts
#print axioms PairedHistory.Readback.Receipts.owner_prefix
#print axioms PairedHistory.Readback.Receipts.smaller
#print axioms PairedHistory.Readback.Receipts.resume
