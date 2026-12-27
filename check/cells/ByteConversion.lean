-- Appended to the common rendering of ByteConversion.antt.
namespace ByteConversion
open CellWords Cells.Wide

def load (bs : List Nat) (a : Nat) : Nat → Option Nat
  | 0 => some 0
  | w+1 => do
    let x ← load bs a w
    if common_wordReady x = 1 then
      let b ← bs[a+w]?
      some (common_wordNext x b)
    else none

def put : Nat → Nat → List Nat
  | 0, _ => []
  | w+1, x => put w (common_emitHigh x) ++ [common_emitLow x]

theorem loadExact (bs : List Nat) (a w : Nat) :
    load bs a w = wordLoop bs a w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [load,wordLoop,ih]
    simp [common_wordReady,common_wordNext]

theorem loadRange (bs : List Nat) (a w : Nat) (width : w ≤ 8)
    (bytes : ∀ b ∈ bs, b < 256) :
    load bs a w = none ↔ (bs.drop a).length < w := by
  rw [loadExact,refused bs a w width bytes]

theorem loadTail (bs : List Nat) (a w : Nat) (width : w ≤ 8)
    (bytes : ∀ b ∈ bs, b < 256) :
    consume w (bs.drop a) = (load bs a w).map (fun x => (x,bs.drop (a+w))) := by
  rw [loadExact,readAt bs a w width bytes]

theorem putExact (x w : Nat) : put w x = emit w x := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => rw [put,emit,ih]; rfl

theorem appendExact (out : List Nat) (x w : Nat) :
    emitLoop out x w w = out ++ put w x := by rw [putExact,emitExact]

theorem roundTrip (out tail : List Nat) (x w : Nat) (width : w ≤ 8)
    (pre : ∀ b ∈ out, b < 256) (post : ∀ b ∈ tail, b < 256) :
    load (out ++ put w x ++ tail) out.length w = some (x % 256^w) := by
  rw [loadExact,←appendExact,readBack out tail x w width pre post]

theorem copyExact (bs : List Nat) (a w x : Nat) (width : w ≤ 8)
    (bytes : ∀ b ∈ bs, b < 256) (ok : load bs a w = some x) :
    put w x = (bs.drop a).take w := by
  have h := loadTail bs a w width bytes
  rw [ok,Option.map_some] at h
  rw [putExact]
  apply emitRead _ _ _ (fun b hb => bytes b (List.mem_of_mem_drop hb))
  rw [List.drop_drop]
  exact h

#guard load [1,2,3] 1 2 = some 515
#guard load [1,2,3] 2 2 = none
#guard load (List.replicate 8 255) 0 8 = some 18446744073709551615
#guard put 0 3 = []
#guard put 3 0x102 = [0,1,2]
#guard put 2 0x10203 = [2,3]
end ByteConversion

#print axioms ByteConversion.loadExact
#print axioms ByteConversion.loadRange
#print axioms ByteConversion.loadTail
#print axioms ByteConversion.putExact
#print axioms ByteConversion.appendExact
#print axioms ByteConversion.roundTrip
#print axioms ByteConversion.copyExact
