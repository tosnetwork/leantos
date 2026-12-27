-- Appended after the pinned source and the shared decision terms.
namespace RestartDriver
open DecisionMap
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure Program where
  phases : Nat
  flags : Nat
  validPhases : List Nat
  factor : Nat
  conflict : Nat

def render (p : Program) : String :=
  "#![dialect(Rust)]\nfn main() {\n    for i in 0u8.." ++ toString p.phases ++ "u8 {\n" ++
  "        let phase = validator::recover(i);\n" ++
  "        assert!(" ++ String.intercalate " || " (p.validPhases.map (fun i => "phase == " ++ toString i)) ++ ");\n" ++
  "        for b in 0u8.." ++ toString p.flags ++ "u8 {\n" ++
  "            println!(\"{} {}\", " ++ toString p.factor ++ "*i+b, restart::action(phase, b == " ++ toString p.conflict ++ "));\n" ++
  "        }\n    }\n}\n"

abbrev Row := Nat × Nat
def run (p : Program) : Option (List Row) := do
  let rows ← (List.range p.phases).mapM fun i => do
    guard (i ≤ 8)
    let phase := common_recover i
    guard (phase ∈ p.validPhases)
    (List.range p.flags).mapM fun b => do
       let key := p.factor*i+b
       guard (key < 256)
       return (key,common_action phase (decide (b = p.conflict)))
  return rows.flatten

def ordered := (List.range 18).map (fun k => (k,Restart.action (k/2) (decide (k%2 = 1))))
def text (xs : List Row) := String.join (xs.map fun (k,v) => toString k ++ " " ++ toString v ++ "\n")
def bytes (xs : List Row) := (text xs).toList.map Char.toNat
def command (p : Program) (_args : List String) (_stdin : List Nat) : Option (Nat × List Nat × List Nat) :=
  (run p).map (fun rs => (0,bytes rs,[]))

def program : Program := ⟨9,2,[0,3,6],2,1⟩

theorem actualSource : render program = source := by decide

theorem primitive (i : Fin 9) (b : Bool) :
    common_recover i = LEANTOS.step i 9 ∧ common_recover i ∈ [0,3,6] ∧
    common_action (common_recover i) b = Restart.action i b := by
  have h : ∀ j : Fin 9, common_recover j ∈ [0,3,6] := by decide
  exact ⟨DecisionMap.recover i, h i, DecisionMap.restart i b⟩

theorem fields : ∀ k : Fin 18,
    let phase := k.val/2
    let conflict := decide (k.val%2 = 1)
    phase < 9 ∧ 2*phase + k.val%2 = k.val ∧ 2*phase < 256 ∧ k.val < 256 ∧
    Restart.action phase conflict < 4 ∧
    (Restart.action phase conflict = 3 ↔ conflict = true ∧ phase ∈ [2,3,4,5,6,8]) ∧
    (Restart.action phase conflict = 2 ↔ conflict = false ∧ phase ∈ [5,6]) := by decide

-- A second recovery of the durable phase yields the same decision at every key.
theorem repeated :
    (List.range 18).map (fun k =>
      (k,Restart.action (LEANTOS.step (k/2) 9) (decide (k%2 = 1)))) = ordered := by
  unfold ordered
  apply List.map_congr_left
  intro k hk
  have h : k < 18 := List.mem_range.mp hk
  exact Prod.ext rfl (Restart.retries ⟨k/2,by omega⟩ _).1.symm

def expected : List Nat :=
  "0 0\n1 0\n2 0\n3 0\n4 1\n5 3\n6 1\n7 3\n8 1\n9 3\n10 2\n11 3\n12 2\n13 3\n14 0\n15 0\n16 1\n17 3\n".toList.map Char.toNat

theorem complete : run program = some ordered := by decide
theorem exactKeys : ordered.map Prod.fst = List.range 18 := by decide
theorem stdout : bytes ordered = expected := by decide

theorem observed (args : List String) (stdin : List Nat) :
    command program args stdin = some (0,expected,[]) := by
  simp [command,complete,stdout]

example : run { program with phases := 8 } ≠ some ordered := by decide
example : run { program with flags := 1 } ≠ some ordered := by decide
example : run { program with validPhases := [0,3] } = none := by decide
example : run { program with factor := 255 } = none := by decide
example : run { program with conflict := 0 } ≠ some ordered := by decide
example : expected.length = 80 := by decide
end RestartDriver

#print axioms RestartDriver.actualSource
#print axioms RestartDriver.primitive
#print axioms RestartDriver.fields
#print axioms RestartDriver.repeated
#print axioms RestartDriver.complete
#print axioms RestartDriver.exactKeys
#print axioms RestartDriver.stdout
#print axioms RestartDriver.observed
