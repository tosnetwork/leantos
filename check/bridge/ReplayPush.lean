namespace ReplayPush
open Machine
open VMMap (dataHeader dataOctets dataRefs)
open ReplayBitStore (scan scanExact fromWord wordExact)

abbrev Tokens := List Nat
abbrev Result := Nat × Nat × List Nat
open ReplayState (tagged)

def dataWindow (head : Nat) (code : Tokens) :=
  scan head head ((code.flatMap (fromWord 8)).drop head)

theorem windowExact (head : Nat) (code : Tokens) :
    dataWindow head code = DataPush.window head code := by
  have h : fromWord 8 = DataPush.byteBits := funext (wordExact 8)
  rw [dataWindow,h,scanExact,DataPush.window]

def consume : Nat → Tokens → Nat × Tokens
  | i,[] => (i,[])
  | i,b::xs =>
    let out := consume (if b = 136 then i+1 else i) xs
    (out.1,(if b = 136 then 256+i else b-112)::out.2)

theorem consumeExact (i : Nat) (body : Tokens) :
    consume i body = (i + body.count 136,DataPush.execute i body) := by
  induction body generalizing i with
  | nil => simp [consume,DataPush.execute]
  | cons b xs ih =>
    by_cases h : b = 136 <;> simp [consume,DataPush.execute,h,ih] <;> omega

def dataReady (body : Tokens) (saved : Nat) :=
  body.all (fun b => b == 136 || (112 ≤ b && b ≤ 122)) && (consume 0 body).1 == saved

theorem readyExact (body : Tokens) (saved : Nat) :
    dataReady body saved = DataPush.probe body saved := by
  simp [dataReady,consumeExact,DataPush.probe]

def push (g refs : Nat) (code : Tokens) : Option Result := do
  let k := code[0]?.getD 0
  let b := code[1]?.getD 0
  let c := code[2]?.getD 0
  let head := common_dataHeader k
  let size := common_dataOctets k b c
  let count := common_dataRefs k b
  if count > 4 then return ← none
  let base := 10+head
  if common_dataFault code.length size refs count ≠ 0 then
    let used := Builder.spend g 0 [base,50]
    return if used > g then (14,used,[used]) else (6,used,[0])
  if refs ≠ count then return ← none
  let call := code.length > size
  let cont := k == 138 || k ≥ 142
  let body := if k = 138 then [113] else (code.take size).drop (head/8)
  let saved := if k = 138 then 0 else count
  if call && !(cont && code.drop size == [216] && dataReady body saved) then return ← none
  let load := if common_dataCold k then [100] else []
  let extra := if call then List.replicate (body.length+1) 18 ++ [5] else []
  let used := Builder.spend g 0 ([base] ++ load ++ extra ++ [5])
  if used > g then return (14,used,[used])
  let values := if call then 5 :: (consume 0 body).2 else if cont then 4::saved::body
    else if k ≤ 137 then [k-136] else [3,head,dataWindow head code,count]
  return (0,used,values)

theorem pushExact (g refs : Nat) (code : Tokens) (hc : code[2]?.getD 0 < 256) :
    push g refs code = DataPush.run g refs code := by
  let k := code[0]?.getD 0
  let b := code[1]?.getD 0
  let c := code[2]?.getD 0
  have fault (x y a d : Nat) : common_dataFault x y a d ≠ 0 ↔ x < y ∨ a < d := by
    unfold common_dataFault;grind
  have cold : common_dataCold k = true ↔ k = 137 ∨ k = 138 := by unfold common_dataCold;grind
  simp only [push,DataPush.run,← show k = code[0]?.getD 0 by rfl,← show b = code[1]?.getD 0 by rfl,← show c = code[2]?.getD 0 by rfl,dataHeader k b c,dataRefs k b c,dataOctets k b c hc,
      fault,readyExact,cold,consumeExact,windowExact,List.replicate_succ,List.cons_append,
      show k ≤ 137 ↔ k < 138 by omega]
  rfl

def route (raw : Bool) (key op : Nat) (args : Tokens) : Option Tokens :=
  match op,args with
  | 2016,g::r::n::code =>
    let k := code[0]?.getD 0
    if g < 2^32 ∧ r ≤ 4 ∧ n ≥ 1 ∧ n ≤ 127 ∧ 136 ≤ k ∧ k < 160 ∧
      code.length = n ∧ code.all (· ≤ 255) then
      (if raw then push g r code else DataPush.run g r code).map (tagged key)
    else none
  | _,_ => ReplayVariable.route raw key op args

theorem thirdByte (code : Tokens) (h : code.all (· ≤ 255)) : code[2]?.getD 0 < 256 := by
  by_cases q : 2 < code.length
  · rw [List.getElem?_eq_getElem q]
    have b := List.all_eq_true.mp h code[2] (List.getElem_mem q)
    simp at b
    simp;omega
  · simp [List.getElem?_eq_none (by omega : code.length ≤ 2)]

theorem routeExact : route true = route false := by
  funext key op args
  unfold route
  split
  · rename_i g r n code
    simp only
    split
    · rename_i h
      simp [pushExact g r code (thirdByte code h.2.2.2.2.2.2.2)]
    · rfl
  · rw [ReplayVariable.routeExact]
end ReplayPush
#print axioms ReplayPush.windowExact
#print axioms ReplayPush.consumeExact
#print axioms ReplayPush.readyExact
#print axioms ReplayPush.pushExact
#print axioms ReplayPush.thirdByte
#print axioms ReplayPush.routeExact
