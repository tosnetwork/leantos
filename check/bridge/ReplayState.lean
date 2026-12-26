
namespace ReplayState
open Machine
open VMMap (wireTag paramError paramCharge paramStatus globalSize globalRead globalValue globalCost globalStatus addressSpan addressShape addressEntry addressSpace addressFault addressFlag addressWorkchain wireFault wireResult wireCost queryError queryWidth queryGas queryStorage queryForward queryOriginal)
abbrev Receipt := Nat × Nat × List Nat

def answer (code cost : Nat) (stack : List Nat) : Receipt :=
  if code = 14 then (14,cost,[cost]) else if code ≠ 0 then (code,cost,[0]) else (0,cost,stack)

def param (k s g : Nat) :=
  let width := common_paramWidth k
  answer (common_paramStatus k s g) (common_paramCharge k s g)
    ([55,common_paramValue k s] ++ if width = 0 then [] else [width])

theorem paramFull (k s g : Nat) (small : k < 273 → s ≤ 5) :
    param k s g = ParamRead.run k s g := by
  have err : common_paramError k s ≠ 14 := by
    unfold common_paramError common_paramOuter
    grind
  simp only [param,paramStatus _ _ _ small,paramCharge _ _ _ small,common_paramWidth,
    ParamRead.run,ParamRead.execute,ParamRead.finish,paramError k s small]
  by_cases h : k = 17 <;> simp [answer,h] <;> grind

def globals (k i n s g : Nat) :=
  let cost := common_globalCost k i n s g
  let len := common_globalSize k i n s
  let out := len :: (List.range len).map (common_globalValue k i n s)
  answer (common_globalStatus cost g s) cost (if k < 2 then common_globalRead n i :: out else out)

theorem globalFull (k i n s g : Nat) :
    globals k i n s g = GlobalReg.run k i n s g := by
  have val : common_globalValue k i n s = GlobalReg.item k i n s :=
    funext (globalValue k i n s)
  have err : GlobalReg.fault s ≠ 14 := by unfold GlobalReg.fault;grind
  simp only [globals,globalStatus]
  simp only [globalCost,globalSize,globalRead,GlobalReg.width,val,
    ← GlobalReg.values.eq_def]
  simp only [GlobalReg.stack,GlobalReg.width,GlobalReg.run,answer]
  grind

def bill (e cost g : Nat) (out : List Nat) : Receipt :=
  if cost > g then (14,cost,[cost]) else if e ≠ 0 then (e,cost,[0]) else (0,cost,out)

def dict (k t n r bit b g : Nat) :=
  let a := wireTag k t bit
  let ok := common_wireValid k n r a
  let e := common_wireFault k (common_wireEntry k t b) ok
  bill e (common_wireCost b e g) g
    [common_wireForm k ok,common_wireBits k n ok,common_wireRefs k r a ok,common_wireFlag k ok]

theorem dictFull (k t n r bit b g : Nat) (op : k < 8) (tag : t ≤ 3) :
    dict k t n r bit b g = DictWire.run k t n r bit b g := by
  have h := wireResult k t n r bit b op tag
  simp only [dict,wireFault _ _ _ _ _ _ tag,wireCost,bill,DictWire.run]
  grind

def ident (p : Nat) := if p = 0 then 0 else if p = 1 then 1 else
  if p = 2 then 2147483647 else if p = 3 then 2147483648 else 4294967295

theorem gid : ∀ p : Fin 5, ident p = ConfigQuery.gid p := by decide

def values (k p a x : Nat) (mc : Bool) :=
  let hit := decide (a = 0 ∧ x = 19)
  let v := if k < 2 then (if hit then ident p else 0)
    else if k < 5 then k-2 else if k = 5 then ident p
    else if k = 6 ∨ k = 10 then common_queryGas x mc (k == 10)
    else if k = 7 then common_queryStorage x (x+1) (x+2) mc
    else if k = 9 then common_queryOriginal (if a = 4 then 9223372036854775808 else x) mc
    else if k = 12 then (if hit then 123 else 0) else common_queryForward x (x+1) mc (k == 11)
  [common_queryForm k hit,v]

theorem queryValues (k p a x : Nat) (mc : Bool) (hp : p ≤ 4) :
    values k p a x mc = ConfigQuery.output k p a x mc := by
  have e : ident p = ConfigQuery.gid p := gid ⟨p,by omega⟩
  simp only [values,e,queryGas,queryStorage,queryOriginal,queryForward,
    ConfigQuery.output,common_queryForm,decide_eq_true_eq,show (2:Nat)^63 = 9223372036854775808 by decide]
  grind

def queryFee (g w load e : Nat) :=
  let u := if w ≤ g then w+load else w
  if u ≤ g then u + (if e = 0 then 5 else 50) else u

theorem queryCharge (g w l e : Nat) :
    queryFee g w l e = Page.charge g 0 ([w] ++ (if l = 0 then [] else [l]) ++
      [if e = 0 then 5 else 50]) := by
  by_cases h : l = 0 <;> simp [h,queryFee,Page.charge] <;> grind

def query (k p a x : Nat) (mc : Bool) (g : Nat) :=
  let e := common_queryError k a
  let cost := queryFee g (common_queryWidth k) (common_queryLoad k a e) e
  bill e cost g (values k p a x mc)

theorem queryFull (k p a x : Nat) (mc : Bool) (g : Nat) (hp : p ≤ 4) :
    query k p a x mc g = ConfigQuery.run k p a x mc g := by
  have h := queryWidth k p a x g mc
  dsimp only at h
  simp only [query,queryCharge,← h]
  simp only [queryError,queryValues _ _ _ _ _ hp,ConfigQuery.run,bill]
  grind

def addrOk (k t h n r b : Nat) :=
  let absent := decide (14 ≤ k ∧ t = 1)
  let slice := t == 3 && (common_addressKind k h && common_addressShape k (common_addressSpan h) n r)
  (absent || slice) && (k < 12 || common_addressSpace b (if absent then 2 else common_addressSpan h))

theorem addrValid (k t h n r b : Nat) : addrOk k t h n r b = Address.valid k t h n r b := by
  simp only [addrOk,addressShape,addressSpace]
  by_cases a : 14 ≤ k ∧ t = 1
  · simp [a,show ¬k < 12 by omega]
  · simp [a]

def addrForm (k h : Nat) (ok : Bool) :=
  let load := decide (k < 2 ∨ 8 ≤ k ∧ k < 12)
  if !ok then (if k ≥ 12 then 9 else if load then 7 else 8)
  else if k ≥ 12 then 6 else if load then (if k ≥ 10 ∧ h < 512 then 2 else 1)
  else if k < 4 then 3 else if k < 6 then 4 else 5

theorem formExact (k h : Nat) (ok : Bool) : addrForm k h ok = Address.form k h ok := by
  cases ok <;> simp [addrForm,Address.form,Address.load] <;> grind

def addrData (k t h : Nat) (ok : Bool) (words : List Nat) :=
  let form := addrForm k h ok
  let width := if k ≥ 14 ∧ t = 1 then 2 else common_addressSpan h
  let wc := if ok ∧ h ≥ 1024 ∧ h < 1280 then common_addressWorkchain h else 0
  [form, if ok then width else 0,wc,common_addressFlag k ok] ++ (if form = 4 then words else [])

theorem addrPayload (k t h n r b : Nat) (words : List Nat) :
    addrData k t h (addrOk k t h n r b) words =
    Address.output k t h (Address.valid k t h n r b) words := by
  have w : 1024 ≤ h → h < 1280 → common_addressWorkchain h = Address.wc h :=
    addressWorkchain h
  simp only [addrData,addrValid,addressSpan,addressFlag,formExact,Address.output]
  congr 2
  have link : Address.valid k t h n r b → t = 1 → k ≥ 14 := by
    simp [Address.valid]
    grind
  grind

def address (k t h n r b g : Nat) (words : List Nat) :=
  let ok := addrOk k t h n r b
  let e := common_addressFault k (common_addressEntry k t b) ok
  let charges := (if b < 1024 then [18,18] else []) ++ [26,if e = 0 then 5 else 50]
  bill e (Page.charge g 0 charges) g (addrData k t h ok words)

theorem addressFull (k t h n r b g : Nat) (words : List Nat)
    (builder : b ≤ 1025) (load : k < 12 → b = 1025) :
    address k t h n r b g words = Address.run k t h n r b g words := by
  simp only [address,addrPayload]
  simp only [addrValid,addressEntry _ _ _ builder load,addressFault,bill,Address.run]
  grind

abbrev Tokens := List Nat
def tagged (key : Nat) (x : Receipt) : Tokens := key::x.1::x.2.1::x.2.2

def lengthFor : Nat → Nat
  | 2030 => 3
  | 2031 => 5
  | 2032 => 15
  | 2033 => 7
  | 2034 => 137
  | 2035 => 6
  | _ => 0

def route (raw : Bool) (key op : Nat) (args : Tokens) : Option Tokens :=
  match op,args with
  | 2030,[k,s,g] =>
    if k ≤ 288 ∧ s ≤ 8 ∧ (k < 273 → s ≤ 5) ∧ g ≤ 300 then
      some (tagged key (if raw then param k s g else ParamRead.run k s g))
    else none
  | 2031,[k,i,n,s,g] =>
    if k ≤ 3 ∧ i ≤ 254 ∧ n ≤ 255 ∧ s ≤ 6 ∧ g ≤ 1000 then
      some (tagged key (if raw then globals k i n s g else GlobalReg.run k i n s g))
    else none
  | 2032,k::t::h::n::r::b::g::ws =>
    if k ≤ 15 ∧ t ≤ 3 ∧ h ≤ 2047 ∧ n ≤ 1023 ∧ r ≤ 4 ∧ b ≤ 1025 ∧ g ≤ 200 ∧
       (k < 12 → b = 1025) ∧ ws.length = 8 ∧ ws.all (· < 2^32) then
      some (tagged key (if raw then address k t h n r b g ws else Address.run k t h n r b g ws))
    else none
  | 2033,[k,t,n,r,bit,b,g] =>
    if k ≤ 7 ∧ t ≤ 3 ∧ n ≤ 1023 ∧ r ≤ 4 ∧ bit ≤ 1 ∧ b ≤ 2 ∧ g ≤ 200 ∧ (k = 0 ∨ b = 0) then
      some (tagged key (if raw then dict k t n r bit b g else DictWire.run k t n r bit b g))
    else none
  | 2034,xs => ReplayDivision.command (if raw then ReplayDivision.driver else Division.run) (key::2034::xs)
  | 2035,[k,p,a,x,mc,g] =>
    if k ≤ 12 ∧ p ≤ 4 ∧ a ≤ 5 ∧ x ≤ 65533 ∧ mc ≤ 1 ∧ g ≤ 250 ∧
      (k ≤ 1 ∨ 5 < k ∨ a = 0) then
      some (tagged key (if raw then query k p a x (mc == 1) g else ConfigQuery.run k p a x (mc == 1) g))
    else none
  | _,_ => none

theorem routeExact : route true = route false := by
  funext key op args
  unfold route
  split
  · split
    · rename_i h
      simp [paramFull _ _ _ h.2.2.1]
    · rfl
  · simp only [globalFull,ite_self]
  · split
    · rename_i h
      simp [addressFull _ _ _ _ _ _ _ _ h.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1]
    · rfl
  · split
    · rename_i h
      simp [dictFull _ _ _ _ _ _ _ (Nat.lt_succ_of_le h.1) h.2.1]
    · rfl
  · exact congrFun ReplayDivision.commandExact _
  · split
    · rename_i h
      simp [queryFull _ _ _ _ _ _ h.2.1]
    · rfl
  · rfl
end ReplayState
#print axioms ReplayState.paramFull
#print axioms ReplayState.globalFull
#print axioms ReplayState.dictFull
#print axioms ReplayState.gid
#print axioms ReplayState.queryValues
#print axioms ReplayState.queryCharge
#print axioms ReplayState.queryFull
#print axioms ReplayState.addrValid
#print axioms ReplayState.formExact
#print axioms ReplayState.addrPayload
#print axioms ReplayState.addressFull
#print axioms ReplayState.routeExact
