import ShuffleBits

namespace Machine.ShuffleStream
open ShuffleBits ShuffleProgram

theorem shorter {bs rest : List Bool} {e : Event} (nz : bs ≠ [])
    (ok : fetch bs = some (e,rest)) : rest.length < bs.length := by
  have h : 0 < bs.length := by cases bs <;> simp_all
  unfold fetch at ok
  dsimp only at ok
  split at ok
  · contradiction
  · split at ok <;> split at ok <;> cases ok <;> simp <;> omega

-- Fetch only when the previous instruction completed. An unsupported
-- instruction yields no result only when reached.
def live (g : Nat) (bs : List Bool) (n : Nat) (get : Nat → Nat) (c k : Nat) :
    Option (Report Nat) :=
  if _nz : bs = [] then some (run g [] n get c k)
  else match _h : fetch bs with
    | none => none
    | some (e,rest) =>
      if g < c+e.fee then some ⟨14,c+e.fee,k+2,[]⟩
      else match e.action with
        | none => some (fault g 6 (c+e.fee) k)
        | some s =>
          if n < need s then some (fault g 2 (c+e.fee) k)
          else live g rest (width s n) (fun i => get (slot s i)) (c+e.fee) (k+1)
termination_by bs.length
decreasing_by exact shorter _nz _h

theorem fetched (g : Nat) (bs : List Bool) (n : Nat) (get : Nat → Nat) (c k : Nat)
    (e : Event) (rest : List Bool) (nz : bs ≠ []) (ok : fetch bs = some (e,rest)) :
    live g bs n get c k =
      if g < c+e.fee then some ⟨14,c+e.fee,k+2,[]⟩
      else match e.action with
        | none => some (fault g 6 (c+e.fee) k)
        | some s =>
          if n < need s then some (fault g 2 (c+e.fee) k)
          else live g rest (width s n) (fun i => get (slot s i)) (c+e.fee) (k+1) := by
  rw [live]
  rw [dite_eq_right nz]
  split <;> simp_all

theorem agreement (fuel g n c k : Nat) (get : Nat → Nat) (bs : List Bool) (es : List Event)
    (ok : scan fuel bs = some es) :
    live g bs n get c k = some (execute g es n get c k) := by
  induction fuel generalizing n c k get bs es with
  | zero => simp [scan] at ok
  | succ fuel ih =>
    cases bs with
    | nil => simp [scan] at ok;subst es;rw [live];rfl
    | cons b bs =>
      cases h : fetch (b::bs) with
      | none => simp [scan,h] at ok
      | some p =>
        obtain ⟨e,rest⟩ := p
        cases a : scan fuel rest with
        | none => simp [scan,h,a] at ok
        | some tail =>
          simp [scan,h,a] at ok
          subst es
          rw [fetched _ _ _ _ _ _ _ _ (by simp) h,execute]
          split
          · rfl
          · cases e.action with
            | none => rfl
            | some s =>
              simp only
              split
              · rfl
              · exact ih _ _ _ _ _ _ a

theorem reaches (ws : List Word) (tail : List Bool) (ss : List Shuffle)
    (g n c k : Nat) (get : Nat → Nat)
    (valid : (ws.map event).mapM Event.action = some ss)
    (deep : required ss ≤ n) (funds : c + charge (ws.map event) ≤ g) :
    live g (pack ws ++ tail) n get c k =
      live g tail (depth ss n) (fun i => get (origin ss i)) (c+charge (ws.map event)) (k+ws.length) := by
  induction ws generalizing ss n c k get with
  | nil => simp at valid;subst ss;rfl
  | cons w ws ih =>
    cases a : (event w).action with
    | none => simp [List.mapM_cons,a] at valid
    | some s =>
      cases b : (ws.map event).mapM Event.action with
      | none => simp [List.mapM_cons,a,b] at valid
      | some rest =>
        simp [List.mapM_cons,a,b] at valid
        subst ss
        obtain ⟨x,y⟩ := (more s rest n).mp deep
        have eq : charge ((w::ws).map event) = (event w).fee + charge (ws.map event) := by simp [charge]
        rw [eq] at funds
        rw [show pack (w::ws) ++ tail = wire w ++ (pack ws ++ tail) by simp [pack],
          fetched _ _ _ _ _ _ _ _ (by cases w <;> simp [wire,octet]) (pull w _),
          ite_eq_right (by omega),a]
        simp only [ite_eq_right (show ¬ n < need s by omega),List.length_cons,eq]
        rw [ih _ _ _ _ _ b y (by omega),Nat.add_assoc c,show k+1+ws.length = k+(ws.length+1) by omega]
        rfl

-- An admissible code prefix may precede any bit suffix. Only the earliest
-- unaffordable, invalid or underflowing event contributes a fault.
def passed (g : Nat) : List Word → Nat → Nat → Nat → Nat → Prop
  | [], n, c, m, p => m = n ∧ p = c
  | w::ws, n, c, m, p => ∃ s, (event w).action = some s ∧
      c + (event w).fee ≤ g ∧ need s ≤ n ∧ passed g ws (width s n) (c+(event w).fee) m p

def blocked (g n c : Nat) (e : Event) : Prop :=
  g < c+e.fee ∨ ∀ s, e.action = some s → n < need s

def stop (g c k : Nat) (e : Event) : Report Nat :=
  if g < c+e.fee then ⟨14,c+e.fee,k+2,[]⟩
  else fault g (if e.action.isSome then 2 else 6) (c+e.fee) k

theorem terminal (bs : List Bool) (g n c k : Nat) (get : Nat → Nat) (e : Event)
    (rest : List Bool) (nz : bs ≠ []) (ok : fetch bs = some (e,rest))
    (bad : blocked g n c e) :
    live g bs n get c k = some (stop g c k e) := by
  rw [fetched _ _ _ _ _ _ _ _ nz ok,stop]
  split
  · rfl
  · rename_i h
    cases a : e.action with
    | none => rfl
    | some s => simp [(bad.resolve_left h) s a]

theorem passedCost (ws : List Word) (g n c m p : Nat) (h : passed g ws n c m p) :
    p = c + (10*ws.length + (pack ws).length) := by
  rw [← fees]
  induction ws generalizing n c with
  | nil => exact h.2
  | cons w ws ih =>
    obtain ⟨s,_,_,_,ok⟩ := h
    rw [ih _ _ ok]
    simp [charge,Nat.add_assoc]

theorem stopped (ws : List Word) (bs : List Bool) (g n c k m p : Nat) (get : Nat → Nat)
    (e : Event) (rest : List Bool) (nz : bs ≠ []) (ok : fetch bs = some (e,rest))
    (pre : passed g ws n c m p) (bad : blocked g m p e) :
    live g (pack ws ++ bs) n get c k = some (stop g p (k+ws.length) e) := by
  induction ws generalizing n c k get with
  | nil =>
    obtain ⟨rfl,rfl⟩ := pre
    exact terminal _ _ _ _ _ _ _ _ nz ok bad
  | cons w ws ih =>
    obtain ⟨s,a,b,d,t⟩ := pre
    rw [show pack (w::ws) ++ bs = wire w ++ (pack ws ++ bs) by simp [pack],
      fetched _ _ _ _ _ _ _ _ (by cases w <;> simp [wire,octet]) (pull w _),
      ite_eq_right (by omega),a]
    simp only [ite_eq_right (show ¬ n < need s by omega),List.length_cons]
    rw [ih _ _ _ _ t,show k+1+ws.length = k+(ws.length+1) by omega]

-- The last event has no action. Earlier full words may also fail.
theorem first (ws : List Word) (bs : List Bool) (g n c f : Nat)
    (bad : fetch bs = some (⟨f,none⟩,[])) :
    ∃ xs ys e rest m p, ws = xs ++ ys ∧ passed g xs n c m p ∧
      fetch (pack ys ++ bs) = some (e,rest) ∧ blocked g m p e := by
  induction ws generalizing n c with
  | nil => exact ⟨[],[],⟨f,none⟩,[],n,c,rfl,⟨rfl,rfl⟩,bad,Or.inr (by simp)⟩
  | cons w ws ih =>
    by_cases h : blocked g n c (event w)
    · refine ⟨[],w::ws,event w,pack ws ++ bs,n,c,rfl,⟨rfl,rfl⟩,?_,h⟩
      simpa [pack] using pull w (pack ws ++ bs)
    · unfold blocked at h
      simp only [not_or,Nat.not_lt,Classical.not_forall] at h
      obtain ⟨paid,s,a,d⟩ := h
      obtain ⟨xs,ys,e,rest,m,p,eq,pre,ok,b⟩ := ih (width s n) (c+(event w).fee)
      exact ⟨w::xs,ys,e,rest,m,p,by rw [eq];rfl,⟨s,a,paid,d,pre⟩,ok,b⟩

theorem priority (ws : List Word) (bs : List Bool) (g n f : Nat)
    (nz : bs ≠ []) (bad : fetch bs = some (⟨f,none⟩,[])) :
    ∃ xs ys e rest m, let c := 10*xs.length + (pack xs).length
      ws = xs ++ ys ∧ passed g xs n 0 m c ∧ fetch (pack ys ++ bs) = some (e,rest) ∧
      blocked g m c e ∧ live g (pack ws ++ bs) n id 0 0 = some (stop g c xs.length e) := by
  obtain ⟨xs,ys,e,rest,m,p,eq,pre,ok,b⟩ := first ws bs g n 0 f bad
  have h := stopped xs (pack ys ++ bs) g n 0 0 m p id e rest (by simp [nz]) ok pre b
  have cost := passedCost _ _ _ _ _ _ pre
  rw [Nat.zero_add] at cost h
  subst p
  refine ⟨xs,ys,e,rest,m,eq,pre,ok,b,?_⟩
  simpa [eq,pack] using h

theorem status (g c k : Nat) (e : Event) :
    let r := stop g c k e
    r.stack = [] ∧
      (r.code = 14 ↔ g < c+e.fee+50) ∧
      (r.code = 6 ↔ c+e.fee+50 ≤ g ∧ e.action = none) ∧
      (r.code = 2 ↔ c+e.fee+50 ≤ g ∧ e.action.isSome) ∧
      r.gas = c+e.fee+(if g < c+e.fee then 0 else 50) ∧
      r.steps = k+2+(if c+e.fee ≤ g ∧ g < c+e.fee+50 then 1 else 0) := by
  cases e with
  | mk f a =>
    cases a <;> simp [stop,fault] <;> (repeat' first | omega | split | simp_all)

theorem unchanged (ws : List Word) (w : Word) (a b : List Bool) (g n m c : Nat)
    (pre : passed g ws n 0 m c) (bad : blocked g m c (event w)) :
    live g (pack ws ++ (wire w ++ a)) n id 0 0 =
      live g (pack ws ++ (wire w ++ b)) n id 0 0 := by
  rw [stopped _ _ _ _ _ _ _ _ _ _ _ (by cases w <;> simp [wire,octet]) (pull w a) pre bad,
    stopped _ _ _ _ _ _ _ _ _ _ _ (by cases w <;> simp [wire,octet]) (pull w b) pre bad]

theorem broken (ws : List Word) (b g n : Nat) (xs : List Bool) (hb : wide b) (h : xs.length < 8) :
    ∃ r, live g (pack ws ++ (octet b ++ xs)) n id 0 0 = some r ∧
      r.stack = [] ∧ (r.code = 2 ∨ r.code = 6 ∨ r.code = 14) ∧
      r.gas ≤ 10*ws.length + (pack ws).length + 76 ∧ r.steps ≤ ws.length+3 := by
  obtain ⟨us,vs,e,rest,m,eq,_,ok,_,result⟩ :=
    priority ws (octet b ++ xs) g n 26 (by simp [octet]) (missing b hb xs h)
  have cost : e.fee ≤ 26 := by
    unfold fetch at ok
    dsimp only at ok
    split at ok
    · contradiction
    · split at ok <;> split at ok <;> cases ok <;> simp [extended,narrow]
  refine ⟨_,result,?_⟩
  have le : us.length ≤ ws.length := by simp [eq]
  have len : (pack us).length ≤ (pack ws).length := by simp [eq,pack]
  simp only [stop,fault]
  split <;> (repeat' first | omega | split | simp_all)

private def sample (bytes : List Nat) (bits n g : Nat) :=
  (live g ((bytes.flatMap octet).take bits) n id 0 0).map (fun r => (r.code,r.gas,r.steps,r.stack))

#guard sample [0x11] 8 0 76 = some (6,76,2,[])
#guard sample [1,0x11] 8 0 68 = some (2,68,2,[])
#guard sample [1,0x11] 16 0 68 = some (2,68,2,[])
#guard sample [1,0x11] 16 0 67 = some (14,68,3,[])
#guard sample [1,0x11] 16 2 43 = some (14,44,3,[])
#guard sample [1,0x11] 16 2 93 = some (14,94,4,[])
#guard sample [1,0x11] 16 2 94 = some (6,94,3,[])
#guard sample [0x10,0x21,0x11] 24 0 76 = some (6,76,2,[])
#guard sample [0x11,0x21,0x11] 24 0 76 = some (2,76,2,[])
#guard sample [1,0x40] 16 0 68 = some (2,68,2,[])
#guard sample [1,0x40] 16 2 68 = none
#guard sample [1,0x40] 16 2 17 = some (14,18,2,[])

end Machine.ShuffleStream
#print axioms Machine.ShuffleStream.shorter
#print axioms Machine.ShuffleStream.fetched
#print axioms Machine.ShuffleStream.agreement
#print axioms Machine.ShuffleStream.reaches
#print axioms Machine.ShuffleStream.terminal
#print axioms Machine.ShuffleStream.passedCost
#print axioms Machine.ShuffleStream.stopped
#print axioms Machine.ShuffleStream.first
#print axioms Machine.ShuffleStream.priority
#print axioms Machine.ShuffleStream.status
#print axioms Machine.ShuffleStream.unchanged
#print axioms Machine.ShuffleStream.broken
