import QueueAcceptance

namespace BurnFlow.Flow.Blackhole.LaneQueue.Bridge
structure Reply where
  incoming : Msg
  outgoing : Msg
  fee : Nat
  post : Nat

def pair (r : Reply) : List Entry :=
  [⟨r.incoming.lane,.receive r.incoming r.fee
    (r.post + (0 + r.outgoing.value + r.outgoing.route))⟩,
   ⟨r.incoming.lane,.send r.outgoing 0 0 r.post⟩]

def respond (s : State) (r : Reply) : Option State := do
  guard (r.outgoing.value = r.incoming.value / 2)
  execute s (pair r)

theorem response {s t : State} {r : Reply}
    (a : respond s r = some t) :
    r.outgoing.value = r.incoming.value / 2 ∧ execute s (pair r) = some t := by
  by_cases h : r.outgoing.value = r.incoming.value / 2
  · exact ⟨h,by simpa [respond,guard,h] using a⟩
  · simp [respond,guard,h,failure] at a

theorem exactFlow {s t : State} {r : Reply} (a : respond s r = some t) :
    total t = total s ∧ s.queue ++ [r.outgoing] = r.incoming :: t.queue ∧
    t.fees = s.fees + (r.fee + r.incoming.route) := by
  have h := trace (response a).2
  simpa [pair,funding,emitted,consumed,collected] using h


structure Quote where
  code : Nat
  afterGas : Nat
  post : Nat
  fee : Nat
  forward : Nat
  output : Option Nat
  deriving DecidableEq

def quote (b v gas localFee route : Nat) : Option Quote :=
  if b + v < gas then none else
  let a := b + v - gas
  let cost := v / 2 + localFee + route
  if cost ≤ a then some ⟨0,a,a-cost,gas+localFee,route,some (v/2)⟩
  else some ⟨37,a,a,gas,0,none⟩

theorem accepts {b v g l r : Nat} :
    (∃ q, quote b v g l r = some q ∧ q.code = 0) ↔
      g + v / 2 + l + r ≤ b + v := by
  unfold quote
  split <;> simp
  · omega
  · split <;> simp <;> omega

theorem accounting {b v g l r : Nat} {q : Quote} (h : quote b v g l r = some q) :
    q.post + q.fee + q.forward + q.output.getD 0 = b + v := by
  unfold quote at h
  split at h
  · contradiction
  · dsimp at h
    split at h <;> simp only [Option.some.injEq] at h <;> subst q <;> simp <;> omega

theorem failed {b v g l r : Nat} (hg : g ≤ b + v)
    (lo : b + v < g + v / 2 + l + r) :
    quote b v g l r = some ⟨37,b+v-g,b+v-g,g,0,none⟩ := by
  simp [quote, show ¬ b + v < g by omega, show ¬ v / 2 + l + r ≤ b + v - g by omega]

theorem exactOrMore {b v g l r d : Nat}
    (h : b + v = g + v / 2 + l + r + d) :
    quote b v g l r = some ⟨0,b+v-g,d,g+l,r,some (v/2)⟩ := by
  simp [quote, show ¬ b + v < g by omega, show v / 2 + l + r ≤ b + v - g by omega]
  omega

theorem oddValue (n : Nat) : (2*n+1)/2 = n := by omega

theorem shortOne {b v : Nat} (h : b + v + 1 = 745500 + v / 2 + 500000) :
    quote b v 745500 166664 333336 =
      some ⟨37,v/2+499999,v/2+499999,745500,0,none⟩ := by
  rw [failed (by omega) (by omega)]
  rw [show b + v - 745500 = v/2+499999 by omega]

def decline (s : State) (m : Msg) (g p : Nat) : Option State :=
  applyOne s ⟨m.lane,.receive m g p⟩

theorem noReply {s t : State} {m : Msg} {g p : Nat}
    (h : decline s m g p = some t) :
    s.queue = m :: t.queue ∧ total t = total s ∧ t.fees = s.fees + (g + m.route) := by
  obtain ⟨v,q,f⟩ := action (show applyOne s ⟨m.lane,.receive m g p⟩ = some t from h)
  simp [funding] at v
  simp [emitted,consumed] at q
  exact ⟨q,v,f⟩


theorem retryThreshold {b v g l r : Nat}
    (h : b + v + 1 = g + v / 2 + l + r) (hg : g ≤ b + v) :
    (∃ q, quote (b+v-g) v g l r = some q ∧ q.code = 0) ↔ g < v := by
  rw [accepts]
  omega

theorem retryPost {b v g l r : Nat}
    (h : b + v + 1 = g + v / 2 + l + r) (hg : g ≤ b + v) (enough : g < v) :
    quote (b+v-g) v g l r =
      some ⟨0,b+v-g+v-g,v-g-1,g+l,r,some (v/2)⟩ := by
  apply exactOrMore
  omega

theorem retryBoth {b v g l r : Nat}
    (h : b + v + 1 = g + v / 2 + l + r) (enough : g < v) :
    quote b v g l r = some ⟨37,b+v-g,b+v-g,g,0,none⟩ ∧
    quote (b+v-g) v g l r =
      some ⟨0,b+v-g+v-g,v-g-1,g+l,r,some (v/2)⟩ := by
  exact ⟨failed (by omega) (by omega),retryPost h (by omega) enough⟩


-- A bare decline only verifies a receipt. Check the actual lane balance,
-- the requested outcome and its charges before applying either operation.
def priced (s : State) (m : Msg) (g l r f p : Nat) (out : Option Msg) : Option State := do
  let b ← s.accounts[m.lane]?
  let q ← quote b m.value g l r
  guard (q.post = p ∧ q.fee = f)
  match out with
  | none =>
    guard (q.code = 37 ∧ q.output = none)
    decline s m f p
  | some n =>
    guard (q.code = 0 ∧ q.output = some n.value ∧ q.forward = n.route)
    respond s ⟨m,n,f,p⟩

theorem pricedDecline {s t : State} {m : Msg} {b g l r f p : Nat}
    (bal : s.accounts[m.lane]? = some b) :
    priced s m g l r f p none = some t ↔
      g ≤ b + m.value ∧ b + m.value < g + m.value / 2 + l + r ∧
      f = g ∧ p = b + m.value - g ∧ decline s m f p = some t := by
  by_cases hg : g ≤ b + m.value
  · by_cases lo : b + m.value < g + m.value / 2 + l + r
    · simp [priced,bal,failed hg lo,hg,lo,guard]
      split <;> simp [failure] <;> grind
    · have h := exactOrMore (b := b) (v := m.value) (g := g) (l := l) (r := r)
        (d := b+m.value-(g + m.value / 2 + l + r)) (by omega)
      simp [priced,bal,h,lo,guard]
      split <;> simp [failure]
  · simp [priced,bal,quote,show b + m.value < g by omega,hg]

theorem pricedReply {s t : State} {m n : Msg} {b g l r f p : Nat}
    (bal : s.accounts[m.lane]? = some b) :
    priced s m g l r f p (some n) = some t ↔
      b + m.value = g + m.value / 2 + l + r + p ∧ f = g + l ∧
      n.route = r ∧ n.value = m.value / 2 ∧ respond s ⟨m,n,f,p⟩ = some t := by
  by_cases hg : g ≤ b + m.value
  · by_cases lo : b + m.value < g + m.value / 2 + l + r
    · simp [priced,bal,failed hg lo,guard]
      split <;> simp [failure] <;> grind
    · have h := exactOrMore (b := b) (v := m.value) (g := g) (l := l) (r := r)
        (d := b+m.value-(g + m.value / 2 + l + r)) (by omega)
      have e : b + m.value = g + m.value / 2 + l + r + p ↔
          b+m.value-(g+m.value/2+l+r) = p := by omega
      simp [priced,bal,h,guard,e]
      split <;> simp [failure] <;> grind
  · simp [priced,bal,quote,show b + m.value < g by omega]
    grind

namespace HalfChecks
def inbound : Msg := ⟨1,[2],7,3⟩
def outbound : Msg := ⟨0,[3],3,4⟩
def start (b : Nat) : State := ⟨[20,b],[inbound],0⟩

-- Gas 5, local fee 2, remaining route 4 and output 3 require 14.
#guard Example.view (priced (start 7) inbound 5 2 4 7 0 (some outbound)) ==
  some ([20,0],[outbound],10)
#guard Example.view (priced (start 8) inbound 5 2 4 7 1 (some outbound)) ==
  some ([20,1],[outbound],10)
#guard Example.view (priced (start 6) inbound 5 2 4 5 8 none) == some ([20,8],[],8)
#guard (priced (start 6) inbound 5 2 4 7 0 (some outbound)).isNone
#guard (priced (start 7) inbound 5 2 4 5 9 none).isNone
#guard (decline (start 7) inbound 5 9).isSome
#guard (priced (start 0) inbound 8 2 4 8 0 none).isNone
#guard (priced (start 0) inbound 7 2 4 7 0 none).isSome
#guard (priced (start 6) inbound 5 2 4 6 7 none).isNone
#guard (priced (start 7) {inbound with wire := [1]} 5 2 4 7 0 (some outbound)).isNone
#guard (priced (start 7) inbound 5 2 4 7 0 (some {outbound with lane := 1})).isNone
#guard (priced (start 8) inbound 5 2 4 7 0 (some {outbound with value := 4})).isNone
#guard (priced (start 8) inbound 5 2 4 7 0 (some {outbound with route := 5})).isNone
#guard (priced (start 8) inbound 5 2 4 8 0 (some outbound)).isNone
#guard quote 6 7 5 2 4 == some ⟨37,8,8,5,0,none⟩
#guard quote 8 7 5 2 4 == some ⟨0,10,1,7,4,some 3⟩
-- With gas equal to the fresh value, the one-unit gap persists.
#guard quote 7 5 5 2 4 == some ⟨37,7,7,5,0,none⟩
#guard quote 0 0 0 0 0 == some ⟨0,0,0,0,0,some 0⟩
end HalfChecks

#print axioms response
#print axioms exactFlow
#print axioms accepts
#print axioms accounting
#print axioms failed
#print axioms exactOrMore
#print axioms oddValue
#print axioms shortOne
#print axioms noReply
#print axioms retryThreshold
#print axioms retryPost
#print axioms retryBoth
#print axioms pricedDecline
#print axioms pricedReply
end BurnFlow.Flow.Blackhole.LaneQueue.Bridge
