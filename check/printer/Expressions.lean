import Transfer.Printed
open Transfer.Printed

namespace Expressions

inductive Lang where | cpp | rust

def literal : Lang → Nat → String
  | .cpp, n => "u128{" ++ toString n ++ "}"
  | .rust, n => toString n

def choose : Lang → String → String → String → String
  | .cpp, c, a, b => "(" ++ c ++ " ? " ++ a ++ " : " ++ b ++ ")"
  | .rust, c, a, b => "(if " ++ c ++ " { " ++ a ++ " } else { " ++ b ++ " })"

-- A derivation in the target expression fragment. Parameter lookup is
-- by name. The two branches use separate rules so the untaken arm need
-- not be safe. This is a grammar of expressions, not a compiler model.
inductive Meaning (l : Lang) (env : String → Option Nat) : String → Nat → Prop
  | var {s n} : env s = some n → n < 2^128 → Meaning l env s n
  | lit {n} : n < 2^128 → Meaning l env (literal l n) n
  | add {a b x y} : Meaning l env a x → Meaning l env b y → x+y < 2^128 →
      Meaning l env ("(" ++ a ++ " + " ++ b ++ ")") (x+y)
  | sub {a b x y} : Meaning l env a x → Meaning l env b y → y ≤ x →
      Meaning l env ("(" ++ a ++ " - " ++ b ++ ")") (x-y)
  | mul {a b x y} : Meaning l env a x → Meaning l env b y → x*y < 2^128 →
      Meaning l env ("(" ++ a ++ " * " ++ b ++ ")") (x*y)
  | div {a b x y} : Meaning l env a x → Meaning l env b y → y ≠ 0 →
      Meaning l env ("(" ++ a ++ " / " ++ b ++ ")") (x/y)
  | lt {a b x y u v n} : Meaning l env a x → Meaning l env b y →
      Meaning l env (if x < y then u else v) n →
      Meaning l env (choose l (a ++ " < " ++ b) u v) n
  | eq {a b x y u v n} : Meaning l env a x → Meaning l env b y →
      Meaning l env (if x = y then u else v) n →
      Meaning l env (choose l (a ++ " == " ++ b) u v) n

def bounded (args : List Nat) : Term → Prop
  | .arg i => args.getD i 0 < 2^128
  | .lit n => n < 2^128
  | .add a b => bounded args a ∧ bounded args b ∧ a.eval args + b.eval args < 2^128
  | .sub a b => bounded args a ∧ bounded args b ∧ b.eval args ≤ a.eval args
  | .mul a b => bounded args a ∧ bounded args b ∧ a.eval args * b.eval args < 2^128
  | .div a b => bounded args a ∧ bounded args b ∧ b.eval args ≠ 0
  | .ifLt a b u v => bounded args a ∧ bounded args b ∧
      (if a.eval args < b.eval args then bounded args u else bounded args v)
  | .ifEq a b u v => bounded args a ∧ bounded args b ∧
      (if a.eval args = b.eval args then bounded args u else bounded args v)

def inScope (count : Nat) : Term → Bool
  | .arg i => i < count
  | .lit _ => true
  | .add a b | .sub a b | .mul a b | .div a b => inScope count a && inScope count b
  | .ifLt a b u v | .ifEq a b u v =>
      inScope count a && inScope count b && inScope count u && inScope count v

def target : Lang → Transfer.Printed.Syntax
  | .cpp => cpp
  | .rust => rust

theorem prints (l : Lang) (names : List String) (args : List Nat)
    (env : String → Option Nat)
    (binds : ∀ i, i < names.length → env (names.getD i "missing_parameter") = some (args.getD i 0))
    (t : Term) (scope : inScope names.length t) (ok : bounded args t) :
    Meaning l env (t.show (target l) names) (t.eval args) := by
  induction t <;> simp only [inScope, Bool.and_eq_true, decide_eq_true_eq] at scope <;>
    simp only [bounded] at ok <;> rw [Term.show, Term.eval]
  case arg i => exact .var (binds i scope) ok
  case lit n => cases l <;> exact .lit ok
  case add a b ha hb => exact .add (ha scope.1 ok.1) (hb scope.2 ok.2.1) ok.2.2
  case sub a b ha hb => exact .sub (ha scope.1 ok.1) (hb scope.2 ok.2.1) ok.2.2
  case mul a b ha hb => exact .mul (ha scope.1 ok.1) (hb scope.2 ok.2.1) ok.2.2
  case div a b ha hb => exact .div (ha scope.1 ok.1) (hb scope.2 ok.2.1) ok.2.2
  case ifLt a b u v ha hb hu hv =>
    have e : (target l).choose = choose l := by cases l <;> rfl
    rw [e]
    apply Meaning.lt (ha scope.1.1.1 ok.1) (hb scope.1.1.2 ok.2.1)
    split <;> simp_all
  case ifEq a b u v ha hb hu hv =>
    have e : (target l).choose = choose l := by cases l <;> rfl
    rw [e]
    apply Meaning.eq (ha scope.1.1.1 ok.1) (hb scope.1.1.2 ok.2.1)
    split <;> simp_all

def valid (r : Rule) : Bool :=
  decide r.params.Nodup && inScope r.params.length r.body

theorem inventory : rules.length = 10 ∧ rules.all valid = true := by decide

def bindings : List String → List Nat → String → Option Nat
  | s :: ss, n :: ns, key => if key = s then some n else bindings ss ns key
  | _, _, _ => none

theorem lookup (names : List String) (args : List Nat)
    (unique : names.Nodup) (arity : args.length = names.length)
    (i : Nat) (h : i < names.length) :
    bindings names args (names.getD i "missing_parameter") = some (args.getD i 0) := by
  induction names generalizing args i with
  | nil => simp at h
  | cons name names ih =>
    cases args with
    | nil => simp at arity
    | cons n ns =>
      simp only [List.nodup_cons] at unique
      simp only [List.length_cons, Nat.succ.injEq] at arity
      cases i with
      | zero => simp [bindings]
      | succ i =>
        have lt : i < names.length := Nat.lt_of_succ_lt_succ h
        have mem : names.getD i "missing_parameter" ∈ names := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some]
          exact List.getElem_mem lt
        have ne : names.getD i "missing_parameter" ≠ name := by
          intro e
          exact unique.1 (e ▸ mem)
        rw [List.getD_cons_succ, List.getD_cons_succ, bindings, ite_eq_right ne]
        exact ih ns unique.2 arity i lt

theorem rule (r : Rule) (member : r ∈ rules) (args : List Nat)
    (arity : args.length = r.params.length) (_inputs : ∀ n ∈ args, n < 2^128)
    (ok : bounded args r.body) (l : Lang) :
    Meaning l (bindings r.params args) (r.body.show (target l) r.params) (r.apply args) := by
  have v := List.all_eq_true.mp inventory.2 r member
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at v
  exact prints l _ _ _ (lookup _ _ v.1 arity) _ v.2 ok

theorem zeroDivisor (n : Nat) : ¬ bounded [n,0] share.body := by
  simp [bounded, share, Term.eval]

theorem noUnderflow (n m : Nat) (ok : bounded [n,m] left.body) : m ≤ n := by
  exact ok.2.2

theorem unused :
    bounded [0,2^128-1,1] debit.body := by
  simp [bounded, debit, Term.eval]

end Expressions
#print axioms Expressions.prints
#print axioms Expressions.inventory
#print axioms Expressions.lookup
#print axioms Expressions.rule
#print axioms Expressions.zeroDivisor
#print axioms Expressions.noUnderflow
#print axioms Expressions.unused

namespace Expressions

def line (l : Lang) (text : String) : String :=
  match l with
  | .cpp => "  return " ++ text ++ ";"
  | .rust => "    " ++ text

def file : Lang → List String
  | .cpp => cppFile
  | .rust => rustFile

theorem emitted (r : Rule) (member : r ∈ rules) (l : Lang) :
    line l (r.body.show (target l) r.params) ∈ file l := by
  cases l
  · unfold file cppFile
    apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨r, member, .tail _ (.tail _ (.tail _ (.head _)))⟩
  · unfold file rustFile
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨r, member, .tail _ (.tail _ (.tail _ (.head _)))⟩

theorem fileRule (r : Rule) (member : r ∈ rules) (args : List Nat)
    (arity : args.length = r.params.length) (inputs : ∀ n ∈ args, n < 2^128)
    (ok : bounded args r.body) (l : Lang) :
    ∃ text, line l text ∈ file l ∧
      Meaning l (bindings r.params args) text (r.apply args) :=
  ⟨_, emitted r member l, rule r member args arity inputs ok l⟩

end Expressions
#print axioms Expressions.emitted
#print axioms Expressions.fileRule
namespace Expressions

-- Per-invocation input contracts. In particular, a conditional can
-- receive a full-width share without ever multiplying by that share.
def Safe (r : Rule) (args : List Nat) : Prop :=
  args.length = r.params.length ∧ (∀ n ∈ args, n < 2^128) ∧ bounded args r.body

theorem safeLine (r : Rule) (member : r ∈ rules) (args : List Nat)
    (safe : Safe r args) (l : Lang) :
    ∃ text, line l text ∈ file l ∧
      Meaning l (bindings r.params args) text (r.apply args) :=
  fileRule r member args safe.1 safe.2.1 safe.2.2 l

theorem lookSafe (p : Nat) (hp : p < 2^48) : Safe look [p] := by
  simp [Safe, look, bounded, Term.eval]
  omega

theorem fundsSafe (p b v : Nat) (hp : p ≤ 1) (hb : b < 2^121) (hv : v < 2^120) :
    Safe funds [p,b,v] := by
  simp [Safe, funds, bounded, Term.eval]
  (repeat' split) <;> omega

theorem shareSafe (f e : Nat) (hf : f < 2^121) (he : e < 2^48) (pos : 0 < e) :
    Safe share [f,e] := by
  simp [Safe, share, bounded, Term.eval]
  omega

theorem allowedSafe (e l f s : Nat) (he : e < 2^48) (hl : l ≤ 2^13)
    (hf : f < 2^121) (hs : s < 2^128) : Safe allowed [e,l,f,s] := by
  have prod := Nat.mul_le_mul hl (Nat.le_of_lt he)
  simp [Safe, allowed, bounded, Term.eval]
  (repeat' split) <;> omega

theorem fineSafe (e a c : Nat) (he : e < 2^48) (ha : a < 2^64) (hc : c < 2^64) :
    Safe fine [e,a,c] := by
  have pa := Nat.mul_le_mul (Nat.le_of_lt he) (Nat.le_of_lt ha)
  have pc := Nat.mul_le_mul (Nat.le_of_lt he) (Nat.le_of_lt hc)
  simp [Safe, fine, bounded, Term.eval]
  (repeat' split) <;> omega

theorem forwardSafe (l b c n m : Nat) (hl : l < 2^62) (hb : b < 2^48) (hc : c < 2^48)
    (hn : n ≤ 2^13) (hm : m ≤ 2^21) : Safe forward [l,b,c,n,m] := by
  have pb := Nat.mul_le_mul (Nat.le_of_lt hb) hm
  have pc := Nat.mul_le_mul (Nat.le_of_lt hc) hn
  simp [Safe, forward, bounded, Term.eval]
  omega

theorem firstSafe (f p : Nat) (hf : f ≤ 2^16) (hp : p < 2^64) :
    Safe first [f,p] := by
  have prod := Nat.mul_le_mul (Nat.le_of_lt hp) hf
  simp [Safe, first, bounded, Term.eval]
  omega

theorem debitSafe (p v f : Nat) (hp : p ≤ 1) (hv : v < 2^120) (hf : f < 2^64) :
    Safe debit [p,v,f] := by
  simp [Safe, debit, bounded, Term.eval]
  (repeat' split) <;> omega

theorem verdictSafe (a c b d f : Nat) (ha : a < 2^64) (hc : c < 2^64)
    (hb : b < 2^121) (hd : d < 2^121) (hf : f < 2^64) :
    Safe verdict [a,c,b,d,f] := by
  simp [Safe, verdict, bounded, Term.eval]
  (repeat' split) <;> omega

theorem leftSafe (x y : Nat) (hx : x < 2^128) (le : y ≤ x) :
    Safe left [x,y] := by
  simp [Safe, left, bounded, Term.eval]
  omega
end Expressions
#print axioms Expressions.safeLine
#print axioms Expressions.lookSafe
#print axioms Expressions.fundsSafe
#print axioms Expressions.shareSafe
#print axioms Expressions.allowedSafe
#print axioms Expressions.fineSafe
#print axioms Expressions.forwardSafe
#print axioms Expressions.firstSafe
#print axioms Expressions.debitSafe
#print axioms Expressions.verdictSafe
#print axioms Expressions.leftSafe
