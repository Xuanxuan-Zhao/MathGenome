import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ArithCodes
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.EnumPrograms

namespace PC2D1.FND04.ProofCheck
open Arithmetic SyntaxCodes HilbertSyntax Pack

structure Flags where
  base : Bool
  induction : Option InductionScope

structure Presentation extends Flags where
  E : PRScheme 2

def pairArgs (a e : ℕ) : Fin 2 → ℕ := ![a,e]
def tester (E : PRScheme 2) (a e : ℕ) := E.eval (pairArgs a e)
def allowed (f : Flags) {P} (a : Fm P) :=
  f.induction = some .expanded ∨ (f.induction = some .arithmetic ∧ IsArithmetic a)

def theory (P : List ℕ) (f : Flags) (R : ℕ → Prop) : Theory (lang P) :=
  {s | (f.base = true ∧ s ∈ Q P) ∨
    (∃ x a, allowed f a ∧ s = inductionAxiom x a) ∨ R (form s.val)}

def certified (P : List ℕ) (f : Flags) (E : ℕ → ℕ → ℕ) :=
  theory P f (fun a => ∃ e, E a e = 1)

def emitted (M : Machine.Program) (a e : ℕ) :=
  Machine.event M (n := 0) (fun _ => 0) e = some (false,a)

variable {P : List ℕ}
def pat {n} : Pattern n → ℕ
  | .letter i => pack 0 i.val
  | .neg a => pack 1 (pat a)
  | .imp a b => pack 2 (pack (pat a) (pat b))

def dataCode (t : ℕ) (l : List ℕ) := pack t (payload l)
def node (a t : ℕ) (l : List ℕ) := pack a (dataCode t l)

inductive Logical (P : List ℕ) : ℕ → Fm P → Prop where
  | taut {n} (p : Pattern n) (s : Fin n → Fm P) (h : ∀ v, p.eval v = true) :
      Logical P (dataCode 0 [n, pat p, payload (List.ofFn fun i => form (s i))]) (p.fill s)
  | inst (x) (a : Fm P) (t : Tm P) (b : Fm P) (h : (a.inst x t).Alpha b) :
      Logical P (dataCode 1 [x,form a,term t,form b]) ((a.all x).imp b)
  | dist (x) (a b : Fm P) (h : x ∉ a.fv) :
      Logical P (dataCode 2 [x,form a,form b]) (((a.imp b).all x).imp (a.imp (b.all x)))
  | refl (t : Tm P) : Logical P (dataCode 3 [term t]) (.equal t t)
  | replace (x) (a : Fm P) (s t : Tm P) (b c : Fm P)
      (hs : (a.inst x s).Alpha b) (ht : (a.inst x t).Alpha c) :
      Logical P (dataCode 4 [x,form a,term s,term t,form b,form c]) (.imp (.equal s t) (.imp b c))

def parameters (x : ℕ) (a : Fm P) := (a.fv.erase x).sort (· ≤ ·)

inductive Leaf (P : List ℕ) (f : Flags) (z : ℕ) : ℕ → Fm P → Prop where
  | logic {d a} : Logical P d a → Leaf P f z d a
  | base (s : Sentence (lang P)) (h : f.base = true) (hq : s ∈ Q P) :
      Leaf P f z (dataCode 5 [form s.val]) s.val
  | ind (x) (a : Fm P) (h : allowed f a) :
      Leaf P f z (dataCode 6 [x,form a,payload (parameters x a)]) (inductionAxiom x a).val
  | extra (s : Sentence (lang P)) (e : ℕ) (h : z = 1) :
      Leaf P f z (dataCode 7 [e]) s.val

def cert (d : ℕ) := read (right d) 0
def mpCode (b p q : ℕ) := node b 8 [p,q]
def genCode (b x p : ℕ) := node b 9 [x,p]

inductive Tree (P : List ℕ) (f : Flags) (E : ℕ → ℕ → ℕ) : ℕ → Fm P → Prop where
  | leaf {d a} : Leaf P f (E (form a) (cert d)) d a → Tree P f E (pack (form a) d) a
  | mp {p q a b} : Tree P f E p (.imp a b) → Tree P f E q a → Tree P f E (mpCode (form b) p q) b
  | gen (x) {p a} : Tree P f E p a → Tree P f E (genCode (form (.all x a)) x p) (.all x a)

inductive Line (T : Theory (lang P)) (l : List (Fm P)) : Fm P → Prop where
  | premise (s : Sentence (lang P)) (h : s ∈ T) : Line T l s.val
  | logic {d a} : Logical P d a → Line T l a
  | mp {a b} : Formula.imp a b ∈ l → a ∈ l → Line T l b
  | gen (x) {a} : a ∈ l → Line T l (.all x a)

inductive Lines (T : Theory (lang P)) : List (Fm P) → Prop where
  | nil : Lines T []
  | append {l a} : Lines T l → Line T l a → Lines T (l ++ [a])

def impCode (a b : ℕ) := pack 7 (payload [a,b])
def allCode (x a : ℕ) := pack 8 (payload [x,a])
def earlier (k r p : ℕ) := p < k ∧ read r (k - (p+1)) = 1

def pass (P : List ℕ) (f : Flags) (k r z : ℕ) : Prop :=
  let b := left k
  let d := right k
  let p := cert d
  let q := read (right d) 1
  (pack b d = k ∧ validF P b ∧ Leaf P f z d (parse P b).2) ∨
  (mpCode b p q = k ∧ validF P b ∧ left p = impCode (left q) b ∧ earlier k r p ∧ earlier k r q) ∨
  (genCode b p q = k ∧ b = allCode p (left q) ∧ earlier k r q)

open Classical in
noncomputable def update (P : List ℕ) (f : Flags) (k r z : ℕ) :=
  pack (if pass P f k r z then 1 else 0) r

def output (p a r : ℕ) := if left p = a then left r else 0

/-- Fixed component schemes are independent of the choice of axiom tester. -/
structure Parts where
  root : PRScheme 1
  witness : PRScheme 1
  push : PRScheme 3
  finish : PRScheme 3

def Correct (P : List ℕ) (f : Flags) (c : Parts) : Prop :=
  (∀ x, c.root.eval x = left (x 0)) ∧
  (∀ x, c.witness.eval x = cert (right (x 0))) ∧
  (∀ x, c.push.eval x = update P f (x 0) (x 1) (x 2)) ∧
  (∀ x, c.finish.eval x = output (x 0) (x 1) (x 2))

def stepScheme (c : Parts) (E : PRScheme 2) : PRScheme 2 :=
  .comp c.push ![.proj 0, .proj 1, .comp E ![.comp c.root ![.proj 0], .comp c.witness ![.proj 0]]]

def V (c : Parts) (E : PRScheme 2) : PRScheme 2 :=
  .comp c.finish ![.proj 0, .proj 1, .comp (.prec (n := 0) .zero (stepScheme c E)) ![.comp .succ ![.proj 0]]]

namespace Spec
def components : Prop := ∀ P f, ∃ c, Correct P f c
def checking : Prop := ∀ P (T : Presentation) c, Correct P T.toFlags c →
  Primrec₂ (tester (V c T.E)) ∧ ∀ p b,
    tester (V c T.E) p b ≤ 1 ∧ (tester (V c T.E) p b = 1 ↔
      ∃ a, form a = b ∧ Tree P T.toFlags (tester T.E) p a)
def decoration : Prop := ∀ P f E (a : Fm P),
  (∃ p, Tree P f E p a) ↔ Derives (certified P f E) a
def linearization : Prop := ∀ P (T : Theory (lang P)) (a : Fm P),
  Derives T a ↔ ∃ l, Lines T (l ++ [a])
def realization : Prop := ∀ E : ℕ → ℕ → ℕ, Primrec₂ E → ∃ s, tester s = E
def enumeration : Prop := ∀ M, ∃ s, (∀ a e, tester s a e = 1 ↔ emitted M a e) ∧
  ∀ P f (a : Fm P), (∃ p, Tree P f (tester s) p a) ↔
    Derives (theory P f (fun b => ∃ e, emitted M b e)) a
end Spec
end PC2D1.FND04.ProofCheck
