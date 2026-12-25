import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A07_Cones
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Data.Finsupp.Order

namespace JointGeometry.GroebnerCones.Splitting

open MvPolynomial
universe u

abbrev Exponent (n : ℕ) := Fin n →₀ ℕ

/-- Exponent and free variables of a coefficient-one monomial cone. -/
structure Cell (n : ℕ) where
  base : Exponent n
  vars : Finset (Fin n)
  deriving DecidableEq

def Cell.Contains {n : ℕ} (c : Cell n) (a : Exponent n) : Prop :=
  ∃ b : Exponent n, b.support ⊆ c.vars ∧ a = c.base + b

def Free {n : ℕ} (F : List (Exponent n)) (U : Finset (Fin n)) : Prop :=
  ∀ g ∈ F, ¬ g.support ⊆ U

noncomputable def unit {n : ℕ} (x : Fin n) : Exponent n := Finsupp.single x 1

noncomputable def divide {n : ℕ} (F : List (Exponent n)) (x : Fin n) : List (Exponent n) :=
  F.map (fun g => g - unit x)

/-- The two finite sets record the normal and ideal leaves, respectively. -/
inductive Splits {n : ℕ} : List (Exponent n) → Cell n → Finset (Cell n) →
    Finset (Cell n) → Prop
  | ideal {F c} (h : 0 ∈ F) : Splits F c ∅ {c}
  | normal {F c} (h : Free F c.vars) : Splits F c {c} ∅
  | branch {F w U Z x Q₀ P₀ Q₁ P₁}
      (nonunit : 0 ∉ F) (mixed : ¬ Free F U)
      (subset : Z ⊆ U) (free : Free F Z)
      (largest : ∀ V ⊆ U, Free F V → V.card ≤ Z.card)
      (inside : x ∈ U) (outside : x ∉ Z)
      (left : Splits F ⟨w, U.erase x⟩ Q₀ P₀)
      (right : Splits (divide F x) ⟨w + unit x, U⟩ Q₁ P₁) :
        Splits F ⟨w, U⟩ (Q₀ ∪ Q₁) (P₀ ∪ P₁)

noncomputable def Cell.toCone {n : ℕ} (c : Cell n) (K : Type u) [Field K] : Cone K n where
  base := monomial c.base 1
  freeVars := c.vars
  base_ne_zero := fun h => one_ne_zero (monomial_eq_zero.mp h)
  base_homogeneous := isHomogeneous_monomial 1 (totalDegree_monomial _ one_ne_zero).symm

def InIdeal {n : ℕ} {K : Type u} [Field K] (J : Ideal (MvPolynomial (Fin n) K))
    (a : Exponent n) : Prop := monomial a 1 ∈ J

def GeneratesColon {n : ℕ} {K : Type u} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) (w : Exponent n) (F : List (Exponent n)) : Prop :=
  ∀ a, InIdeal J (w + a) ↔ ∃ g ∈ F, g ≤ a

/-- The subsets of the exponent cone occurring on the two sides of the partition. -/
def NormalPart {n : ℕ} {K : Type u} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) (c : Cell n) : Set (Exponent n) :=
  {a | c.Contains a ∧ ¬ InIdeal J a}

def IdealPart {n : ℕ} {K : Type u} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) (c : Cell n) : Set (Exponent n) :=
  {a | c.Contains a ∧ InIdeal J a}

noncomputable def monomialSpan {n : ℕ} (K : Type u) [Field K] (A : Set (Exponent n)) :
    Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K ((fun a => monomial a (1 : K)) '' A)

namespace Spec

def existsSplit : Prop := ∀ {n : ℕ} (F : List (Exponent n)) (c : Cell n),
  ∃ Q P, Splits F c Q P

def partition : Prop := ∀ {n : ℕ} {K : Type u} [Field K]
  {J : Ideal (MvPolynomial (Fin n) K)} {F c Q P},
  GeneratesColon J c.base F → Splits F c Q P →
    (∀ a, (∃ q : Q, q.val.Contains a) ↔ a ∈ NormalPart J c) ∧
    (∀ a, (∃ p : P, p.val.Contains a) ↔ a ∈ IdealPart J c) ∧
    IsConeDecomposition (fun q : Q => q.val.toCone K) (monomialSpan K (NormalPart J c)) ∧
    IsConeDecomposition (fun p : P => p.val.toCone K) (monomialSpan K (IdealPart J c)) ∧
    IsStandard c.base.degree (fun q : Q => q.val.toCone K)

def splitMonomialIdeal : Prop := ∀ {n : ℕ} {K : Type u} [Field K]
  (J : Ideal (MvPolynomial (Fin n) K)),
  (∃ S : Set (Exponent n), J = Ideal.span ((fun a => monomial a (1 : K)) '' S)) →
  ∀ c : Cell n, ∃ F Q P, GeneratesColon J c.base F ∧ Splits F c Q P

def minimalGeneratorBound : Prop := ∀ {n : ℕ} {K : Type u} [Field K]
  {J : Ideal (MvPolynomial (Fin n) K)} {F Q P},
  J ≠ ⊤ → GeneratesColon J (0 : Exponent n) F →
  Splits F ⟨0, Finset.univ⟩ Q P →
    Q.Nonempty ∧ ∀ m, Minimal (InIdeal J) m →
      (∃ q ∈ Q, ∃ x : Fin n, m = q.base + unit x) ∧
      m.degree ≤ 1 + Q.sup (fun q => q.base.degree)

end Spec
end JointGeometry.GroebnerCones.Splitting
