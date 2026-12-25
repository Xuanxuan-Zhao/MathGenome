import Mathlib.Data.List.Chain
import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-! # Gröbner-basis definitions for GEO-02, Chapter 2 -/

universe u v

set_option linter.checkUnivs false

namespace JointGeometry.Groebner

/-- A division state for a list of s ordered divisors. -/
structure DivisionState (P : Type u) (s : ℕ) where
  pending : P
  quotients : Fin s → P
  remainder : P

end JointGeometry.Groebner

namespace Specs.JointGeometry.Groebner

open MvPolynomial
open _root_.JointGeometry.Groebner (DivisionState)
open scoped BigOperators

variable {n : ℕ} {K : Type u} [Field K]

local notation "P" => MvPolynomial (Fin n) K

def leadingMonomialType :=
  ∀ {n : ℕ} {K : Type u} [Field K],
    MonomialOrder.{0, v} (Fin n) → MvPolynomial (Fin n) K → MvPolynomial (Fin n) K

/-- The monic leading monomial, used on nonzero polynomials. -/
noncomputable def leadingMonomialValue (m : MonomialOrder.{0, v} (Fin n)) (f : P) : P :=
  monomial (m.degree f) 1

def initialIdealType :=
  ∀ {n : ℕ} {K : Type u} [Field K],
    MonomialOrder.{0, v} (Fin n) → Ideal (MvPolynomial (Fin n) K) → Ideal (MvPolynomial (Fin n) K)

noncomputable def initialIdealValue (m : MonomialOrder.{0, v} (Fin n)) (I : Ideal P) : Ideal P :=
  Ideal.span {t | ∃ f ∈ I, f ≠ 0 ∧ t = leadingMonomialValue m f}

def leadingMonomialIdealType :=
  ∀ {n : ℕ} {K : Type u} [Field K],
    MonomialOrder.{0, v} (Fin n) → List (MvPolynomial (Fin n) K) → Ideal (MvPolynomial (Fin n) K)

/-- The leader ideal of a list of nonzero polynomials. -/
noncomputable def leadingMonomialIdealValue (m : MonomialOrder.{0, v} (Fin n)) (G : List P) :
    Ideal P :=
  Ideal.span (Set.range fun i : Fin G.length => leadingMonomialValue m (G.get i))

def hasStandardSupportType :=
  ∀ {n : ℕ} {K : Type u} [Field K],
    Ideal (MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K → Prop

/-- The support avoids the specified monomial ideal. -/
def hasStandardSupportValue (J : Ideal P) (f : P) : Prop :=
  ∀ a ∈ f.support, monomial a 1 ∉ J

def hasIndivisibleSupportType :=
  ∀ {n : ℕ} {K : Type u} [Field K],
    MonomialOrder.{0, v} (Fin n) → List (MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K → Prop

/-- The support contains no monomial divisible by a listed leader. -/
def hasIndivisibleSupportValue (m : MonomialOrder.{0, v} (Fin n)) (G : List P) (f : P) :
    Prop :=
  ∀ a ∈ f.support, ∀ i : Fin G.length, ¬ m.degree (G.get i) ≤ a

def isGroebnerBasisType :=
  ∀ {n : ℕ} {K : Type u} [Field K],
    MonomialOrder.{0, v} (Fin n) → Ideal (MvPolynomial (Fin n) K) → List (MvPolynomial (Fin n) K) → Prop

def isGroebnerBasisValue (m : MonomialOrder.{0, v} (Fin n)) (I : Ideal P) (G : List P) : Prop :=
  (∀ g ∈ G, g ≠ 0 ∧ g ∈ I) ∧ leadingMonomialIdealValue m G = initialIdealValue m I

def isReducedGroebnerBasisType :=
  ∀ {n : ℕ} {K : Type u} [Field K],
    MonomialOrder.{0, v} (Fin n) → Ideal (MvPolynomial (Fin n) K) → List (MvPolynomial (Fin n) K) → Prop

def isReducedGroebnerBasisValue (m : MonomialOrder.{0, v} (Fin n)) (I : Ideal P) (G : List P) :
    Prop :=
  isGroebnerBasisValue m I G ∧
    (∀ g ∈ G, m.leadingCoeff g = 1) ∧
    (∀ i j : Fin G.length, i ≠ j → ¬ m.degree (G.get j) ≤ m.degree (G.get i)) ∧
    ∀ g ∈ G, hasStandardSupportValue (initialIdealValue m I) (g - m.leadingTerm g)

def isStandardRepresentationType :=
  ∀ {n : ℕ} {K : Type u} [Field K],
    MonomialOrder.{0, v} (Fin n) →
      (G : List (MvPolynomial (Fin n) K)) → MvPolynomial (Fin n) K → (Fin G.length → MvPolynomial (Fin n) K) → Prop

def isStandardRepresentationValue (m : MonomialOrder.{0, v} (Fin n)) (G : List P) (f : P)
    (q : Fin G.length → P) : Prop :=
  f ≠ 0 ∧ f = ∑ i, q i * G.get i ∧
    ∀ i, q i * G.get i ≠ 0 → m.toSyn (m.degree (q i * G.get i)) ≤ m.toSyn (m.degree f)

def criticalPolynomialType :=
  ∀ {n : ℕ} {K : Type u} [Field K],
    MonomialOrder.{0, v} (Fin n) → MvPolynomial (Fin n) K → MvPolynomial (Fin n) K → MvPolynomial (Fin n) K

/-- Mathlib's S-polynomial with the orientation in GEO-02 for monic inputs. -/
noncomputable def criticalPolynomialValue (m : MonomialOrder.{0, v} (Fin n)) (g h : P) : P :=
  m.sPolynomial g h

def criticalPolynomialOfMonicType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n)) (g h : MvPolynomial (Fin n) K),
    m.leadingCoeff g = 1 → m.leadingCoeff h = 1 →
    criticalPolynomialValue m g h =
      monomial ((m.degree g ⊔ m.degree h) - m.degree g) (1 : K) * g -
      monomial ((m.degree g ⊔ m.degree h) - m.degree h) (1 : K) * h

def criticalPolynomialSupportType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n)) (g h : MvPolynomial (Fin n) K)
    (a : Fin n →₀ ℕ), a ∈ (criticalPolynomialValue m g h).support →
      m.toSyn a < m.toSyn (m.degree g ⊔ m.degree h)

def isBoundedPairRepresentationType :=
  ∀ {n : ℕ} {K : Type u} [Field K],
    MonomialOrder.{0, v} (Fin n) →
      (G : List (MvPolynomial (Fin n) K)) → MvPolynomial (Fin n) K → MvPolynomial (Fin n) K → (Fin G.length → MvPolynomial (Fin n) K) → Prop

/-- The identity and strict least-common-multiple bound for a monic pair. -/
def isBoundedPairRepresentationValue (m : MonomialOrder.{0, v} (Fin n)) (G : List P) (g h : P)
    (q : Fin G.length → P) : Prop :=
  criticalPolynomialValue m g h = ∑ i, q i * G.get i ∧
    ∀ i, q i * G.get i ≠ 0 →
      m.toSyn (m.degree (q i * G.get i)) < m.toSyn (m.degree g ⊔ m.degree h)

def divisionMultiplierType :=
  ∀ {n : ℕ} {K : Type u} [Field K],
    MonomialOrder.{0, v} (Fin n) → MvPolynomial (Fin n) K → MvPolynomial (Fin n) K → MvPolynomial (Fin n) K

/-- The leading-term quotient for a nonzero divisor whose leader divides that of the pending polynomial. -/
noncomputable def divisionMultiplierValue (m : MonomialOrder.{0, v} (Fin n)) (p g : P) : P :=
  monomial (m.degree p - m.degree g) (m.leadingCoeff p / m.leadingCoeff g)

def divisionStepType :=
  ∀ {n : ℕ} {K : Type u} [Field K],
    MonomialOrder.{0, v} (Fin n) →
      (G : List (MvPolynomial (Fin n) K)) → DivisionState (MvPolynomial (Fin n) K) G.length → DivisionState (MvPolynomial (Fin n) K) G.length → Prop

/-- A transition on a nonzero pending polynomial, for a list of nonzero divisors. -/
def divisionStepValue (m : MonomialOrder.{0, v} (Fin n)) (G : List P)
    (before after : DivisionState P G.length) : Prop :=
  before.pending ≠ 0 ∧
    ((∃ i : Fin G.length,
        m.degree (G.get i) ≤ m.degree before.pending ∧
        (∀ j : Fin G.length, j < i → ¬ m.degree (G.get j) ≤ m.degree before.pending) ∧
        let v := divisionMultiplierValue m before.pending (G.get i)
        after = ⟨before.pending - v * G.get i,
          Function.update before.quotients i (before.quotients i + v), before.remainder⟩) ∨
      ((∀ i : Fin G.length, ¬ m.degree (G.get i) ≤ m.degree before.pending) ∧
        after = ⟨before.pending - m.leadingTerm before.pending, before.quotients,
          before.remainder + m.leadingTerm before.pending⟩))

def isDivisionTraceType :=
  ∀ {n : ℕ} {K : Type u} [Field K],
    MonomialOrder.{0, v} (Fin n) →
      (G : List (MvPolynomial (Fin n) K)) → MvPolynomial (Fin n) K → List (DivisionState (MvPolynomial (Fin n) K) G.length) →
      (Fin G.length → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K → Prop

/-- A complete trace includes both endpoint states. A zero input has a singleton trace. -/
def isDivisionTraceValue (m : MonomialOrder.{0, v} (Fin n)) (G : List P) (f : P)
    (states : List (DivisionState P G.length)) (q : Fin G.length → P) (r : P) : Prop :=
  (∀ g ∈ G, g ≠ 0) ∧
    states.head? = some ⟨f, fun _ => 0, 0⟩ ∧
    states.IsChain (divisionStepValue m G) ∧
    states.getLast? = some ⟨0, q, r⟩

end Specs.JointGeometry.Groebner
