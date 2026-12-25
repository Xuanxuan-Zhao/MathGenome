import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_GroebnerDefs

/-! # Progress, descent, and correctness of ordered division traces -/

universe u v

namespace Specs.JointGeometry.Groebner

open _root_.JointGeometry.Groebner (DivisionState)
open scoped BigOperators

variable {n : ℕ} {K : Type u} [Field K]

/-- The polynomial identity and support and degree bounds at each division state.
The degree of the zero polynomial is bottom in these bounds. -/
def divisionInvariant (m : MonomialOrder.{0, v} (Fin n)) (G : List (MvPolynomial (Fin n) K))
    (f : (MvPolynomial (Fin n) K)) (s : DivisionState (MvPolynomial (Fin n) K) G.length) : Prop :=
  f = s.pending + (∑ i, s.quotients i * G.get i) + s.remainder ∧
  hasIndivisibleSupportValue m G s.remainder ∧
  m.toWithBotSyn (m.withBotDegree s.pending) ≤ m.toWithBotSyn (m.withBotDegree f) ∧
  (∀ i, m.toWithBotSyn (m.withBotDegree (s.quotients i * G.get i)) ≤
    m.toWithBotSyn (m.withBotDegree f)) ∧
  m.toWithBotSyn (m.withBotDegree s.remainder) ≤ m.toWithBotSyn (m.withBotDegree f)

def divisionStepExistsType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n)) (G : List (MvPolynomial (Fin n) K))
    (s : DivisionState (MvPolynomial (Fin n) K) G.length), s.pending ≠ 0 → ∃ t, divisionStepValue m G s t

def divisionStepDescendsType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n)) (G : List (MvPolynomial (Fin n) K)),
    (∀ g ∈ G, g ≠ 0) → ∀ {s t : DivisionState (MvPolynomial (Fin n) K) G.length},
    divisionStepValue m G s t →
    m.toWithBotSyn (m.withBotDegree t.pending) < m.toWithBotSyn (m.withBotDegree s.pending)

def divisionStepPreservesType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n)) (G : List (MvPolynomial (Fin n) K)),
    (∀ g ∈ G, g ≠ 0) → ∀ {f : (MvPolynomial (Fin n) K)} {s t : DivisionState (MvPolynomial (Fin n) K) G.length},
    divisionStepValue m G s t → divisionInvariant m G f s → divisionInvariant m G f t

def divisionTraceExistsType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n)) (G : List (MvPolynomial (Fin n) K)),
    (∀ g ∈ G, g ≠ 0) → ∀ f : (MvPolynomial (Fin n) K), ∃ states q r, isDivisionTraceValue m G f states q r

def divisionTraceInvariantType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n)) (G : List (MvPolynomial (Fin n) K))
    {f : (MvPolynomial (Fin n) K)} {states : List (DivisionState (MvPolynomial (Fin n) K) G.length)} {q : Fin G.length → (MvPolynomial (Fin n) K)} {r : (MvPolynomial (Fin n) K)},
    isDivisionTraceValue m G f states q r → ∀ s ∈ states, divisionInvariant m G f s

def divisionTraceCorrectType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n)) (G : List (MvPolynomial (Fin n) K))
    {f : (MvPolynomial (Fin n) K)} {states : List (DivisionState (MvPolynomial (Fin n) K) G.length)} {q : Fin G.length → (MvPolynomial (Fin n) K)} {r : (MvPolynomial (Fin n) K)},
    isDivisionTraceValue m G f states q r →
    f = (∑ i, q i * G.get i) + r ∧ hasIndivisibleSupportValue m G r ∧
    (f ≠ 0 → (∀ i, q i * G.get i ≠ 0 →
      m.toSyn (m.degree (q i * G.get i)) ≤ m.toSyn (m.degree f)) ∧
      (r ≠ 0 → m.toSyn (m.degree r) ≤ m.toSyn (m.degree f)))

end Specs.JointGeometry.Groebner
