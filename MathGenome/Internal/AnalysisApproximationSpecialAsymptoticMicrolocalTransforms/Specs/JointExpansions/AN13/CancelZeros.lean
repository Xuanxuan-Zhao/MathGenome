import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C02_RATIONAL_DEFINITION

namespace JointExpansions.AN13.Expected
open Polynomial

def cancelZeros : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ {m n : ℕ} {p q : ℝ[X]},
    p.natDegree ≤ m → q.natDegree ≤ n → q ≠ 0 →
    (∀ x : Set.Icc a b, 0 ≤ q.eval x.val) →
    ∀ (f : C(Set.Icc a b, ℝ)) {d : ℝ}, 0 ≤ d →
    (∀ x : Set.Icc a b, |f x * q.eval x.val - p.eval x.val| ≤ d * q.eval x.val) →
    ∃ r ∈ rationalClass a b m n,
      (∀ x : Set.Icc a b, 0 < q.eval x.val → r x = p.eval x.val / q.eval x.val) ∧
      ∀ x : Set.Icc a b, |f x - r x| ≤ d

end JointExpansions.AN13.Expected
