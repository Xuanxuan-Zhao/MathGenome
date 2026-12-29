import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace JointExpansions.AN15

/-- Uniform bounds M and L may be taken to be the respective sup norms. -/
def NearIdentitySpec : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : ℝ × E → E) (M L δ : ℝ),
    ContDiff ℝ 1 U →
    (∀ t y, ‖U (t,y)‖ ≤ M) →
    (∀ t y, ‖fderiv ℝ (fun z => U (t,z)) y‖ ≤ L) →
    |δ| * L < 1 →
    ∃ V : ℝ × E → E, ContDiff ℝ 1 V ∧
      (∀ t y, V (t, y + δ • U (t,y)) = y) ∧
      (∀ t x, V (t,x) + δ • U (t,V (t,x)) = x) ∧
      (∀ t x, ‖V (t,x) - x‖ ≤ |δ| * M) ∧
      (∀ t x, ‖fderiv ℝ (fun z => V (t,z)) x - ContinuousLinearMap.id ℝ E‖ ≤
        |δ| * L / (1 - |δ| * L))

end JointExpansions.AN15
