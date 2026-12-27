import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D01_TYPE_DEF
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Specs.JointAnalysis.AN08.Rademacher
namespace JointAnalysis.AN08.Specs
universe u

/-- A real inner product on each finite-dimensional subspace, with both
the diagonal estimates and the resulting norm comparison. -/
def finiteHilbert : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Nontrivial X] {T C : ℝ}, hasType X 2 T → hasCotype X 2 C →
    ∀ (E : Submodule ℝ X) [FiniteDimensional ℝ E],
    ∃ B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ,
      (∀ x y, B x y = B y x) ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧
      ∀ x, ‖x‖ ^ 2 ≤ B x x ∧ B x x ≤ (Real.sqrt (Real.pi / 2) * T * C) ^ 2 * ‖x‖ ^ 2 ∧
        ‖x‖ ≤ Real.sqrt (B x x) ∧ Real.sqrt (B x x) ≤ Real.sqrt (Real.pi / 2) * T * C * ‖x‖

end JointAnalysis.AN08.Specs
