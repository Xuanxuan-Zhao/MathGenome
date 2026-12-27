import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Rademacher
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory
open scoped ENNReal
namespace JointAnalysis.AN08.Specs

/-- A continuous synthesis map bounded below on all of real ℓ², with
exactly the closed digit span as its range. Above one a continuous
left inverse gives the projection by composition with synthesis. -/
def rademacherCopyType : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ∃ S : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] Lp ℝ p radMeasure,
      (∀ i : ℕ, ⇑(S (lp.single 2 i 1)) =ᵐ[radMeasure] rademacher (i+1)) ∧
      (∃ A : ℝ, 0 < A ∧ ∀ x, A * ‖x‖ ≤ ‖S x‖) ∧
      LinearMap.range S.toLinearMap =
        (Submodule.span ℝ (Set.range (fun i : ℕ => S (lp.single 2 i 1)))).topologicalClosure ∧
      (1 < p → ∃ P : Lp ℝ p radMeasure →L[ℝ] Lp ℝ p radMeasure,
        (∀ y, P (P y) = P y) ∧ LinearMap.range P.toLinearMap = LinearMap.range S.toLinearMap)

end JointAnalysis.AN08.Specs
