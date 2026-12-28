import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Convex
import Mathlib.Analysis.InnerProductSpace.Basic

universe u
namespace FourVolumeAnalysis.AN17.Specs

/-- Existence and comparison estimates for AN17-C01-04. -/
def penalizedMinimum : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H → WithTop ℝ), Proper J → IsConvex J → IsLowerSemicontinuous J →
    let S := {x : H | ∀ y, J x ≤ J y}
    S.Nonempty → ∀ z : H,
    IsClosed S ∧ Convex ℝ S ∧
    (∃! p : H, p ∈ S ∧ ∀ v ∈ S, ‖p - z‖ ≤ ‖v - z‖) ∧
    ∀ ε : ℝ, 0 < ε →
      let F := fun x : H => J x + ((ε / 2 * ‖x - z‖ ^ 2 : ℝ) : WithTop ℝ)
      (∃! x : H, ∀ y, F x ≤ F y) ∧
      ∀ p ∈ S, ∀ x : H, (∀ y, F x ≤ F y) →
        ‖x - z‖ ≤ ‖p - z‖ ∧
        ∃ m r : ℝ, J p = (m : WithTop ℝ) ∧ J x = (r : WithTop ℝ) ∧
          0 ≤ r - m ∧ r - m ≤ ε / 2 * ‖p - z‖ ^ 2

end FourVolumeAnalysis.AN17.Specs
