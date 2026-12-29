import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.PlaneMomentData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.SupportData

open MeasureTheory JointExpansions.AN19
open scoped ContDiff
namespace JointExpansions.AN16.D02_05.Expected

def compactPlaneRange : Prop :=
  ∀ {d n : ℕ}, 1 ≤ d → d < n →
    ∀ g : (V : Plane d n) → planeOffset V → ℂ,
    smoothPlaneData g → uniformCompactPlane g →
    ((∃! f : E n → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ g = Td f) ↔
      ∀ j : ℕ, ∃ P : E n → ℂ, isHomogeneousPolynomial j P ∧
        ∀ (V : Plane d n) (u : planeOffset V),
          (∫ y : planeOffset V, (dot y.val u.val : ℂ)^j * g V y
            ∂subspaceVolume (planeOffset V)) = P u.val) ∧
    (∀ f : E n → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → g = Td f →
      ∀ K : Set (E n), IsSupportSet K →
        (∀ (V : Plane d n) (y : planeOffset V),
          (∀ z : V.space, y.val + z.val ∉ K) → g V y = 0) →
        tsupport f ⊆ K)

end JointExpansions.AN16.D02_05.Expected
