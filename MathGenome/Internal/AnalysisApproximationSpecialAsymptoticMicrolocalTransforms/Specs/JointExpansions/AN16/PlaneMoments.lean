import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.PlaneMomentData
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! Necessity in AN16-D02-05, including the ambient polynomial of AN16-D02-01. -/
open MeasureTheory JointExpansions.AN19
namespace JointExpansions.AN16.PlaneMoments.Expected

def moment : Prop :=
  ∀ {d n : ℕ} (f : SchwartzMap (E n) ℂ) (j : ℕ) (V : Plane d n) (u : planeOffset V),
    (∫ y : planeOffset V, (dot y.val u.val : ℂ) ^ j * Td f V y
      ∂subspaceVolume (planeOffset V)) =
      ∫ x : E n, (dot x u.val : ℂ) ^ j * f x ∂euclideanVolume n

def necessary : Prop :=
  ∀ {d n : ℕ}, 1 ≤ d → d < n → ∀ f : SchwartzMap (E n) ℂ,
    planeMomentCondition (Td (d := d) f)

def compact : Prop :=
  ∀ {d n : ℕ} (f : E n → ℂ), HasCompactSupport f → uniformCompactPlane (Td (d := d) f)

end JointExpansions.AN16.PlaneMoments.Expected
