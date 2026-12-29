import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.RotationMeasure
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.D02_02

open MeasureTheory JointExpansions.AN19
open scoped Matrix.Norms.Frobenius
namespace JointExpansions.AN16.ExteriorMeans
open RotationMeasure

def Expected.average : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (f : SchwartzMap (E n) ℂ) (z : E n),
    ∃ (F : SchwartzMap (E n) ℂ) (h : ℝ → ℂ) (a : O n → Direction n → Direction n),
      (∀ Q w, (a Q w).val = Q.val.toEuclideanLin w.val) ∧
      (∀ y, F y = ∫ Q : O n, f (z + Q.val.toEuclideanLin y) ∂normalized (induced n)) ∧
      (∀ y, F y = h (‖y‖ ^ 2)) ∧
      (∀ w s, R F w s = ∫ Q : O n, R f (a Q w) (s + dot z (a Q w).val)
        ∂normalized (induced n)) ∧
      ∀ (w : Direction n) (r : ℝ), F (r • w.val) =
        ∫ θ : Direction n, f (z + r • θ.val) ∂normalized (surfaceMeasure n)

def Expected.vanish : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (f : SchwartzMap (E n) ℂ) (A : ℝ), 0 ≤ A →
    (∀ w s, A < |s| → R f w s = 0) →
    ∀ (z : E n) (r : ℝ), A + ‖z‖ < r →
      (∫ θ : Direction n, f (z + r • θ.val) ∂normalized (surfaceMeasure n)) = 0

end JointExpansions.AN16.ExteriorMeans
