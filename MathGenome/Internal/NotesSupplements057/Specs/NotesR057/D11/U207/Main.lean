import MathGenome.Internal.RealAnalysis.Specs.D11.Ch11.SmoothMollifier

open MeasureTheory D11.Ch03 Specs.D11.Ch03.LebesgueMeasures
open Specs.D11.Ch11.SmoothMollifier Specs.D11.Ch11.ConvolutionBound
open scoped ContDiff Pointwise

namespace Specs.NotesR057.D11.U207

/-- R057-D11-207, including the operator and list formulations at order zero. -/
def Regularized {d : ℕ} [NeZero d] {𝕜 : Type} [RCLike 𝕜]
    (g : Point d → 𝕜) (t : ℝ) : Prop :=
  letI := lebesgueSpace_value d
  let k : Point d → 𝕜 := fun x => (scaledMollifier_value d t x : 𝕜)
  let C := convolution_value d g k
  ContDiff ℝ ∞ C ∧
  tsupport C ⊆ tsupport g + tsupport k ∧
  tsupport g + tsupport k ⊆ tsupport g + Metric.closedBall 0 t ∧
  HasCompactSupport C ∧
  (∀ (j : ℕ) (x : Point d),
    Integrable (fun y => g y • iteratedFDeriv ℝ j k (x - y)) (lebesgue_value d) ∧
    iteratedFDeriv ℝ j C x =
      ∫ y, g y • iteratedFDeriv ℝ j k (x - y) ∂lebesgue_value d) ∧
  (∀ (vs : List (Point d)) (x : Point d),
    Integrable (fun y => g y * iterDirectional vs k (x - y)) (lebesgue_value d) ∧
    iterDirectional vs C x =
      ∫ y, g y * iterDirectional vs k (x - y) ∂lebesgue_value d)

def regularization_integrable : Prop :=
  ∀ {d : ℕ} [NeZero d] {𝕜 : Type} [RCLike 𝕜] {g : Point d → 𝕜},
    HasCompactSupport g →
    (letI := lebesgueSpace_value d; Integrable g (lebesgue_value d)) →
    ∀ {t : ℝ}, 0 < t → Regularized g t

def regularization_continuous : Prop :=
  ∀ {d : ℕ} [NeZero d] {𝕜 : Type} [RCLike 𝕜] {g : Point d → 𝕜},
    HasCompactSupport g → Continuous g → ∀ {t : ℝ}, 0 < t → Regularized g t

end Specs.NotesR057.D11.U207
