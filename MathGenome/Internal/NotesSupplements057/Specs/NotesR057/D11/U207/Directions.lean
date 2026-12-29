import MathGenome.Internal.RealAnalysis.Specs.D11.Ch11.SmoothMollifier

open MeasureTheory D11.Ch03 Specs.D11.Ch03.LebesgueMeasures
open Specs.D11.Ch11.SmoothMollifier (iterDirectional)
open Specs.D11.Ch11.ConvolutionBound (convolution_value)
open scoped ContDiff

namespace Specs.NotesR057.D11.U207

/-- R057-D11-207. Pointwise regularization in any list of directions. -/
def convolution_directions : Prop :=
  ∀ {d : ℕ} [NeZero d] {𝕜 : Type} [RCLike 𝕜] {g k : Point d → 𝕜},
    HasCompactSupport g →
    (letI := lebesgueSpace_value d; Integrable g (lebesgue_value d)) →
    HasCompactSupport k → ContDiff ℝ ∞ k →
    ∀ (vs : List (Point d)) (x : Point d),
      letI := lebesgueSpace_value d
      Integrable (fun y => g y * iterDirectional vs k (x - y)) (lebesgue_value d) ∧
      iterDirectional vs (convolution_value d g k) x =
        ∫ y, g y * iterDirectional vs k (x - y) ∂lebesgue_value d

/-- R057-D11-207. Evaluation of the real Fréchet derivative at every order. -/
def iterDirectional_ofFn : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {f : Point d → 𝕜}, ContDiff ℝ ∞ f →
    ∀ {j : ℕ} (v : Fin j → Point d) (x : Point d),
      iterDirectional (List.ofFn v) f x = iteratedFDeriv ℝ j f x v

end Specs.NotesR057.D11.U207
