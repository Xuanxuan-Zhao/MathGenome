import MathGenome.Internal.RealAnalysis.Specs.D11.Ch11.ConvolutionBound
import Mathlib.Analysis.Calculus.ContDiff.Defs

open MeasureTheory D11.Ch03 Specs.D11.Ch03.LebesgueMeasures
open Specs.D11.Ch11.ConvolutionBound
open scoped Pointwise ContDiff

namespace Specs.NotesR057.D11.U207

/-- R057-D11-207. Regularization and its first real derivative on completed Lebesgue space. -/
def convolution_derivative : Prop :=
  ∀ {d : ℕ} [NeZero d] {𝕜 : Type} [RCLike 𝕜] {g k : Point d → 𝕜},
    HasCompactSupport g →
    (letI := lebesgueSpace_value d; Integrable g (lebesgue_value d)) →
    HasCompactSupport k → ContDiff ℝ ∞ k →
    letI := lebesgueSpace_value d
    let C := convolution_value d g k
    ContDiff ℝ ∞ C ∧
    tsupport C ⊆ tsupport g + tsupport k ∧
    HasCompactSupport C ∧
    ∀ x : Point d,
      let D := fun y => (ContinuousLinearMap.mul ℝ 𝕜 (g y)).comp (fderiv ℝ k (x - y))
      Integrable (fun y => g y * k (x - y)) (lebesgue_value d) ∧
      Integrable D (lebesgue_value d) ∧
      HasFDerivAt C (∫ y, D y ∂lebesgue_value d) x

end Specs.NotesR057.D11.U207
