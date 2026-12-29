import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U207.Derivative
import MathGenome.Internal.NotesSupplements057.NotesR057.D11.U207.Transport
import Mathlib.Analysis.Calculus.ContDiff.Convolution

open MeasureTheory Set D11.Ch03 Specs.D11.Ch03.LebesgueMeasures
open scoped Pointwise ContDiff Convolution

namespace NotesR057.D11.U207

/-- R057-D11-207. Smooth convolution of a compactly supported integrable input
with a test function, including the operator integral at each point. -/
theorem convolution_derivative {d : ℕ} [NeZero d] {𝕜 : Type} [RCLike 𝕜]
    {g k : Point d → 𝕜} (hg : HasCompactSupport g)
    (hi : letI := lebesgueSpace_value d; Integrable g (lebesgue_value d))
    (hk : HasCompactSupport k) (hs : ContDiff ℝ ∞ k) :
    letI := lebesgueSpace_value d
    let C := D11.Ch11.ConvolutionBound.convolution d g k
    ContDiff ℝ ∞ C ∧
    tsupport C ⊆ tsupport g + tsupport k ∧
    HasCompactSupport C ∧
    ∀ x : Point d,
      let D := fun y => (ContinuousLinearMap.mul ℝ 𝕜 (g y)).comp (fderiv ℝ k (x - y))
      Integrable (fun y => g y * k (x - y)) (lebesgue_value d) ∧
      Integrable D (lebesgue_value d) ∧
      HasFDerivAt C (∫ y, D y ∂lebesgue_value d) x := by
  let L := ContinuousLinearMap.mul ℝ 𝕜
  have hl := ((integrable_completed_iff g).mp hi).locallyIntegrable
  have hv (x : Point d) :
      letI := lebesgueSpace_value d
      Integrable (fun y => g y * k (x - y)) (lebesgue_value d) :=
    (integrable_completed_iff _).mpr (hk.convolutionExists_right L hl hs.continuous x)
  have he : D11.Ch11.ConvolutionBound.convolution d g k = (g ⋆[L, volume] k) := by
    funext x
    exact integral_completed_eq _ (hv x)
  dsimp only
  rw [he]
  refine ⟨hk.contDiff_convolution_right L hl hs, ?_, hg.convolution L hk, ?_⟩
  · exact closure_minimal
      ((support_convolution_subset L).trans (add_subset_add subset_closure subset_closure))
      (hg.isCompact.add hk).isClosed
  · intro x
    let D := fun y => (L (g y)).comp (fderiv ℝ k (x - y))
    have hs1 : ContDiff ℝ 1 k := hs.of_le (by simp)
    have hd : letI := lebesgueSpace_value d; Integrable D (lebesgue_value d) :=
      (integrable_completed_iff D).mpr ((hk.fderiv ℝ).convolutionExists_right
        (L.precompR (Point d)) hl (hs1.continuous_fderiv one_ne_zero) x)
    refine ⟨hv x, hd, ?_⟩
    change HasFDerivAt _ (∫ y, D y ∂lebesgue_value d) x
    rw [integral_completed_eq D hd]
    exact hk.hasFDerivAt_convolution_right L hl hs1 x

end NotesR057.D11.U207
