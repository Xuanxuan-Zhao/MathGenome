import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C01_06
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

namespace FourVolumeAnalysis.AN02

theorem boundedBilinear_fderiv {E F₁ F₂ G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (U : Set E) (_hU : IsOpen U) (B : F₁ →ₗ[ℝ] F₂ →ₗ[ℝ] G)
    (C : ℝ) (_hC : 0 ≤ C) (bound : ∀ u v, ‖B u v‖ ≤ C * ‖u‖ * ‖v‖)
    (f : E → F₁) (g : E → F₂) (x : E) (_hx : x ∈ U)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => B (f y) (g y)) x ∧
      ∀ h : E, fderiv ℝ (fun y => B (f y) (g y)) x h =
        B (fderiv ℝ f x h) (g x) + B (f x) (fderiv ℝ g x h) := by
  let L := B.mkContinuous₂ C bound
  have hd := L.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt
  refine ⟨hd.differentiableAt, fun h => ?_⟩
  change fderiv ℝ (fun y => L (f y) (g y)) x h = _
  rw [hd.fderiv]
  exact add_comm _ _

theorem boundedBilinear_contDiffOn {E F₁ F₂ G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (U : Set E) (_hU : IsOpen U) (B : F₁ →ₗ[ℝ] F₂ →ₗ[ℝ] G)
    (C : ℝ) (_hC : 0 ≤ C) (bound : ∀ u v, ‖B u v‖ ≤ C * ‖u‖ * ‖v‖)
    (f : E → F₁) (g : E → F₂)
    (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U) :
    ContDiffOn ℝ 1 (fun y => B (f y) (g y)) U := by
  let L := B.mkContinuous₂ C bound
  exact L.isBoundedBilinearMap.contDiff.comp₂_contDiffOn hf hg

end FourVolumeAnalysis.AN02
