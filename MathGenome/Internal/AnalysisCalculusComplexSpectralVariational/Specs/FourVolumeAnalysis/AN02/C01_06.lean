import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace Specs.FourVolumeAnalysis.AN02

def boundedBilinear_fderiv : Prop :=
  ∀ {E F₁ F₂ G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (U : Set E) (_hU : IsOpen U) (B : F₁ →ₗ[ℝ] F₂ →ₗ[ℝ] G)
    (C : ℝ) (_hC : 0 ≤ C) (_bound : ∀ u v, ‖B u v‖ ≤ C * ‖u‖ * ‖v‖)
    (f : E → F₁) (g : E → F₂) (x : E) (_hx : x ∈ U)
    (_hf : DifferentiableAt ℝ f x) (_hg : DifferentiableAt ℝ g x),
    DifferentiableAt ℝ (fun y => B (f y) (g y)) x ∧
      ∀ h : E, fderiv ℝ (fun y => B (f y) (g y)) x h =
        B (fderiv ℝ f x h) (g x) + B (f x) (fderiv ℝ g x h)

def boundedBilinear_contDiffOn : Prop :=
  ∀ {E F₁ F₂ G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (U : Set E) (_hU : IsOpen U) (B : F₁ →ₗ[ℝ] F₂ →ₗ[ℝ] G)
    (C : ℝ) (_hC : 0 ≤ C) (_bound : ∀ u v, ‖B u v‖ ≤ C * ‖u‖ * ‖v‖)
    (f : E → F₁) (g : E → F₂)
    (_hf : ContDiffOn ℝ 1 f U) (_hg : ContDiffOn ℝ 1 g U),
    ContDiffOn ℝ 1 (fun y => B (f y) (g y)) U

end Specs.FourVolumeAnalysis.AN02
