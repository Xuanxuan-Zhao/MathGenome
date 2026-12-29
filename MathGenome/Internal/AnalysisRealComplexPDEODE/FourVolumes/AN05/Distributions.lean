import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Distributions

noncomputable section
open MeasureTheory TopologicalSpace
namespace FourVolumes.AN05.Distributions

abbrev SmoothTest := @FourVolumes.AN05.SmoothTest
abbrev ScalarDistribution := @FourVolumes.AN05.ScalarDistribution
abbrev regularDistribution := @FourVolumes.AN05.regularDistribution
abbrev distDeriv := @FourVolumes.AN05.distDeriv
abbrev distX := @FourVolumes.AN05.distX
abbrev distY := @FourVolumes.AN05.distY
abbrev distZ := @FourVolumes.AN05.distZ
abbrev distZBar := @FourVolumes.AN05.distZBar
abbrev convolutionDomain := @FourVolumes.AN05.convolutionDomain
abbrev reflectedTest := @FourVolumes.AN05.reflectedTest
abbrev distConvolution := @FourVolumes.AN05.distConvolution
abbrev localConvolution := @FourVolumes.AN05.localConvolution
abbrev memLocalLp := @FourVolumes.AN05.memLocalLp
abbrev tendstoLocalLp := @FourVolumes.AN05.tendstoLocalLp

variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜] {Ω : Opens (Cn n)}

theorem continuous_iff_fixed_support (T : SmoothTest Ω 𝕜 →ₗ[𝕜] 𝕜) :
    Continuous T ↔ ∀ (K : Compacts (Cn n)) (h : (K : Set (Cn n)) ⊆ Ω),
      Continuous (T ∘ TestFunction.ofSupportedIn h) :=
  TestFunction.continuous_iff_continuous_comp T

theorem regularDistribution_apply (f : Cn n → 𝕜)
    (hf : LocallyIntegrableOn f Ω (lebesgueVolume n)) (φ : SmoothTest Ω 𝕜) :
    regularDistribution Ω f hf φ = ∫ x, φ x * f x ∂lebesgueVolume n :=
  TestFunction.integralAgainstBilinCLM_eq_integral (B := ContinuousLinearMap.mul 𝕜 𝕜) hf

theorem distDeriv_apply (v : Cn n) (T : ScalarDistribution Ω 𝕜) (φ : SmoothTest Ω 𝕜) :
    distDeriv v T φ = -T (TestFunction.lineDerivCLM 𝕜 v φ) := rfl

theorem testDeriv_apply (v : Cn n) (φ : SmoothTest Ω 𝕜) (x : Cn n) :
    (TestFunction.lineDerivCLM 𝕜 v φ : SmoothTest Ω 𝕜) x = lineDeriv ℝ φ x v :=
  TestFunction.lineDerivCLM_apply_of_le le_top

theorem regularDistribution_convolution (f : Cn n → 𝕜)
    (hf : LocallyIntegrableOn f Ω (lebesgueVolume n))
    (ρ : SmoothTest (⊤ : Opens (Cn n)) 𝕜) (z : Cn n) (hz : z ∈ convolutionDomain Ω ρ) :
    distConvolution (regularDistribution Ω f hf) ρ z hz =
      localConvolution Ω f ρ ρ.hasCompactSupport z hz :=
  regularDistribution_apply f hf (reflectedTest Ω ρ z hz)

end FourVolumes.AN05.Distributions
