import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Fundamental
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.LocalConvolution

noncomputable section
open FourVolumes.EQ01.Spatial.Spec FourVolumes.EQ01.Fundamental.Spec
open P102.U4 (relativeSupport translatedKernel)
open MeasureTheory
open scoped ContDiff
namespace FourVolumes.EQ01.ConvolutionRules.Spec

def compact : Prop :=
  ∀ {n : ℕ} {𝕜 : Type} [RCLike 𝕜] (E F : WholeDist n 𝕜),
    IsCompact (relativeSupport E) ∨ IsCompact (relativeSupport F) → ProperAddition E F

def pair : Prop :=
  ∀ {n : ℕ} {𝕜 : Type} [RCLike 𝕜] (E F : WholeDist n 𝕜), ProperAddition E F →
    (∃! u, IsProperConvolution E F u) ∧
    ∀ u, IsProperConvolution E F u → IsProperConvolution F E u ∧
      ∀ α : MultiIndex n,
        IsProperConvolution (P201.distributionDerivative α E) F (P201.distributionDerivative α u) ∧
        IsProperConvolution E (P201.distributionDerivative α F) (P201.distributionDerivative α u)

def bilinear : Prop :=
  ∀ {n : ℕ} {𝕜 : Type} [RCLike 𝕜] (E F G u v : WholeDist n 𝕜) (a b : 𝕜),
    IsProperConvolution E G u → IsProperConvolution F G v →
    IsProperConvolution (a • E + b • F) G (a • u + b • v) ∧
    IsProperConvolution G (a • E + b • F) (a • u + b • v)

def unit : Prop :=
  ∀ {n : ℕ} {𝕜 : Type} [RCLike 𝕜] (F : WholeDist n 𝕜),
    IsProperConvolution (deltaZero n 𝕜) F F ∧ IsProperConvolution F (deltaZero n 𝕜) F

def smooth : Prop :=
  ∀ {n : ℕ} {𝕜 : Type} [RCLike 𝕜] (E : WholeDist n 𝕜) (f : Test 𝕜 (⊤ : Domain n)),
    let g := fun x => E (translatedKernel f x)
    ContDiff ℝ ∞ g ∧ IsCompact (relativeSupport (P201.regularDistribution ⊤ f)) ∧
      IsProperConvolution E (P201.regularDistribution ⊤ f) (P201.regularDistribution ⊤ g)

def divergence : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ x : Space n,
    (∫⁻ y : Space n, (fun _ : Space n => (1 : ENNReal)) (x - y) * 1) = ⊤

end FourVolumes.EQ01.ConvolutionRules.Spec
