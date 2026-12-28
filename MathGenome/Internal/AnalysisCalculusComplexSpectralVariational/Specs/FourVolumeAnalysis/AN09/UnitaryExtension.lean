import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Dilation
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.l2Space

namespace FourVolumeAnalysis.AN09
open scoped InnerProductSpace

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Index zero denotes the first added coordinate. -/
abbrev ExtensionSpace (V : K →ₗᵢ[ℂ] K) :=
  WithLp 2 (K × lp (fun _ : ℕ => ↥(V.rangeᗮ)) 2)

universe u v
def unitaryExtensionSpec : Prop :=
  ∀ {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (T : H →L[ℂ] H) (j : H →ₗᵢ[ℂ] K) (V : K →ₗᵢ[ℂ] K),
    ‖T‖ ≤ 1 → MinimalIsometricPowerDilationValue T j V →
    ∃ (i : K →ₗᵢ[ℂ] ExtensionSpace V) (U : ExtensionSpace V ≃ₗᵢ[ℂ] ExtensionSpace V),
      (∀ k, i k = WithLp.toLp 2 (k, 0)) ∧
      (∀ x, (U x).fst = V x.fst + (x.snd 0 : K)) ∧
      (∀ x (n : ℕ), (U x).snd n = x.snd (n+1)) ∧
      MinimalUnitaryPowerDilationValue T (i.comp j) U

end FourVolumeAnalysis.AN09
