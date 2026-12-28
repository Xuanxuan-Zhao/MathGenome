import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C01_01

open Filter Topology

namespace Specs.FourVolumeAnalysis.AN09

def compactResolventBound : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : X →L[ℂ] X) (F : Set ℂ), IsCompact F → F ⊆ resolventSet ℂ T →
    let M := sSup ((fun z : ℂ => ‖resolvent T z‖) '' F)
    ∀ V : X →L[ℂ] X, M * ‖V‖ < 1 → ∀ z ∈ F,
      z ∈ resolventSet ℂ (T + V) ∧
      ‖resolvent (T + V) z - resolvent T z‖ ≤ M ^ 2 * ‖V‖ / (1 - M * ‖V‖)

def compactResolventStability : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : X →L[ℂ] X) (F : Set ℂ), IsCompact F → F ⊆ resolventSet ℂ T →
    (∀ᶠ V in 𝓝 (0 : X →L[ℂ] X), F ⊆ resolventSet ℂ (T + V)) ∧
    TendstoUniformlyOn (fun V : X →L[ℂ] X => resolvent (T + V))
      (resolvent T) (𝓝 0) F

def spectrumEventuallySubset : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : X →L[ℂ] X) (U : Set ℂ), IsOpen U → spectrum ℂ T ⊆ U →
    ∀ᶠ V in 𝓝 (0 : X →L[ℂ] X), spectrum ℂ (T + V) ⊆ U

end Specs.FourVolumeAnalysis.AN09
