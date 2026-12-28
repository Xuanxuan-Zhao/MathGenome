import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.WaveDefs

open ExpandedFA.Unbounded Filter
open scoped Topology
namespace FourVolumeAnalysis.AN09.WaveReductionSpec
open WaveSpec SymmetricSpec
universe u v

/-- Commutation with the orthogonal projection expresses reduction. -/
def reduction : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Operator ℂ H H) (h : selfAdjoint A),
    (∀ B : Set ℝ, MeasurableSet B → ∀ x,
      acProjectionValue A h (realResolutionValue A h B x) =
        realResolutionValue A h B (acProjectionValue A h x)) ∧
    ∀ s x, acProjectionValue A h (waveEvolutionValue A h s x) =
      waveEvolutionValue A h s (acProjectionValue A h x)

def denseLimit : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (plus : Bool) (A : Operator ℂ H H) (h : selfAdjoint A)
    (A₀ : Operator ℂ K K) (h₀ : selfAdjoint A₀) (J : K →L[ℂ] H)
    (D : Set K), (acSpaceValue A₀ h₀ : Set K) ⊆ closure D →
    (∀ x ∈ D, ∃ y, Tendsto (fun t => waveEvolutionValue A h t
      (J (waveEvolutionValue A₀ h₀ (-t) x))) (waveTimeValue plus) (𝓝 y)) →
    WaveExistsValue plus A h A₀ h₀ J

def intertwining : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (plus : Bool) (A : Operator ℂ H H) (h : selfAdjoint A)
    (A₀ : Operator ℂ K K) (h₀ : selfAdjoint A₀) (J W : K →L[ℂ] H),
    HasWaveOperatorValue plus A h A₀ h₀ J W →
    (∀ x, W x = W (acProjectionValue A₀ h₀ x)) ∧
    ∀ s x, waveEvolutionValue A h s (W x) = W (waveEvolutionValue A₀ h₀ s x)

end FourVolumeAnalysis.AN09.WaveReductionSpec
