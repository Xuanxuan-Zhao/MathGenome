import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.FourierPairing

open ExpandedFA.Unbounded MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace Real
namespace FourVolumeAnalysis.AN09.SpectralPairingSpec
open WaveSpec SymmetricSpec
universe u

def boundedDensity_dense : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Operator ℂ H H) (ha : selfAdjoint A),
    closure {x : H | ∃ w : ℝ → ℝ, Measurable w ∧ (∀ r, 0 ≤ w r) ∧ MemLp w ∞ volume ∧
      (realResolutionValue A ha).diagonalMeasure x =
        volume.withDensity (fun r => ENNReal.ofReal (w r))} = (acSpaceValue A ha : Set H)

def spectralPairing_bound : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Operator ℂ H H) (ha : selfAdjoint A) (x v : H) (w : ℝ → ℝ),
    Measurable w → (∀ r, 0 ≤ w r) → MemLp w ∞ volume →
    (realResolutionValue A ha).diagonalMeasure x =
      volume.withDensity (fun r => ENNReal.ofReal (w r)) →
    let f := fun t : ℝ => ‖⟪v, waveEvolutionValue A ha (-t) x⟫_ℂ‖ ^ 2
    Integrable f ∧ (∫ t, f t) ≤ 2 * π * lpNorm w ∞ volume * ‖v‖ ^ 2

def waveEvolution_weak_decay : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Operator ℂ H H) (ha : selfAdjoint A) (x : H), x ∈ acSpaceValue A ha →
    ∀ L : H →L[ℂ] ℂ, let f := fun t : ℝ => L (waveEvolutionValue A ha (-t) x)
    Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0)

end FourVolumeAnalysis.AN09.SpectralPairingSpec
