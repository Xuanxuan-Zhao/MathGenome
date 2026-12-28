import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.MultiplierNorm

open MeasureTheory

namespace FourVolumeAnalysis.AN04.Expected

def cauchyPotentialWeak : Prop :=
  ∀ (h : ℂ → ℂ) (hh : MemLp h 2 volume),
    (∃ K : Set ℂ, IsCompact K ∧ ∀ᵐ z ∂volume, z ∉ K → h z = 0) →
    LocallyL2On Set.univ (cauchyPotential h) ∧
    EqOnPlaneTests Set.univ (planePairing Set.univ h)
      (testDerivative dbar (planePairing Set.univ (cauchyPotential h))) ∧
    EqOnPlaneTests Set.univ (planePairing Set.univ (beurling (hh.toLp h)))
      (testDerivative wirtinger (planePairing Set.univ (cauchyPotential h)))

def cauchyPotentialMultiplier : Prop :=
  beurling_fourier_iff ∧ beurling_add ∧ beurling_smul ∧ norm_beurling ∧
  memPlaneH2_beurling ∧ planeH2Norm_beurling

end FourVolumeAnalysis.AN04.Expected
