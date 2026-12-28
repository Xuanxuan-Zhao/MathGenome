import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.ResolventWaves

open ExpandedFA.Unbounded
namespace FourVolumeAnalysis.AN09.D02_12Spec
open WaveSpec SymmetricSpec ResolventWaveSpec
universe u

/-- AN09-D02-12. At any one nonreal point, the inverses on the domains
determine the resolvents since both shifted operators are onto. -/
def statement : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A₀ A : Operator ℂ H H) (h₀ : selfAdjoint A₀) (h : selfAdjoint A)
    (z : ℂ), z.im ≠ 0 → ∀ R₀ R : H →L[ℂ] H,
    inverseOnDomain A₀ z R₀ → inverseOnDomain A z R → Specs.MemSchattenValue 1 (R - R₀) →
    ∀ plus : Bool, ∃ W : H →L[ℂ] H,
      HasOrdinaryWaveOperatorValue plus A h A₀ h₀ W ∧ WaveCompleteValue A h W

end FourVolumeAnalysis.AN09.D02_12Spec
