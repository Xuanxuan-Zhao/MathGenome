import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D02_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.WaveReduction

open ExpandedFA.Unbounded MeasureTheory Set
namespace FourVolumeAnalysis.AN09.CookSpec
open WaveSpec SymmetricSpec
universe u v

/-- Cook's criterion, with true denoting the outgoing limit. -/
def statement : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (plus : Bool) (A : Operator ℂ H H) (h : selfAdjoint A)
    (A₀ : Operator ℂ K K) (h₀ : selfAdjoint A₀) (J C : K →L[ℂ] H),
    DuhamelSpec.domainCondition A₀ A J C →
    ∀ D : Submodule ℂ K, D ≤ acSpaceValue A₀ h₀ →
    (acSpaceValue A₀ h₀ : Set K) ⊆ closure (D : Set K) →
    (∀ x ∈ D, IntegrableOn (fun t : ℝ => ‖C (waveEvolutionValue A₀ h₀ (-t) x)‖)
      (if plus then Ici 0 else Iic 0)) →
    WaveExistsValue plus A h A₀ h₀ J

end FourVolumeAnalysis.AN09.CookSpec
