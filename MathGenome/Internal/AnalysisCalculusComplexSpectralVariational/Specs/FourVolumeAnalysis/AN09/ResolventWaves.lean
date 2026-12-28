import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D02_10

open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
namespace FourVolumeAnalysis.AN09.ResolventWaveSpec
open SymmetricSpec WaveSpec
universe u

/-- Left inverse on the domain, sufficient since the nonreal shift is onto. -/
def inverseOnDomain {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : Operator ℂ H H) (z : ℂ) (R : H →L[ℂ] H) : Prop :=
  ∀ x : A.domain, R (A x - z • (x : H)) = (x : H)

def multiplier : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Operator ℂ H H) (h : selfAdjoint A) (z : ℂ), z.im ≠ 0 →
    ∀ R : H →L[ℂ] H, inverseOnDomain A z R →
    Spec.IsBoundedMeasurable (fun r : ℝ => ((r : ℂ) - z)⁻¹) ∧
    R = (realResolutionValue A h).spectralIntegral (fun r => ((r : ℂ) - z)⁻¹) ∧
    Set.MapsTo R (acSpaceValue A h) (acSpaceValue A h) ∧
    (acSpaceValue A h : Set H) ⊆ closure ((fun x => R (R x)) '' (acSpaceValue A h : Set H))

def waves : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A₀ A : Operator ℂ H H) (h₀ : selfAdjoint A₀) (h : selfAdjoint A)
    (z : ℂ), z.im ≠ 0 → ∀ R₀ R : H →L[ℂ] H,
    inverseOnDomain A₀ z R₀ → inverseOnDomain A z R → Specs.MemSchattenValue 1 (R - R₀) →
    DuhamelSpec.domainCondition A₀ A (R.comp R₀) (R₀ - R) ∧
    WaveExistsValue true A h A₀ h₀ (R.comp R₀) ∧
    WaveExistsValue false A h A₀ h₀ (R.comp R₀)

end FourVolumeAnalysis.AN09.ResolventWaveSpec
