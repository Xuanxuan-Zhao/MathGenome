import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.ReverseWaves

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
namespace FourVolumeAnalysis.AN09.D02_05Spec
open WaveSpec SymmetricSpec
universe u v

def general : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (plus : Bool) (A : Operator ℂ H H) (h : selfAdjoint A)
    (B : Operator ℂ K K) (k : selfAdjoint B) (J W : K →L[ℂ] H),
    HasWaveOperatorValue plus A h B k J W →
    (∀ x, W x = W (acProjectionValue B k x)) ∧
    Set.range W ⊆ (acSpaceValue A h : Set H) ∧
    (∀ D : Set ℝ, MeasurableSet D → ∀ x,
      realResolutionValue A h D (W x) = W (realResolutionValue B k D x)) ∧
    (∀ f : ℝ → ℂ, Spec.IsBoundedMeasurable f → ∀ x,
      (realResolutionValue A h).spectralIntegral f (W x) =
        W ((realResolutionValue B k).spectralIntegral f x)) ∧
    ∀ x : B.domain, ∃ hx : W x ∈ A.domain, A ⟨W x, hx⟩ = W (B x)

def ordinary : Prop := ReverseWavesSpec.initial.{u} ∧ ReverseWavesSpec.reverse.{u}

abbrev scatteringType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (B : Operator ℂ H H) (k : selfAdjoint B),
    (H →L[ℂ] H) → (H →L[ℂ] H) → acSpaceValue B k →L[ℂ] H

def scatteringValue : scatteringType.{u} := fun B k Wp Wm =>
  (ContinuousLinearMap.adjoint Wp * Wm).comp (acSpaceValue B k).subtypeL

/-- The restriction takes values in the free ac space and is unitary there.
The last equality uses the subtype of the projected vector. -/
def scatteringLaw : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Operator ℂ H H) (h : selfAdjoint A)
    (B : Operator ℂ H H) (k : selfAdjoint B) (Wp Wm : H →L[ℂ] H),
    HasOrdinaryWaveOperatorValue true A h B k Wp →
    HasOrdinaryWaveOperatorValue false A h B k Wm →
    WaveCompleteValue A h Wp → WaveCompleteValue A h Wm →
    ∃ S : acSpaceValue B k ≃ₗᵢ[ℂ] acSpaceValue B k,
      (∀ x, (S x : H) = scatteringValue B k Wp Wm x) ∧
      ∀ D : Set ℝ, MeasurableSet D → ∀ x : acSpaceValue B k,
        ∃ hx : realResolutionValue B k D x ∈ acSpaceValue B k,
          (S ⟨_, hx⟩ : H) = realResolutionValue B k D (S x)

end FourVolumeAnalysis.AN09.D02_05Spec
