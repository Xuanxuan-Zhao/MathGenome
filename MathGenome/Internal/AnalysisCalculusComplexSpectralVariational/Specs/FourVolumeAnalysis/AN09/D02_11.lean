import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D02_10

open ExpandedFA.Unbounded
namespace FourVolumeAnalysis.AN09.KatoRosenblumSpec
open SymmetricSpec WaveSpec
universe u

/-- The restriction of W identifies the two ac spaces, including the exact
domains of the parts. The operator identity is written in the ambient space. -/
def statement : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A₀ A : Operator ℂ H H) (h₀ : selfAdjoint A₀) (h : selfAdjoint A),
    A₀.domain = A.domain →
    ∀ C : H →L[ℂ] H, Specs.MemSchattenValue 1 C →
    (∀ (x : A₀.domain) (y : A.domain), (x : H) = y → A y - A₀ x = C x) →
    ∀ plus : Bool, ∃ W : H →L[ℂ] H,
      HasOrdinaryWaveOperatorValue plus A h A₀ h₀ W ∧ WaveCompleteValue A h W ∧
      ∃ U : acSpaceValue A₀ h₀ ≃ₗᵢ[ℂ] acSpaceValue A h,
        (∀ x, (U x : H) = W x) ∧
        (∀ x, (U x : H) ∈ A.domain ↔ (x : H) ∈ A₀.domain) ∧
        ∀ x : acSpaceValue A₀ h₀, ∀ (hx : (x : H) ∈ A₀.domain) (hy : (U x : H) ∈ A.domain),
          A ⟨U x, hy⟩ = W (A₀ ⟨x, hx⟩)

end FourVolumeAnalysis.AN09.KatoRosenblumSpec
