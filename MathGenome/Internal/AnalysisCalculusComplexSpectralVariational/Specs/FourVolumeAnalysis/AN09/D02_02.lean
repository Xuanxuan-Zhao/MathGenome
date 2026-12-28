import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Dilation

namespace Specs.FourVolumeAnalysis.AN09
open _root_.FourVolumeAnalysis.AN09

universe u v w

def existsMinimalUnitaryDilation : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H), ‖T‖ ≤ 1 →
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (j : H →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K),
      MinimalUnitaryPowerDilationValue T j U

def uniqueMinimalUnitaryDilation : Prop :=
  ∀ {H : Type u} {K : Type v} {L : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (T : H →L[ℂ] H) (j : H →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K)
    (i : H →ₗᵢ[ℂ] L) (V : L ≃ₗᵢ[ℂ] L),
    MinimalUnitaryPowerDilationValue T j U → MinimalUnitaryPowerDilationValue T i V →
    ∃! Q : K ≃ₗᵢ[ℂ] L, (∀ h, Q (j h) = i h) ∧ (∀ x, Q (U x) = V (Q x))

end Specs.FourVolumeAnalysis.AN09
