import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.IdealDefs

namespace FourVolumeAnalysis.AN09.Specs
open scoped ENNReal

def schattenTests : Prop :=
  ∀ {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] K) {p q : ℝ}, 1 ≤ p → 1 ≤ q → 1 = 1 / p + 1 / q → IsCompactOperator A →
    schattenENormValue p A =
      ⨆ (B : H →L[ℂ] K) (_ : FiniteDimensional ℂ B.range) (_ : schattenNormValue q B ≤ 1),
        ENNReal.ofReal ‖idealTraceValue (B.adjoint.comp A)‖

def schattenTestsOne : Prop :=
  ∀ {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] K), IsCompactOperator A →
    schattenENormValue 1 A =
      ⨆ (B : H →L[ℂ] K) (_ : FiniteDimensional ℂ B.range) (_ : ‖B‖ ≤ 1),
        ENNReal.ofReal ‖idealTraceValue (B.adjoint.comp A)‖

def schattenTestsInfty : Prop :=
  ∀ {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] K), IsCompactOperator A →
    ENNReal.ofReal ‖A‖ =
      ⨆ (B : H →L[ℂ] K) (_ : FiniteDimensional ℂ B.range) (_ : schattenNormValue 1 B ≤ 1),
        ENNReal.ofReal ‖idealTraceValue (B.adjoint.comp A)‖

end FourVolumeAnalysis.AN09.Specs
