import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.IdealDefs

namespace FourVolumeAnalysis.AN09.Specs

def schattenHolder : Prop :=
  ∀ {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (A : K →L[ℂ] L) (B : H →L[ℂ] K) {p q r : ℝ}, 1 ≤ r → 1 / r = 1 / p + 1 / q →
    MemSchattenValue p A → MemSchattenValue q B →
    MemSchattenValue r (A.comp B) ∧
      schattenNormValue r (A.comp B) ≤ schattenNormValue p A * schattenNormValue q B

def schattenHolderLeftInfty : Prop :=
  ∀ {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (A : K →L[ℂ] L) (B : H →L[ℂ] K) {q : ℝ},
    MemSchattenInftyValue A → MemSchattenValue q B →
    MemSchattenValue q (A.comp B) ∧
      schattenNormValue q (A.comp B) ≤ schattenInftyNormValue A * schattenNormValue q B

def schattenHolderRightInfty : Prop :=
  ∀ {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (A : K →L[ℂ] L) (B : H →L[ℂ] K) {p : ℝ},
    MemSchattenValue p A → MemSchattenInftyValue B →
    MemSchattenValue p (A.comp B) ∧
      schattenNormValue p (A.comp B) ≤ schattenNormValue p A * schattenInftyNormValue B

def schattenHolderInfty : Prop :=
  ∀ {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (A : K →L[ℂ] L) (B : H →L[ℂ] K),
    MemSchattenInftyValue A → MemSchattenInftyValue B →
    MemSchattenInftyValue (A.comp B) ∧
      schattenInftyNormValue (A.comp B) ≤ schattenInftyNormValue A * schattenInftyNormValue B

end FourVolumeAnalysis.AN09.Specs
