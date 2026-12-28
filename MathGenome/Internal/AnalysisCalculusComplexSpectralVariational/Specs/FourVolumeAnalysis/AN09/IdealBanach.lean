import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.IdealDefs

namespace FourVolumeAnalysis.AN09.Specs
open Filter Topology

def schattenZero : Prop :=
  ∀ {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {p : ℝ},
    1 ≤ p → MemSchattenValue p (0 : H →L[ℂ] K) ∧ schattenNormValue p (0 : H →L[ℂ] K) = 0

def schattenAdd : Prop :=
  ∀ {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {p : ℝ},
    ∀ A B : H →L[ℂ] K, MemSchattenValue p A → MemSchattenValue p B →
      MemSchattenValue p (A + B) ∧
      schattenNormValue p (A + B) ≤ schattenNormValue p A + schattenNormValue p B

def schattenSmul : Prop :=
  ∀ {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {p : ℝ},
    ∀ (c : ℂ) (A : H →L[ℂ] K), MemSchattenValue p A →
      MemSchattenValue p (c • A) ∧ schattenNormValue p (c • A) = ‖c‖ * schattenNormValue p A

def schattenNormBounds : Prop :=
  ∀ {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {p : ℝ},
    ∀ A : H →L[ℂ] K, MemSchattenValue p A →
      ‖A‖ ≤ schattenNormValue p A ∧ (schattenNormValue p A = 0 ↔ A = 0)

def schattenComplete : Prop :=
  ∀ {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {p : ℝ},
    ∀ A : ℕ → H →L[ℂ] K, (∀ n, MemSchattenValue p (A n)) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, schattenNormValue p (A m - A n) < ε) →
      ∃ T : H →L[ℂ] K, MemSchattenValue p T ∧ Tendsto A atTop (𝓝 T) ∧
        Tendsto (fun n => schattenNormValue p (A n - T)) atTop (𝓝 0)

def schattenEndpointsComplete : Prop :=
  ∀ {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
    IsComplete {A : H →L[ℂ] K | MemCompactInftyValue A} ∧
    IsComplete {A : H →L[ℂ] K | MemSchattenInftyValue A}

end FourVolumeAnalysis.AN09.Specs
