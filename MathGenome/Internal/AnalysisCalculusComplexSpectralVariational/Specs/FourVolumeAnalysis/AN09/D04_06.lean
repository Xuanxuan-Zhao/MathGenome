import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.DiagonalCompact
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D04_05

namespace FourVolumeAnalysis.AN09.Specs

local notation "H" => lp (fun _ : ℕ => ℂ) 2

/-- Coordinate i is the positive index i+1 in the example. -/
def powerDiagonalScale : Prop :=
  ∀ α : ℝ, 0 < α →
    ∃ D : H →L[ℂ] H,
      (∀ (x : H) (i : ℕ), D x i = ((((i+1 : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ) * x i) ∧
      IsCompactOperator D ∧
      (∀ i : ℕ, singularSeqValue D i = ((i+1 : ℕ) : ℝ) ^ (-α)) ∧
      (∀ p : ℝ, 1 ≤ p → (MemSchattenValue p D ↔ 1 < p * α)) ∧
      (α = 1 → MemSchattenValue 2 D ∧ schattenENormValue 1 D = ⊤) ∧
      (α = 1/2 → ¬ MemSchattenValue 2 D)

def positiveDiagonalSquare : Prop :=
  ∀ (a : ℕ → ℝ) (D : H →L[ℂ] H), (∀ i, 0 ≤ a i) →
    (∀ (x : H) (i : ℕ), D x i = (a i : ℂ) * x i) → MemSchattenValue 2 D →
    (∀ (x : H) (i : ℕ), (D.comp D) x i = ((a i ^ 2 : ℝ) : ℂ) * x i) ∧
    MemSchattenValue 1 (D.comp D) ∧
    idealTraceValue (D.comp D) = ((schattenNormValue 2 D ^ 2 : ℝ) : ℂ)

end FourVolumeAnalysis.AN09.Specs
