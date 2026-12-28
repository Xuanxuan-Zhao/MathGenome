import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.IdealBanach
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace FourVolumeAnalysis.AN09.Specs
open scoped ComplexConjugate
universe u v
variable {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Functionals are evaluated and compared only on P. The equivalence for
every nonnegative C says the trace map takes the closed C-ball onto the
dual closed C-ball. Uniqueness is among all representatives, without a
norm restriction. -/
def traceDuality (P : (H →L[ℂ] K) → Prop) (N : (H →L[ℂ] K) → ℝ)
    (Q : (H →L[ℂ] K) → Prop) (M : (H →L[ℂ] K) → ℝ) : Prop :=
  let T := fun B A : H →L[ℂ] K => idealTraceValue (B.adjoint.comp A)
  (∀ B, Q B → ∀ A, P A → MemSchattenValue 1 (B.adjoint.comp A) ∧
    ‖T B A‖ ≤ M B * N A) ∧
  (∀ B D, Q B → Q D → ∀ A, P A → T (B + D) A = T B A + T D A) ∧
  (∀ (c : ℂ) B, Q B → ∀ A, P A → T (c • B) A = conj c * T B A) ∧
  (∀ B D, (∀ A, P A → T B A = T D A) → B = D) ∧
  ∀ (L : (H →L[ℂ] K) → ℂ) (C : ℝ), 0 ≤ C →
    ((∀ A D, P A → P D → L (A + D) = L A + L D) ∧
     (∀ (c : ℂ) A, P A → L (c • A) = c * L A) ∧
     (∀ A, P A → ‖L A‖ ≤ C * N A) ↔
     ∃ B, Q B ∧ M B ≤ C ∧ ∀ A, P A → L A = T B A)

def schattenTraceDuality : Prop :=
  schattenZero.{u,v} ∧ schattenAdd.{u,v} ∧ schattenSmul.{u,v} ∧
  schattenNormBounds.{u,v} ∧ schattenComplete.{u,v} ∧ schattenEndpointsComplete.{u,v} ∧
  ∀ {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
    (∀ p q : ℝ, 1 < p → 1 ≤ q → 1 = 1 / p + 1 / q →
      traceDuality (H := H) (K := K) (MemSchattenValue p) (schattenNormValue p)
        (MemSchattenValue q) (schattenNormValue q)) ∧
    traceDuality (H := H) (K := K) (MemSchattenValue 1) (schattenNormValue 1)
      MemSchattenInftyValue schattenInftyNormValue ∧
    traceDuality (H := H) (K := K) MemCompactInftyValue schattenInftyNormValue
      (MemSchattenValue 1) (schattenNormValue 1)

end FourVolumeAnalysis.AN09.Specs
