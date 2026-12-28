import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.IdealDefs
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

namespace FourVolumeAnalysis.AN09.Specs
open InnerProductSpace

-- Only the restriction to finite rank is needed. C may be any bound,
-- in particular the norm of the original continuous linear functional.

def schattenRepresenter : Prop :=
  ∀ {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : (H →L[ℂ] K) → ℂ) (C : ℝ) {p : ℝ}, 1 ≤ p → 0 ≤ C →
    (∀ A D : H →L[ℂ] K, FiniteDimensional ℂ A.range → FiniteDimensional ℂ D.range →
      L (A + D) = L A + L D) →
    (∀ (c : ℂ) (A : H →L[ℂ] K), FiniteDimensional ℂ A.range → L (c • A) = c * L A) →
    (∀ A : H →L[ℂ] K, FiniteDimensional ℂ A.range → ‖L A‖ ≤ C * schattenNormValue p A) →
    ∃ B : H →L[ℂ] K,
      (∀ (v : K) (u : H), L (rankOne ℂ v u) = inner ℂ (B u) v) ∧
      (∀ D : H →L[ℂ] K, (∀ (v : K) (u : H), L (rankOne ℂ v u) = inner ℂ (D u) v) → D = B) ∧
      (∀ A : H →L[ℂ] K, FiniteDimensional ℂ A.range → L A = idealTraceValue (B.adjoint.comp A)) ∧
      ‖B‖ ≤ C ∧
      ∀ E : Submodule ℂ H, [FiniteDimensional ℂ E] →
        ‖B.comp E.starProjection‖ ≤ C ∧
        ∀ q : ℝ, 1 ≤ q → 1 = 1 / p + 1 / q → schattenNormValue q (B.comp E.starProjection) ≤ C

def compactRepresenter : Prop :=
  ∀ {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : (H →L[ℂ] K) → ℂ) (C : ℝ), 0 ≤ C →
    (∀ A D : H →L[ℂ] K, FiniteDimensional ℂ A.range → FiniteDimensional ℂ D.range →
      L (A + D) = L A + L D) →
    (∀ (c : ℂ) (A : H →L[ℂ] K), FiniteDimensional ℂ A.range → L (c • A) = c * L A) →
    (∀ A : H →L[ℂ] K, FiniteDimensional ℂ A.range → ‖L A‖ ≤ C * ‖A‖) →
    ∃ B : H →L[ℂ] K,
      (∀ (v : K) (u : H), L (rankOne ℂ v u) = inner ℂ (B u) v) ∧
      (∀ D : H →L[ℂ] K, (∀ (v : K) (u : H), L (rankOne ℂ v u) = inner ℂ (D u) v) → D = B) ∧
      (∀ A : H →L[ℂ] K, FiniteDimensional ℂ A.range → L A = idealTraceValue (B.adjoint.comp A)) ∧
      ‖B‖ ≤ C ∧
      ∀ E : Submodule ℂ H, [FiniteDimensional ℂ E] →
        schattenNormValue 1 (B.comp E.starProjection) ≤ C

end FourVolumeAnalysis.AN09.Specs
