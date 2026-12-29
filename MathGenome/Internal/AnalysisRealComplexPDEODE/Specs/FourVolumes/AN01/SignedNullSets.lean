import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.SignedData

open MeasureTheory Set
open scoped ENNReal Function

namespace Specs.FourVolumes.AN01

def signedNullSets_iffType : Prop :=
  ∀ (μ : SignedMeasure ℝ) (a b : ℝ), SupportedOnIccValue μ a b →
    ((∀ s : Set ℝ, s ⊆ Icc a b → MeasurableSet s → volume s = 0 → μ s = 0) ↔
      μ.totalVariation ≪ volume.restrict (Icc a b))

/-- Set functions on the completion, expressed using its measurable sets.
The representative identity includes agreement on every Borel set. -/
def signedCompletionType : Prop :=
  ∀ (μ : SignedMeasure ℝ) (a b : ℝ),
    let m := volume.restrict (Icc a b)
    μ.totalVariation ≪ m →
    ∃ (S : Set ℝ → ℝ) (V : Set ℝ → ℝ≥0∞),
      (∀ s t : Set ℝ, MeasurableSet t → s =ᵐ[m] t →
        S s = μ t ∧ V s = μ.totalVariation t) ∧
      (∀ s : Set ℝ, m s = 0 → S s = 0 ∧ V s = 0) ∧
      (∀ f : ℕ → Set ℝ, (∀ n, NullMeasurableSet (f n) m) →
        Pairwise (Disjoint on f) →
        HasSum (fun n => S (f n)) (S (⋃ n, f n)) ∧
        V (⋃ n, f n) = ∑' n, V (f n))

end Specs.FourVolumes.AN01
