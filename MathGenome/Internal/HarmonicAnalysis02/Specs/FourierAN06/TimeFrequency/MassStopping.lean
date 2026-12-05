import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.Tiles

/-! The density part of Lemma 8.10 (AN06-C01-07). -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace Specs.FourierAN06.TimeFrequency

/-- The finite family is indexed by its tops, which can lie outside the original collection. -/
def MassStopping : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (P : Finset Tile) (F : Set ℝ) (N : ℝ → ℝ),
      MeasurableSet F → volume F < ∞ → Measurable N →
      ∀ δ : ℝ, 0 < δ →
        ∃ (tops : Finset Tile) (trees : Tile → Finset Tile),
          (∀ Q ∈ tops, trees Q ⊆ P ∧ IsTree (trees Q) Q) ∧
          density (P \ tops.biUnion trees) F N ≤ δ ∧
          (∑ Q ∈ tops, Q.length) ≤ C * (volume F).toReal / δ

end Specs.FourierAN06.TimeFrequency
