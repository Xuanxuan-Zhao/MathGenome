import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.UltraFilter
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Ultralimit

namespace Geo05.UltraDiagonalSpec

universe u

/-- The index `j : ℕ` represents the positive integer `j + 1`.
The tail of the coordinate bounds starting at this index is `2 * (1/2)^j`. -/
def existsUltraDiagonal : Prop :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    (ω : Ultrafilter ℕ), FreeUltrafilter ω →
    ∀ x : ℕ → UltraDataSpec.AdmissibleSequence X o,
      (∀ j : ℕ, UltraDataSpec.ultraDist ω (x j) (x (j + 1)) ≤ (1 / 2 : ℝ) ^ (j + 1)) →
      ∃ y : UltraDataSpec.AdmissibleSequence X o,
        (∀ i, dist (y.val i) ((x 0).val i) ≤ 2) ∧
        ∀ j : ℕ, UltraDataSpec.ultraDist ω y (x j) ≤ 2 * (1 / 2 : ℝ) ^ j

/-- The same tail estimate for a sequence of classes in the pointed ultralimit. -/
def existsUltralimitDiagonal : Prop :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    (ω : Ultrafilter ℕ), FreeUltrafilter ω →
    letI := UltralimitSpec.ultralimitMetricValue ω X o
    ∀ x : ℕ → UltralimitSpec.ultralimitValue ω X o,
      (∀ j : ℕ, dist (x j) (x (j + 1)) ≤ (1 / 2 : ℝ) ^ (j + 1)) →
      ∃ y : UltralimitSpec.ultralimitValue ω X o,
        ∀ j : ℕ, dist y (x j) ≤ 2 * (1 / 2 : ℝ) ^ j

end Geo05.UltraDiagonalSpec
