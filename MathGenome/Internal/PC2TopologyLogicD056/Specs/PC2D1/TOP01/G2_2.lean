import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.DimTest
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G1_6

namespace PC2D1.TOP01.Expected
open Covers DimValue
universe u

def dimLE_iff_small_open_covers : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X] (n : ℕ),
    DimLE X n ↔ ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (V : Fin m → Set X),
        OpenCover V ∧ OrderLE V (n + 1) ∧ ∀ i, Metric.diam (V i) < ε

end PC2D1.TOP01.Expected
