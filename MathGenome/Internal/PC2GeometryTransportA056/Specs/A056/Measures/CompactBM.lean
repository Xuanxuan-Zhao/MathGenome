import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData

open MeasureTheory Set
open scoped Pointwise
namespace A056.CompactBM

def inequalitySpec : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ K L : Set (E d), IsCompact K → IsCompact L →
    K.Nonempty → L.Nonempty → ∀ t ∈ Icc (0 : ℝ) 1,
    (1-t) * volume.real K ^ (1 / (d : ℝ)) + t * volume.real L ^ (1 / (d : ℝ)) ≤
      volume.real ((1-t) • K + t • L) ^ (1 / (d : ℝ))

end A056.CompactBM
