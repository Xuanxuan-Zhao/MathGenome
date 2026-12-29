import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BoxQuantiles

open MeasureTheory Set
open scoped Pointwise
namespace A056.BoxBM
open BoxQuantiles

def IsBoxUnion {d : ℕ} (K : Set (E d)) : Prop :=
  ∃ B : Finset (Box d), K = ⋃ b ∈ B, b.base

def inequalitySpec : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ K L : Set (E d), IsBoxUnion K → IsBoxUnion L →
    K.Nonempty → L.Nonempty → ∀ t ∈ Icc (0 : ℝ) 1,
    (1-t) * volume.real K ^ (1 / (d : ℝ)) + t * volume.real L ^ (1 / (d : ℝ)) ≤
      volume.real ((1-t) • K + t • L) ^ (1 / (d : ℝ))

end A056.BoxBM
