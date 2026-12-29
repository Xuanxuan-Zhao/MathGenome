import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData

open MeasureTheory Set
open scoped Pointwise

namespace A056.Transport

def euclideanBrunnMinkowskiSpec : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ A B : Set (E d), A.Nonempty → B.Nonempty →
    IsCompact A → IsCompact B → ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) * volume.real A ^ (1 / (d : ℝ)) + t * volume.real B ^ (1 / (d : ℝ)) ≤
        volume.real ((1 - t) • A + t • B) ^ (1 / (d : ℝ))

end A056.Transport
