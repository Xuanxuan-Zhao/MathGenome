import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodies

open MeasureTheory Set
open scoped Pointwise

namespace A056.Geometry.GBMInteriorSpec

def bm_interior : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V],
    1 ≤ Module.finrank ℝ V →
    ∀ K L : ConvexBody V, (interior (K : Set V)).Nonempty →
    (interior (L : Set V)).Nonempty → ∀ s ∈ Icc (0 : ℝ) 1,
    let p := 1 / (Module.finrank ℝ V : ℝ)
    let lhs := (1-s) * volume.real (K : Set V) ^ p + s * volume.real (L : Set V) ^ p
    let rhs := volume.real (↑((1-s) • K + s • L) : Set V) ^ p
    lhs ≤ rhs ∧ (s ∈ Ioo (0 : ℝ) 1 →
      (lhs = rhs ↔ ∃ a : ℝ, 0 < a ∧ ∃ b : V,
        (L : Set V) = (fun x : V => a • x + b) '' (K : Set V)))

end A056.Geometry.GBMInteriorSpec
