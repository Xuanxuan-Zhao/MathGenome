import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GValuationData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData

namespace A056.Geometry.GDissectionSpec

def additive : Prop :=
  ∀ {n : ℕ} {φ : Set (E n) → ℝ}, IsSimpleValuation φ →
    ∀ {P : Set (E n)}, IsPolytope P →
    ∀ {ι : Type} [Fintype ι] (Q : ι → Set (E n)),
      (∀ i, IsPolytope (Q i)) →
      (⋃ i, Q i) = P →
      Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))) →
      φ P = ∑ i, φ (Q i)

end A056.Geometry.GDissectionSpec
