import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMinima

noncomputable section
namespace A056.Geometry.GMinima

abbrev successiveMinimum {n : ℕ} (K : ConvexBody (E n)) (L : Submodule ℤ (E n))
    (i : Fin n) : ℝ :=
  A056.Geometry.successiveMinimum K L i

abbrev euclideanMinimum {n : ℕ} (L : Submodule ℤ (E n)) (i : Fin n) : ℝ :=
  A056.Geometry.euclideanMinimum L i

end A056.Geometry.GMinima
