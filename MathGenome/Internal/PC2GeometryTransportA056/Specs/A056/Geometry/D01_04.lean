import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolarization

namespace A056.Geometry.D01_04Spec

/-- Write the ambient dimension as m + 2 so the remaining list can be empty. -/
def alexandrovFenchel : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m : ℕ},
    Module.finrank ℝ V = m + 2 →
    ∀ (K L : ConvexBody V) (C : Fin m → ConvexBody V),
      mixedVolume (Fin.cons K (Fin.cons K C)) * mixedVolume (Fin.cons L (Fin.cons L C)) ≤
        mixedVolume (Fin.cons K (Fin.cons L C)) ^ 2

end A056.Geometry.D01_04Spec
