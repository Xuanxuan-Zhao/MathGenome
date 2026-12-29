import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMixedMeasure

namespace A056.Geometry.GAreaUniquenessSpec

def areaMeasure_eq_iff_translate : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {m : ℕ}, Module.finrank ℝ V = m + 1 → 1 ≤ m →
    ∀ (K L : ConvexBody V), (interior (K : Set V)).Nonempty →
      (interior (L : Set V)).Nonempty →
      (mixedAreaMeasure (fun _ : Fin m => K) = mixedAreaMeasure (fun _ : Fin m => L) ↔
        ∃ b : V, (L : Set V) = (fun x => x + b) '' (K : Set V))

end A056.Geometry.GAreaUniquenessSpec
