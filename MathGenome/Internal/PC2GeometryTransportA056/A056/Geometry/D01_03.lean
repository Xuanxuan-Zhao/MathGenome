import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.D01_03
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GAreaUniqueness
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_08

open MeasureTheory
namespace A056.Geometry

theorem minkowskiUniqueness : D01_03Spec.minkowskiUniqueness := by
  intro m hm K L hK hL
  exact areaMeasure_eq_iff_translate finrank_euclideanSpace_fin hm K L hK hL

theorem minkowskiCharacterization : D01_03Spec.minkowskiCharacterization := by
  intro m hm μ hfin hμ realizes
  have hex := (minkowskiExistence hm μ hμ).1
  constructor
  · rintro ⟨K, hK, _⟩
    exact hex.mp ⟨K, hK⟩
  · intro h
    obtain ⟨K, hK⟩ := hex.mpr h
    refine ⟨K, hK, ?_⟩
    intro L hL
    exact (minkowskiUniqueness hm K L hK.1 hL.1).mp
      (FiniteMeasure.toMeasure_injective (hK.2.trans hL.2.symm))

end A056.Geometry
