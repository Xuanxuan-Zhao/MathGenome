import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G4_1
import Mathlib.Topology.Sequences

universe u v

namespace PC2D1.TOP01

theorem continuous_iff_compact_restrictions
    {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    (hX : IsKSpace X) (f : X → Y) :
    Continuous f ↔ ∀ K : Set X, IsCompact K → Continuous (K.domRestrict f) := by
  constructor
  · intro hf K _
    exact hf.comp continuous_subtype_val
  · intro h
    have : CompactlyCoherentSpace X := hX.2
    refine continuous_iff_isClosed.mpr fun B hB =>
      (CompactlyCoherentSpace.isClosed_iff (f ⁻¹' B)).mpr ?_
    intro K hK
    exact hB.preimage (h K hK)

theorem isKSpace_of_locallyCompact (X : Type u) [TopologicalSpace X] [T2Space X]
    [WeaklyLocallyCompactSpace X] : IsKSpace X :=
  ⟨inferInstance, CompactlyCoherentSpace.of_weaklyLocallyCompactSpace⟩

theorem isKSpace_of_firstCountable (X : Type u) [TopologicalSpace X] [T2Space X]
    [FirstCountableTopology X] : IsKSpace X :=
  ⟨inferInstance, CompactlyCoherentSpace.of_sequentialSpace⟩

end PC2D1.TOP01
