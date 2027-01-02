import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Families

universe u v

namespace PC2D1.TOP01.Expected

def continuous_iff_compact_restrictions : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y],
    IsKSpace X → ∀ f : X → Y,
      Continuous f ↔ ∀ K : Set X, IsCompact K → Continuous (K.domRestrict f)

def isKSpace_of_locallyCompact : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [WeaklyLocallyCompactSpace X],
    IsKSpace X

def isKSpace_of_firstCountable : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [FirstCountableTopology X],
    IsKSpace X

end PC2D1.TOP01.Expected
