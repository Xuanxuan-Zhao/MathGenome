import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFanData

noncomputable section
universe u
namespace A056.Geometry
namespace GFanData
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

abbrev IsFullPolytope (P : Set V) : Prop :=
  A056.Geometry.IsFullPolytope P

abbrev normalFan (P : Set V) : Set (Set V) :=
  A056.Geometry.normalFan P

abbrev IsSimplePolytope (P : Set V) : Prop :=
  A056.Geometry.IsSimplePolytope P

abbrev SameNormalFan (P Q : Set V) : Prop :=
  A056.Geometry.SameNormalFan P Q

abbrev unitFacetNormals (K : ConvexBody V) : Set V :=
  A056.Geometry.unitFacetNormals K

abbrev supportCoordinates (K L : ConvexBody V) : ↥(unitFacetNormals K) → ℝ :=
  A056.Geometry.supportCoordinates K L

abbrev actualSupportVectors (K : ConvexBody V) : Set (↥(unitFacetNormals K) → ℝ) :=
  A056.Geometry.actualSupportVectors K

abbrev RidgeAdjacent (K : ConvexBody V) (i j : ↥(unitFacetNormals K)) : Prop :=
  A056.Geometry.RidgeAdjacent K i j

end GFanData
end A056.Geometry
