import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodies

noncomputable section
universe u
namespace A056.Geometry

/-- Full dimension in the ambient Euclidean space. -/
def IsFullPolytope {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (P : Set V) : Prop :=
  IsPolytope P ∧ (interior P).Nonempty

/-- Vertex normal cones and all their faces, including the cones themselves and the empty face. -/
def normalFan {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (P : Set V) : Set (Set V) :=
  {C | ∃ x ∈ P.extremePoints ℝ, IsFace (normalCone P x) C}

/-- Count distinct incident facets, independently of any row presentation. -/
def IsSimplePolytope {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (P : Set V) : Prop :=
  IsFullPolytope P ∧ ∀ x ∈ P.extremePoints ℝ,
    {F : Set V | IsFacet P F ∧ x ∈ F}.encard = Module.finrank ℝ V

/-- Equality of the fans as collections of cones. -/
def SameNormalFan {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (P Q : Set V) : Prop :=
  normalFan P = normalFan Q

/-- The reference polytope K supplies the outer unit normals indexing its fan. -/
def unitFacetNormals {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K : ConvexBody V) : Set V :=
  {u | ‖u‖ = 1 ∧ IsFacet (K : Set V) (supportFace K u)}

/-- Evaluate the support function of L at the fixed directions of K. -/
def supportCoordinates {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K L : ConvexBody V) : ↥(unitFacetNormals K) → ℝ :=
  fun i => bodySupport L i.val

/-- Support vectors realized by full polytopes with the fan of K. -/
def actualSupportVectors {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K : ConvexBody V) : Set (↥(unitFacetNormals K) → ℝ) :=
  {p | IsFullPolytope (K : Set V) ∧ ∃ L : ConvexBody V,
    IsFullPolytope (L : Set V) ∧ SameNormalFan (K : Set V) (L : Set V) ∧
    p = supportCoordinates K L}

/-- Two facets of a full polytope meet along a nonempty face of codimension two. -/
def RidgeAdjacent {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K : ConvexBody V) (i j : ↥(unitFacetNormals K)) : Prop :=
  let R := supportFace K i.val ∩ supportFace K j.val
  R.Nonempty ∧ affineDim R + 2 = Module.finrank ℝ V

namespace GFanDataSpec

def IsFullPolytopeType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (_P : Set V), Prop
def IsFullPolytopeValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (P : Set V) : Prop :=
  IsPolytope P ∧ (interior P).Nonempty

def normalFanType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (_P : Set V), Set (Set V)
def normalFanValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (P : Set V) : Set (Set V) :=
  {C | ∃ x ∈ P.extremePoints ℝ, IsFace (normalCone P x) C}

def IsSimplePolytopeType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (_P : Set V), Prop
def IsSimplePolytopeValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (P : Set V) : Prop :=
  IsFullPolytope P ∧ ∀ x ∈ P.extremePoints ℝ,
    {F : Set V | IsFacet P F ∧ x ∈ F}.encard = Module.finrank ℝ V

def SameNormalFanType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (_P _Q : Set V), Prop
def SameNormalFanValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (P Q : Set V) : Prop :=
  normalFan P = normalFan Q

def unitFacetNormalsType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (_K : ConvexBody V), Set V
def unitFacetNormalsValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K : ConvexBody V) : Set V :=
  {u | ‖u‖ = 1 ∧ IsFacet (K : Set V) (supportFace K u)}

def supportCoordinatesType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K _L : ConvexBody V), ↥(unitFacetNormals K) → ℝ
def supportCoordinatesValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K L : ConvexBody V) : ↥(unitFacetNormals K) → ℝ :=
  fun i => bodySupport L i.val

def actualSupportVectorsType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K : ConvexBody V), Set (↥(unitFacetNormals K) → ℝ)
def actualSupportVectorsValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K : ConvexBody V) : Set (↥(unitFacetNormals K) → ℝ) :=
  {p | IsFullPolytope (K : Set V) ∧ ∃ L : ConvexBody V,
    IsFullPolytope (L : Set V) ∧ SameNormalFan (K : Set V) (L : Set V) ∧
    p = supportCoordinates K L}

def RidgeAdjacentType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K : ConvexBody V) (_i _j : ↥(unitFacetNormals K)), Prop
def RidgeAdjacentValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K : ConvexBody V) (i j : ↥(unitFacetNormals K)) : Prop :=
  let R := supportFace K i.val ∩ supportFace K j.val
  R.Nonempty ∧ affineDim R + 2 = Module.finrank ℝ V

end GFanDataSpec
end A056.Geometry
