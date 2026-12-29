import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFacets
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolytopeHull
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C04_01

open scoped RealInnerProductSpace Pointwise
universe u v
namespace A056.Geometry

def facetNormals {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (K : ConvexBody V) : Set V :=
  {w | ‖w‖ = 1 ∧ IsFacet (K : Set V) (supportFace K w)}

namespace GSumFacetsSpec

def normalsType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V],
  ConvexBody V → Set V

def normalsValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (K : ConvexBody V) : Set V :=
  {w | ‖w‖ = 1 ∧ IsFacet (K : Set V) (supportFace K w)}

def weighted : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type v} [Fintype ι] [Nonempty ι] (P : ι → ConvexBody V),
    (∀ i, IsPolytope (P i : Set V)) →
    (interior ((∑ i, P i : ConvexBody V) : Set V)).Nonempty →
    ∀ t : ι → ℝ, (∀ i, 0 < t i) →
    (∀ w : V, supportFace (∑ i, t i • P i) w = ∑ i, t i • supportFace (P i) w ∧
      affineDirection (supportFace (∑ i, t i • P i) w) =
        ⨆ i, affineDirection (supportFace (P i) w)) ∧
    facetNormals (∑ i, t i • P i) = facetNormals (∑ i, P i) ∧
    (facetNormals (∑ i, P i)).Finite

def pair : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (P Q : ConvexBody V), IsPolytope (P : Set V) → IsPolytope (Q : Set V) →
    (interior (P : Set V)).Nonempty →
    (facetNormals (P + Q)).Finite ∧ facetNormals P ⊆ facetNormals (P + Q) ∧
    (∀ t : ℝ, 0 < t → facetNormals (P + t • Q) = facetNormals (P + Q)) ∧
    ∀ t : ℝ, 0 ≤ t → ((P + t • Q : ConvexBody V) : Set V) =
      {x | ∀ w ∈ facetNormals (P + Q), ⟪x, w⟫ ≤ bodySupport P w + t * bodySupport Q w}

end GSumFacetsSpec
end A056.Geometry
