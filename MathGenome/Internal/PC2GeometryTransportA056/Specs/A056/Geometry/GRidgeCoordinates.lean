import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFanData

noncomputable section
open scoped RealInnerProductSpace
universe u
namespace A056.Geometry.GRidgeCoordinatesSpec
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def simple_common : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K L : ConvexBody V), 2 ≤ Module.finrank ℝ V →
    IsSimplePolytope (K : Set V) → IsSimplePolytope (L : Set V) →
    SameNormalFan (K : Set V) (L : Set V) → ∀ i : unitFacetNormals K,
    IsSimplePolytope (translatedFace L i.val i.property.1) ∧
    SameNormalFan (translatedFace K i.val i.property.1) (translatedFace L i.val i.property.1)

def ridge_coordinates : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K : ConvexBody V), 2 ≤ Module.finrank ℝ V → IsSimplePolytope (K : Set V) →
    ∀ i : unitFacetNormals K,
    ∃ T : (↥(unitFacetNormals K) → ℝ) →ₗ[ℝ] ({j // RidgeAdjacent K i j} → ℝ),
    ∀ j : {j // RidgeAdjacent K i j},
    let c := ⟪i.val, j.val.val⟫
    let d := Real.sqrt (1 - c^2)
    0 < 1 - c^2 ∧ (∀ p, T p j = (p j.val - c * p i) / d) ∧
    ∃ w : (ℝ ∙ i.val)ᗮ, w.val = d⁻¹ • (j.val.val - c • i.val) ∧ ‖w‖ = 1 ∧
    ∀ L : ConvexBody V, IsFullPolytope (L : Set V) →
      SameNormalFan (K : Set V) (L : Set V) →
      let F := translatedFace L i.val i.property.1
      let t := T (supportCoordinates K L) j
      IsGreatest ((fun x => ⟪x, w⟫) '' F) t ∧
      IsFacet F {x ∈ F | ⟪x, w⟫ = t} ∧
      ∀ x ∈ F, ⟪x, w⟫ = t ↔
        x.val + bodySupport L i.val • i.val ∈ supportFace L j.val.val

end A056.Geometry.GRidgeCoordinatesSpec
