import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.Isotropy

open Function GeoEleven
open scoped ContDiff Manifold

namespace Specs.JointExpansions.AN16

universe u v

/-- A smooth quotient with its tangent identification at the base coset.
The Lie algebra of L is recorded through its one-parameter subgroups. -/
structure CosetModel (E : Type u) {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] (L : Subgroup G) where
  hausdorff : T2Space (G ⧸ L)
  countable : SecondCountableTopology (G ⧸ L)
  algebra : Submodule ℝ E
  model : Submodule ℝ E
  directions : (algebra : Set E) = Specs.GeoEleven.ClosedDirections.directionsValue (E := E) L
  complement : IsCompl algebra model
  charts : ChartedSpace model (G ⧸ L)
  manifold : letI := charts
             IsManifold 𝓘(ℝ, model) ∞ (G ⧸ L)
  projection : letI := charts
               SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, model) (QuotientGroup.mk : G → G ⧸ L)
  tangent : letI := charts
            (E ⧸ algebra) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, model) ((1 : G) : G ⧸ L)
  tangent_mk : letI := charts
               ∀ v : E, tangent (algebra.mkQ v) =
                 mfderiv 𝓘(ℝ, E) 𝓘(ℝ, model) (QuotientGroup.mk : G → G ⧸ L) (1 : G) v

/-- Under the indicated tangent identifications the differential sends
the class of v modulo Lie(L) to its class modulo Lie(H). -/
def CosetProjection {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] {L H : Subgroup G}
    (Z : CosetModel E L) (X : CosetModel E H) (h : L ≤ H) : Prop :=
  letI := Z.charts
  letI := X.charts
  let p := Subgroup.quotientMapOfLE h
  Surjective p ∧ SmoothSubmersion 𝓘(ℝ, Z.model) 𝓘(ℝ, X.model) p ∧
    ∀ v : E, mfderiv 𝓘(ℝ, Z.model) 𝓘(ℝ, X.model) p ((1 : G) : G ⧸ L)
      (Z.tangent (Z.algebra.mkQ v)) = X.tangent (X.algebra.mkQ v)

def cosetGeometry : Prop :=
  ∀ {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [CompactSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (H K : Subgroup G),
    IsClosed (H : Set G) → IsClosed (K : Set G) →
    SecondCountableTopology G ∧
    ∃ (X : CosetModel E H) (Y : CosetModel E K) (Z : CosetModel E (H ⊓ K)),
      CosetProjection Z X inf_le_left ∧ CosetProjection Z Y inf_le_right

end Specs.JointExpansions.AN16
