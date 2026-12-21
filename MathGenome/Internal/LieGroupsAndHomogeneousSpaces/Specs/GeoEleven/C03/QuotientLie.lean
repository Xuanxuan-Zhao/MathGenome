import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.Isotropy
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieFunctor
import Mathlib.Algebra.Lie.Quotient

open Function Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.QuotientLie

open _root_.GeoEleven

/-- Normality is exactly the condition for the coset projection to be a group
homomorphism for some group law on the space of cosets. -/
def cosetGroup_iff_normalType : Prop :=
  ∀ {G : Type*} [Group G] (H : Subgroup G),
    (∃ K : Group (G ⧸ H),
      letI := K
      ∃ f : G →* G ⧸ H, (f : G → G ⧸ H) = QuotientGroup.mk) ↔ H.Normal

/-- For the induced quotient group law, the operations are smooth in any
smooth homogeneous quotient structure. -/
def quotientLieGroupType : Prop :=
  ∀ {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (H : Subgroup G) [H.Normal]
    [T2Space (G ⧸ H)] [SecondCountableTopology (G ⧸ H)]
    [ChartedSpace F (G ⧸ H)] [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H)],
    SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) (QuotientGroup.mk : G → G ⧸ H) →
    LieGroup 𝓘(ℝ, F) ∞ (G ⧸ H)

/-- A closed normal subgroup and its smooth homogeneous quotient give a short
exact sequence of Lie algebras. The Lie quotient by the image ideal identifies
with the target through the differential of the quotient projection. -/
def exists_quotientLieExactSequenceType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (H : Subgroup G) [H.Normal], IsClosed (H : Set G) →
    T2Space (G ⧸ H) ∧ SecondCountableTopology (G ⧸ H) ∧
    ∃ A B : Submodule ℝ E,
      (A : Set E) = ClosedDirections.directionsValue H ∧ IsCompl A B ∧
      ∃ (c : ChartedSpace A H) (d : ChartedSpace B (G ⧸ H)),
        letI := c
        letI := d
        ∃ (mH : IsManifold 𝓘(ℝ, A) ∞ H) (mQ : IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H))
          (lH : LieGroup 𝓘(ℝ, A) ∞ H) (lQ : LieGroup 𝓘(ℝ, B) ∞ (G ⧸ H)),
          letI := mH
          letI := mQ
          letI := lH
          letI := lQ
          letI := TangentLie.tangentLieRingValue (E := E) (G := G)
          letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
          letI := TangentLie.tangentLieRingValue (E := A) (G := H)
          letI := TangentLie.tangentLieAlgebraValue (E := A) (G := H)
          letI := TangentLie.tangentLieRingValue (E := B) (G := G ⧸ H)
          letI := TangentLie.tangentLieAlgebraValue (E := B) (G := G ⧸ H)
          let g := GroupLieAlgebra 𝓘(ℝ, E) G
          let h := GroupLieAlgebra 𝓘(ℝ, A) H
          let q := GroupLieAlgebra 𝓘(ℝ, B) (G ⧸ H)
          SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, E) (H.subtype : H → G) ∧
          SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, B) (QuotientGroup.mk : G → G ⧸ H) ∧
          ∃ (i : h →ₗ⁅ℝ⁆ g) (p : g →ₗ⁅ℝ⁆ q),
            (∀ v, i v = LieGroups.groupHomDifferentialValue H.subtype v) ∧
            (∀ v, p v = LieGroups.groupHomDifferentialValue (QuotientGroup.mk' H) v) ∧
            Injective i ∧ LinearMap.range i.toLinearMap = p.ker.toSubmodule ∧ Surjective p ∧
            ∃ e : (g ⧸ p.ker) ≃ₗ⁅ℝ⁆ q,
              ∀ v : g, e (LieSubmodule.Quotient.mk (N := p.ker) v) = p v

end Specs.GeoEleven.QuotientLie
