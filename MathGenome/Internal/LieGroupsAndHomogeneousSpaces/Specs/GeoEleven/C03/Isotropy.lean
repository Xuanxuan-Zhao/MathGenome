import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.HomogeneousSpace
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.SmoothActions
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Adjoint
import Mathlib.LinearAlgebra.Quotient.Basic

open Function Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.Isotropy
open _root_.GeoEleven

/-- The canonical left action on the space of cosets is jointly smooth for
any smooth quotient structure making the projection a submersion. -/
def cosetAction_smoothType : Prop :=
  ∀ {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (H : Subgroup G)
    [T2Space (G ⧸ H)] [SecondCountableTopology (G ⧸ H)]
    [ChartedSpace F (G ⧸ H)] [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H)],
    SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) (QuotientGroup.mk : G → G ⧸ H) →
    SmoothActions.SmoothLeftActionValue (E := E) (G := G) (M := G ⧸ H) 𝓘(ℝ, F)

/-- The identity differential is onto with kernel the exponential tangent
directions of the subgroup. Its induced quotient equivalence identifies the
quotient adjoint representation with the derivative of the left action. -/
def exists_cosetIsotropyType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (H : Subgroup G), IsClosed (H : Set G) →
    T2Space (G ⧸ H) ∧ SecondCountableTopology (G ⧸ H) ∧
      ∃ A B : Submodule ℝ E,
        (A : Set E) = ClosedDirections.directionsValue H ∧ IsCompl A B ∧
        ∃ c : ChartedSpace B (G ⧸ H),
          letI := c
          IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H) ∧
          Surjective (QuotientGroup.mk : G → G ⧸ H) ∧
          SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, B) (QuotientGroup.mk : G → G ⧸ H) ∧
          SmoothActions.SmoothLeftActionValue (E := E) (G := G) (M := G ⧸ H) 𝓘(ℝ, B) ∧
          let o : G ⧸ H := QuotientGroup.mk (1 : G)
          let D : E →ₗ[ℝ] TangentSpace 𝓘(ℝ, B) o :=
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, B) (QuotientGroup.mk : G → G ⧸ H) (1 : G)).toLinearMap
          Surjective D ∧ LinearMap.ker D = A ∧
          ∃ (e : (E ⧸ A) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, B) o)
            (ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A))),
            (∀ v : E, e (A.mkQ v) = D v) ∧
            (∀ (h : H) (v : E),
              ρ h (A.mkQ v) = A.mkQ (Adjoint.adjointLinearValue (h : G) v)) ∧
            ∀ (h : H) (w : E ⧸ A),
              e (ρ h w) =
                mfderiv 𝓘(ℝ, B) 𝓘(ℝ, B) (fun y : G ⧸ H => (h : G) • y) o (e w)

/-- The full smooth quotient result. The structure in the existence clause
satisfies the hypotheses of the uniqueness, local section, and descent clauses,
all for the same quotient projection. -/
def smoothHomogeneousQuotientType.{u, v, w, x, y} : Prop :=
  exists_cosetIsotropyType.{u, v} ∧
    HomogeneousSpace.cosetSmoothStructureUniqueType.{u, v, w, x} ∧
    HomogeneousSpace.cosetLocalSectionType.{u, v, w} ∧
    HomogeneousSpace.cosetDescendType.{u, v, w, x, y}

end Specs.GeoEleven.Isotropy
