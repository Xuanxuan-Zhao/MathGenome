import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Adjoint
import Mathlib.Algebra.Lie.OfAssociative

open scoped ContDiff Manifold

namespace Specs.GeoEleven.InfinitesimalAdjoint
attribute [local instance 100] LieRing.ofAssociativeRing

def adType.{u,v} :=
  ∀ {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ, E) ∞ G],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    GroupLieAlgebra 𝓘(ℝ, E) G →ₗ⁅ℝ⁆ Module.End ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)

/-- The adjoint homomorphism of the tangent Lie algebra with values in its endomorphisms. -/
noncomputable def adValue : adType := by
  intro E G _ _ _ _ _ _ _
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  exact LieAlgebra.ad ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)

/-- In the open-submanifold coordinates on the units of the endomorphism algebra,
the differential of the adjoint homomorphism is the adjoint Lie algebra map. -/
def adjointDifferential_eq_adType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    let J := 𝓘(ℝ, E →L[ℝ] E)
    letI := FiniteDimensional.complete ℝ E
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ (A : G →* (E →L[ℝ] E)ˣ),
      (∀ g, (A g : E →L[ℝ] E) = Adjoint.adjointLinearValue g) →
      ∀ (X Y : GroupLieAlgebra 𝓘(ℝ, E) G),
        (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) J A (1 : G) X) Y =
          (show E from adValue (E := E) X Y)

end Specs.GeoEleven.InfinitesimalAdjoint
