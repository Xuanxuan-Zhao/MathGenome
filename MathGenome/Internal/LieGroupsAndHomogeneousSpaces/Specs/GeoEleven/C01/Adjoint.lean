import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieFunctor

open scoped ContDiff Manifold

noncomputable section

namespace Specs.GeoEleven.Adjoint

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]

/-- The identity derivative of conjugation, in the tangent coordinates at the identity. -/
def adjointLinearValue (g : G) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (LieGroups.conjugationValue g) (1 : G)

def adjointLinearType.{u,v} :=
  ∀ {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G], G → E →L[ℝ] E

local instance modelComplete [FiniteDimensional ℝ E] : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

/-- The identity derivatives of conjugation underlie a smooth homomorphism
into the units of the endomorphism algebra, in the identity tangent coordinates. -/
def exists_adjointType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∃ A : G →* (E →L[ℝ] E)ˣ,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞ A ∧
        ∀ g, (A g : E →L[ℝ] E) = adjointLinearValue g

/-- Conjugation differentiates to a map preserving the tangent bracket. -/
def adjoint_preservesBracketType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    ∀ (g : G) (x y : GroupLieAlgebra 𝓘(ℝ, E) G),
      (show GroupLieAlgebra 𝓘(ℝ, E) G from adjointLinearValue (E := E) g (show E from (⁅x, y⁆ : GroupLieAlgebra 𝓘(ℝ, E) G))) =
        ⁅(show GroupLieAlgebra 𝓘(ℝ, E) G from adjointLinearValue (E := E) g (show E from x)),
          (show GroupLieAlgebra 𝓘(ℝ, E) G from adjointLinearValue (E := E) g (show E from y))⁆

/-- A smooth group homomorphism intertwines the adjoint actions via its identity derivative. -/
def adjoint_naturalType : Prop :=
  ∀ {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [Group H] [TopologicalSpace H] [ChartedSpace F H]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [IsManifold 𝓘(ℝ, F) ∞ H] [LieGroup 𝓘(ℝ, F) ∞ H],
    ∀ (f : G →* H), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
    ∀ g : G,
      (show E →L[ℝ] F from LieGroups.groupHomDifferentialValue (E := E) (F := F) f).comp (adjointLinearValue g) =
        (adjointLinearValue (E := F) (f g)).comp
          (show E →L[ℝ] F from LieGroups.groupHomDifferentialValue (E := E) (F := F) f)

/-- For the units of an algebra, the inclusion differential identifies the adjoint
action with algebraic conjugation. This applies to real and complex matrix algebras. -/
def adjoint_unitsType : Prop :=
  ∀ {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (g : Rˣ) (x : GroupLieAlgebra 𝓘(ℝ, R) Rˣ),
    let D := mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.val : Rˣ → R) (1 : Rˣ)
    (show R from D (adjointLinearValue (E := R) g (show R from x))) =
      (g : R) * (show R from D x) * (↑g⁻¹ : R)

/-- In particular this computes the ambient adjoint action for any embedded matrix
subgroup, using its smooth inclusion for f. -/
def adjoint_of_unitsHomType : Prop :=
  ∀ {E G R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (f : G →* Rˣ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, R) ∞ f →
    ∀ (g : G) (x : GroupLieAlgebra 𝓘(ℝ, E) G),
      let D := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) ((Units.val : Rˣ → R) ∘ f) (1 : G)
      (show R from D (adjointLinearValue (E := E) g (show E from x))) =
        (f g : Rˣ).val * (show R from D x) * (↑((f g)⁻¹) : R)

end Specs.GeoEleven.Adjoint
