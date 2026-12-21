import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Fields
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieGroups

open scoped ContDiff Manifold

set_option linter.overlappingInstances false

namespace Specs.GeoEleven.LeftInvariant

set_option linter.checkUnivs false in
def IsLeftInvariantType : Type _ :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G],
    ((g : G) → TangentSpace 𝓘(ℝ, E) g) → Prop

/-- A field is preserved by the differential of every left translation. -/
def IsLeftInvariantValue : IsLeftInvariantType :=
  fun {E G} _ _ _ _ _ X =>
    ∀ g h : G, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (LieGroups.leftTranslationValue g) h (X h) =
      X (g * h)

/-- Extending an identity tangent vector by left translation is jointly smooth
in the vector and the group element. The identity tangent fiber is modeled on E. -/
def contMDiff_leftInvariantExtensionType : Prop :=
  ∀ {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    let I := 𝓘(ℝ, E)
    ContMDiff (I.prod I) I.tangent ∞ (fun p : E × G =>
      (⟨p.2, mfderiv I I (LieGroups.leftTranslationValue p.2) (1 : G) p.1⟩ :
        TangentBundle I G))

/-- For each vector at the identity, its extension is a smooth invariant field. -/
def leftInvariantExtensionType : Prop :=
  ∀ {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (v : TangentSpace 𝓘(ℝ, E) (1 : G)),
    let I := 𝓘(ℝ, E)
    let X : (g : G) → TangentSpace I g :=
      fun g => mfderiv I I (LieGroups.leftTranslationValue g) (1 : G) v
    Fields.SmoothFieldValue I X ∧ IsLeftInvariantValue X

/-- The smooth left-invariant fields form a real subspace of the space of fields.
Evaluation at the identity gives the stated linear equivalence and inverse. -/
def leftInvariantCorrespondenceType : Prop :=
  ∀ {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    let I := 𝓘(ℝ, E)
    ∃ S : Submodule ℝ ((g : G) → TangentSpace I g),
      (∀ X : (g : G) → TangentSpace I g, X ∈ S ↔
        Fields.SmoothFieldValue I X ∧ IsLeftInvariantValue X) ∧
      ∃ e : S ≃ₗ[ℝ] TangentSpace I (1 : G),
        (∀ X : S, e X = X.val 1) ∧
        (∀ (v : TangentSpace I (1 : G)) (g : G),
          (e.symm v).val g = mfderiv I I (LieGroups.leftTranslationValue g) (1 : G) v)

end Specs.GeoEleven.LeftInvariant
