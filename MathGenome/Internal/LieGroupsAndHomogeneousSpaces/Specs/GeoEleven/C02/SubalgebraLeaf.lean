import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.TangentLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.TangentFactorization
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.Exponential

open scoped Manifold ContDiff
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.LeafData
open SmoothManifolds.BundleOperationsData SmoothManifolds.DistributionData
open SmoothManifolds.FrobeniusData

namespace Specs.GeoEleven.SubalgebraLeaf

universe u v

def planeType : Type _ :=
  ∀ {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G],
    Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) →
      (g : G) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) g)

/-- The translate of a subspace of the identity tangent space. -/
noncomputable def planeValue : planeType.{u,v} :=
  fun {E G} _ _ _ _ _ h g =>
    h.map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) (1 : G)).toLinearMap

/-- The involutive distribution of a Lie subalgebra has an intrinsic identity leaf.
Its carrier is a subgroup and its left translations are intrinsic diffeomorphisms.
The inclusion identifies the identity tangent image with the given subalgebra,
and each of its exponential curves lifts smoothly to the leaf. -/
def existsSubalgebraLeafType : Prop :=
  ∀ {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G],
    let I := 𝓘(ℝ, E)
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ h : LieSubalgebra ℝ (GroupLieAlgebra I G),
      let k := Module.finrank ℝ h
      ∃ (n : ℕ) (a : E ≃L[ℝ] Euclidean n) (S : SmoothManifold n .euclidean G)
        (_ : _root_.GeoEleven.GenomeAtlas.Matches a S)
        (C : CotangentBundle S) (D : SmoothDistribution C k)
        (K : ∀ g : G, TangentSpace I g ≃ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S g)
        (A : Set (ModelChart n .euclidean G)),
        IsInvolutive D ∧ IsCountableAdaptedAtlas D A ∧
        (∀ g, _root_.GeoEleven.GenomeTangent.Evaluates g (K g)) ∧
        (∀ g, (D.fiber g).comap (K g).toLinearMap = planeValue h.toSubmodule g) ∧
        ∃ (L : _root_.GeoEleven.FrobeniusLeaves.Leaf (planeValue h.toSubmodule) A k (1 : G))
          (H : Subgroup G) (h₁ : (1 : G) ∈ leafSet A k (1 : G)),
          (H : Set G) = leafSet A k (1 : G) ∧
          letI := leafTopology A k (1 : G)
          letI := L.charts
          let J := 𝓘(ℝ, Euclidean k)
          let e : leafSet A k (1 : G) := ⟨1, h₁⟩
          LinearMap.range (mfderiv J I (Subtype.val : leafSet A k (1 : G) → G) e).toLinearMap =
              h.toSubmodule ∧
          (∀ x : leafSet A k (1 : G),
            ∃ f : Diffeomorph J J (leafSet A k (1 : G)) (leafSet A k (1 : G)) ∞,
              ∀ y, (f y).val = x.val * y.val) ∧
          (∀ X : h, ∃ γ : ℝ → leafSet A k (1 : G),
            ContMDiff 𝓘(ℝ, ℝ) J ∞ γ ∧
            ∀ t : ℝ, (γ t).val = Exponential.expValue (t • (X : GroupLieAlgebra I G)))

end Specs.GeoEleven.SubalgebraLeaf
