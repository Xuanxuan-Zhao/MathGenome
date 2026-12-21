import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.TangentFactorization
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.LocalInverse
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.TangentLie

open Set
open scoped ContDiff Manifold
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.LeafData
  SmoothManifolds.DistributionData SmoothManifolds.BundleOperationsData

set_option linter.overlappingInstances false

namespace GeoEleven.ActionLeaves

variable {E F G M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [TopologicalSpace M] [ChartedSpace F M]

local instance : ChartedSpace (E × F) (G × M) := prodChartedSpace E G F M

local notation "IG" => 𝓘(ℝ, E)
local notation "IM" => 𝓘(ℝ, F)
local notation "IP" => 𝓘(ℝ, E × F)
local notation "𝔤" => GroupLieAlgebra IG G

/-- The linear part of an infinitesimal action, taking values in tangent fields. -/
abbrev FieldMap :=
  𝔤 →ₗ[ℝ] ((x : M) → TangentSpace IM x)

/-- Smoothness and the homomorphism sign for an infinitesimal right action. -/
def IsInfinitesimalAction [IsManifold IM ∞ M] [LieRing 𝔤] (ρ : FieldMap (E := E) (F := F) (G := G) (M := M)) : Prop :=
  (∀ X, Specs.GeoEleven.Fields.SmoothFieldValue IM (ρ X)) ∧
    ∀ X Y, ρ ⁅X, Y⁆ = VectorField.mlieBracket IM (ρ X) (ρ Y)

/-- The product field determined by an identity tangent vector. -/
noncomputable def pairedField (ρ : FieldMap (E := E) (F := F) (G := G) (M := M)) (X : 𝔤)
    (p : G × M) : TangentSpace IP p :=
  (mulInvariantVectorField (I := IG) X p.1, ρ X p.2)

/-- Evaluation of the paired fields at a fixed point is linear. -/
noncomputable def pairedFieldAt (ρ : FieldMap (E := E) (F := F) (G := G) (M := M)) (p : G × M) :
    𝔤 →ₗ[ℝ] TangentSpace IP p :=
    { toFun := fun X => pairedField ρ X p
      map_add' := fun X Y => Prod.ext (congrFun (mulInvariantVectorField_add (I := IG) X Y) p.1)
        (congrFun (ρ.map_add X Y) p.2)
      map_smul' := by
        intro c X
        change pairedField ρ (c • X) p = c • pairedField ρ X p
        exact Prod.ext (congrFun (mulInvariantVectorField_smul (I := IG) c X) p.1)
          (congrFun (ρ.map_smul c X) p.2) }

/-- At each point the plane is the range of the linear map of paired fields. -/
noncomputable def plane (ρ : FieldMap (E := E) (F := F) (G := G) (M := M)) (p : G × M) :
    Submodule ℝ (TangentSpace IP p) :=
  LinearMap.range (pairedFieldAt ρ p)

end GeoEleven.ActionLeaves

namespace Specs.GeoEleven.ActionLeaves

open _root_.GeoEleven.ActionLeaves _root_.GeoEleven.FrobeniusLeaves

universe u v w z

section

variable {E : Type u} {F : Type v} {G : Type w} {M : Type z}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace F M]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] [IsManifold 𝓘(ℝ, F) ∞ M]

local instance : ChartedSpace (E × F) (G × M) := prodChartedSpace E G F M

local notation "IG" => 𝓘(ℝ, E)
local notation "IP" => 𝓘(ℝ, E × F)
local notation "𝔤" => GroupLieAlgebra IG G

local instance : IsManifold IP ∞ (G × M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod G M

/-- The paired fields of any basis form a smooth frame, and taking the bracket
of paired fields realizes the Lie bracket in the identity tangent algebra. -/
def frameBody : Prop :=
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  ∀ (ρ : FieldMap (E := E) (F := F) (G := G) (M := M)), IsInfinitesimalAction ρ →
    (∀ X, Fields.SmoothFieldValue IP (pairedField ρ X)) ∧
    (∀ X Y, VectorField.mlieBracket IP (pairedField ρ X) (pairedField ρ Y) =
      pairedField ρ ⁅X, Y⁆) ∧
    ∀ {k : ℕ} (b : Module.Basis (Fin k) ℝ 𝔤) (p : G × M),
      LinearIndependent ℝ (fun i => pairedField ρ (b i) p) ∧
        Submodule.span ℝ (range (fun i => pairedField ρ (b i) p)) = plane ρ p

/-- The paired planes have the Frobenius leaf structure induced by a realized
smooth involutive distribution. Projection is locally a diffeomorphism, and left
translation acts by intrinsic leaf diffeomorphisms. -/
def existsLeavesBody : Prop :=
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  ∀ (ρ : FieldMap (E := E) (F := F) (G := G) (M := M)), IsInfinitesimalAction ρ →
    ∀ {k : ℕ}, Module.Basis (Fin k) ℝ 𝔤 →
    ∃ (a : (E × F) ≃L[ℝ] Euclidean (Module.finrank ℝ (E × F)))
      (S : SmoothManifold (Module.finrank ℝ (E × F)) .euclidean (G × M))
      (C : CotangentBundle S) (D : SmoothDistribution C k)
      (K : ∀ p : G × M, TangentSpace IP p ≃ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S p)
      (A : Set (ModelChart (Module.finrank ℝ (E × F)) .euclidean (G × M))),
      _root_.GeoEleven.GenomeAtlas.Matches a S ∧
      (∀ p, _root_.GeoEleven.GenomeTangent.Evaluates p (K p)) ∧
      (∀ p, (D.fiber p).comap (K p).toLinearMap = plane ρ p) ∧
      IsInvolutive D ∧ IsCountableAdaptedAtlas D A ∧
      (∀ p, p ∈ leafSet A k p) ∧
      (∀ p q, leafSet A k p = leafSet A k q ∨ Disjoint (leafSet A k p) (leafSet A k q)) ∧
      ∃ L : ∀ p, Leaf (fun x => (D.fiber x).comap (K x).toLinearMap) A k p,
        (∀ p, letI := leafTopology A k p; letI := (L p).charts
          IsLocalDiffeomorph 𝓘(ℝ, Euclidean k) IG ∞
            (fun x : leafSet A k p => x.val.1)) ∧
        ∀ (g : G) (p : G × M),
          let q := (g * p.1, p.2)
          letI := leafTopology A k p
          letI := (L p).charts
          letI := leafTopology A k q
          letI := (L q).charts
          ∃ e : leafSet A k p ≃ₘ⟮𝓘(ℝ, Euclidean k), 𝓘(ℝ, Euclidean k)⟯ leafSet A k q,
            ∀ x, (e x).val = (g * x.val.1, x.val.2)

end

/-- Smoothness, bracket compatibility and the basis description of the paired planes. -/
def frameType : Prop :=
  ∀ {E : Type u} {F : Type v} {G : Type w} {M : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace F M]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] [IsManifold 𝓘(ℝ, F) ∞ M],
      frameBody (E := E) (F := F) (G := G) (M := M)

/-- Existence and properties of the maximal leaves of the paired distribution. -/
def existsLeavesType : Prop :=
  ∀ {E : Type u} {F : Type v} {G : Type w} {M : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace F M]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] [IsManifold 𝓘(ℝ, F) ∞ M],
      existsLeavesBody (E := E) (F := F) (G := G) (M := M)

end Specs.GeoEleven.ActionLeaves
