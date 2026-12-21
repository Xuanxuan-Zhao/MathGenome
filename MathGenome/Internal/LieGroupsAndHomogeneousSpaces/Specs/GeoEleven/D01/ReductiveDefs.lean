import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ClosedSubgroup
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Projection

open scoped ContDiff Manifold

noncomputable section

set_option linter.checkUnivs false

namespace Specs.GeoEleven.ReductiveDefs

universe u v

variable {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]

local notation "𝔤" => GroupLieAlgebra 𝓘(ℝ, E) G

/-- The subspace of the ambient identity tangent algebra associated to a subgroup.
For a closed subgroup the exponential directions already form this subspace. -/
def subgroupLieSubmoduleValue (H : Subgroup G) : Submodule ℝ 𝔤 :=
  Submodule.span ℝ (ClosedDirections.directionsValue H)

def subgroupLieSubmoduleType.{u₁,v₁} :=
  ∀ {E : Type u₁} {G : Type v₁} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G],
    Subgroup G → Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)

/-- A reductive presentation of the space of left cosets of a closed subgroup. -/
structure ReductivePresentationData (H : Subgroup G) where
  isClosed : IsClosed (H : Set G)
  m : Submodule ℝ 𝔤
  isCompl : IsCompl (subgroupLieSubmoduleValue (E := E) H) m
  adjoint_mem : ∀ (h : H) (x : 𝔤), x ∈ m →
    (show 𝔤 from Adjoint.adjointLinearValue (E := E) (h : G) x) ∈ m

def ReductivePresentationType.{u₁,v₁} :=
  ∀ {E : Type u₁} {G : Type v₁} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G],
    Subgroup G → Type u₁

abbrev ReductivePresentationValue : ReductivePresentationType := @ReductivePresentationData

variable {H : Subgroup G}

/-- The projection to the subgroup Lie algebra along the reductive complement. -/
def projHValue (P : ReductivePresentationValue (E := E) H) :
    𝔤 →ₗ[ℝ] subgroupLieSubmoduleValue (E := E) H :=
  (subgroupLieSubmoduleValue (E := E) H).projectionOnto P.m P.isCompl

/-- The projection to the reductive complement along the subgroup Lie algebra. -/
def projMValue (P : ReductivePresentationValue (E := E) H) : 𝔤 →ₗ[ℝ] P.m :=
  P.m.projectionOnto (subgroupLieSubmoduleValue (E := E) H) P.isCompl.symm

/-- The subgroup component of the bracket of two vectors in the complement. -/
def bracketHValue (P : ReductivePresentationValue (E := E) H) (x y : P.m) :
    subgroupLieSubmoduleValue (E := E) H :=
  projHValue P ⁅(x : 𝔤), (y : 𝔤)⁆

/-- The complement component of the bracket of two vectors in the complement. -/
def bracketMValue (P : ReductivePresentationValue (E := E) H) (x y : P.m) : P.m :=
  projMValue P ⁅(x : 𝔤), (y : 𝔤)⁆

/-- Restriction of the adjoint action of a subgroup element to the complement. -/
def adjointOnComplementValue (P : ReductivePresentationValue (E := E) H) (h : H) :
    P.m →ₗ[ℝ] P.m :=
  let A : 𝔤 →ₗ[ℝ] 𝔤 := (Adjoint.adjointLinearValue (E := E) (h : G)).toLinearMap
  (A.comp P.m.subtype).codRestrict P.m fun x => P.adjoint_mem h x x.property

/-- Positive definite symmetric bilinear forms fixed by the full subgroup. -/
def IsInvariantInnerProductValue (P : ReductivePresentationValue (E := E) H)
    (B : LinearMap.BilinForm ℝ P.m) : Prop :=
  B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧
    ∀ (h : H) (x y : P.m),
      B (adjointOnComplementValue P h x) (adjointOnComplementValue P h y) = B x y

/-- A naturally reductive inner product makes every projected bracket operator skew-adjoint. -/
def IsNaturallyReductiveValue (P : ReductivePresentationValue (E := E) H)
    (B : LinearMap.BilinForm ℝ P.m) : Prop :=
  IsInvariantInnerProductValue P B ∧
    ∀ x y z : P.m, B (bracketMValue P x y) z + B y (bracketMValue P x z) = 0

def projHType.{u₁,v₁} :=
  ∀ {E : Type u₁} {G : Type v₁} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {H : Subgroup G} (_P : ReductivePresentationValue (E := E) H),
    GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ] subgroupLieSubmoduleValue (E := E) H

def projMType.{u₁,v₁} :=
  ∀ {E : Type u₁} {G : Type v₁} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {H : Subgroup G} (P : ReductivePresentationValue (E := E) H),
    GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ] P.m

def bracketHType.{u₁,v₁} :=
  ∀ {E : Type u₁} {G : Type v₁} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {H : Subgroup G} (P : ReductivePresentationValue (E := E) H),
    P.m → P.m → subgroupLieSubmoduleValue (E := E) H

def bracketMType.{u₁,v₁} :=
  ∀ {E : Type u₁} {G : Type v₁} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {H : Subgroup G} (P : ReductivePresentationValue (E := E) H),
    P.m → P.m → P.m

def adjointOnComplementType.{u₁,v₁} :=
  ∀ {E : Type u₁} {G : Type v₁} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {H : Subgroup G} (P : ReductivePresentationValue (E := E) H),
    H → P.m →ₗ[ℝ] P.m

def IsInvariantInnerProductType.{u₁,v₁} :=
  ∀ {E : Type u₁} {G : Type v₁} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {H : Subgroup G} (P : ReductivePresentationValue (E := E) H),
    LinearMap.BilinForm ℝ P.m → Prop

def IsNaturallyReductiveType.{u₁,v₁} :=
  ∀ {E : Type u₁} {G : Type v₁} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {H : Subgroup G} (P : ReductivePresentationValue (E := E) H),
    LinearMap.BilinForm ℝ P.m → Prop

/-- The chosen subspace agrees with the embedded subgroup's tangent algebra as
characterized by the closed subgroup theorem. -/
def subgroupLieSubmodule_eq_directionsType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (H : Subgroup G), IsClosed (H : Set G) →
    (subgroupLieSubmoduleValue (E := E) H : Set (GroupLieAlgebra 𝓘(ℝ, E) G)) =
      ClosedDirections.directionsValue H

/-- The subgroup Lie algebra is invariant under the adjoint action of the full subgroup. -/
def subgroupLieSubmodule_adjoint_memType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (H : Subgroup G), IsClosed (H : Set G) →
    ∀ (h : H) (x : GroupLieAlgebra 𝓘(ℝ, E) G), x ∈ subgroupLieSubmoduleValue (E := E) H →
      (show GroupLieAlgebra 𝓘(ℝ, E) G from Adjoint.adjointLinearValue (E := E) (h : G) x) ∈
        subgroupLieSubmoduleValue (E := E) H

end Specs.GeoEleven.ReductiveDefs
