import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanPolar
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedRootDefs
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! The restricted Weyl quotient and its actions in GEO-11, D01.11. -/

noncomputable section

namespace Specs.GeoEleven.D01.RestrictedWeyl

open scoped Pointwise
set_option backward.isDefEq.respectTransparency false

section Actions

variable {K L : Type*} [Group K] [AddCommGroup L] [Module ℝ L]
    (ρ : K →* (L ≃ₗ[ℝ] L)) (a : Submodule ℝ L)

/-- The setwise stabilizer of the subspace under the action of the compact factor. -/
def normalizerValue : Subgroup K :=
  (MulAction.stabilizer (L ≃ₗ[ℝ] L) a).comap ρ

def memNormalizerStatement : Prop :=
  ∀ k : K, k ∈ normalizerValue ρ a ↔ a.map (ρ k).toLinearMap = a

/-- Restriction of a normalizing element to the subspace. -/
def restrictionValue : normalizerValue ρ a →* (a ≃ₗ[ℝ] a) where
  toFun k := (ρ k).ofSubmodules a a (show a.map (ρ k).toLinearMap = a from k.property)
  map_one' := by
    ext x
    change (ρ 1) (x : L) = (x : L)
    rw [map_one]
    rfl
  map_mul' k l := by
    ext x
    change (ρ ((k : K) * (l : K))) (x : L) = ρ k (ρ l (x : L))
    rw [map_mul]
    rfl

def restrictionApplyStatement : Prop :=
  ∀ (k : normalizerValue ρ a) (x : a),
    ((restrictionValue ρ a k x : a) : L) = ρ k (x : L)

/-- The pointwise stabilizer as a normal subgroup of the normalizer. -/
abbrev centralizerInNormalizerValue : Subgroup (normalizerValue ρ a) :=
  (restrictionValue ρ a).ker

/-- The same pointwise stabilizer as a subgroup of the compact factor. -/
def centralizerValue : Subgroup K :=
  (centralizerInNormalizerValue ρ a).map (normalizerValue ρ a).subtype

def memCentralizerStatement : Prop :=
  ∀ k : K, k ∈ centralizerValue ρ a ↔ ∀ x : a, ρ k (x : L) = (x : L)

def memCentralizerInNormalizerStatement : Prop :=
  ∀ k : normalizerValue ρ a,
    k ∈ centralizerInNormalizerValue ρ a ↔ ∀ x : a, ρ k (x : L) = (x : L)

/-- The restricted Weyl group, the quotient of the normalizer by the pointwise stabilizer. -/
abbrev WeylGroupValue : Type _ :=
  (normalizerValue ρ a) ⧸ (centralizerInNormalizerValue ρ a)

/-- The Weyl group action on the subspace induced by restriction. -/
def actionValue : WeylGroupValue ρ a →* (a ≃ₗ[ℝ] a) :=
  QuotientGroup.kerLift (restrictionValue ρ a)

def actionMkStatement : Prop :=
  ∀ k : normalizerValue ρ a,
    actionValue ρ a (QuotientGroup.mk k) = restrictionValue ρ a k

/-- The contragredient Weyl action on linear forms, by precomposition with the inverse. -/
def dualActionValue : WeylGroupValue ρ a →* ((a →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (a →ₗ[ℝ] ℝ)) where
  toFun w := (actionValue ρ a w).symm.dualMap
  map_one' := by
    ext χ x
    rw [map_one]
    rfl
  map_mul' w v := by
    ext χ x
    change χ ((actionValue ρ a (w * v)).symm x) =
      χ ((actionValue ρ a v).symm ((actionValue ρ a w).symm x))
    rw [map_mul]
    rfl

def dualActionApplyStatement : Prop :=
  ∀ (w : WeylGroupValue ρ a) (χ : a →ₗ[ℝ] ℝ) (x : a),
    dualActionValue ρ a w χ x = χ (actionValue ρ a w⁻¹ x)

end Actions

/-- The set of distinct kernels of the nonzero restricted roots. -/
def hyperplanesValue {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (a : Submodule ℝ L) : Set (Submodule ℝ a) :=
  LinearMap.ker '' RestrictedRootDefs.restrictedRootsValue L a

section Cartan

open AutomorphismLie CartanData AdjointPolar

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete

variable {G L : Type*} [Group G] [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : Data L) (A : G →* identityComponentValue L)

/-- The compact factor of the Cartan decomposition for the adjoint map A. -/
def cartanSubgroupValue : Subgroup G :=
  (compactSubgroupValue d).comap ((identityComponentValue L).subtype.comp A)

/-- The underlying linear representation of the compact factor on the Lie algebra. -/
def cartanActionValue : cartanSubgroupValue d A →* (L ≃ₗ[ℝ] L) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ L).toMonoidHom.comp
    ((Units.map (ContinuousLinearMap.toLinearMapRingHom (R₁ := ℝ) (M₁ := L)).toMonoidHom).comp
      (((identityComponentValue L).subtype.comp A).comp (cartanSubgroupValue d A).subtype))

def cartanActionApplyStatement : Prop :=
  ∀ (k : cartanSubgroupValue d A) (x : L), cartanActionValue d A k x = (A k.val).val.val x

end Cartan

set_option linter.checkUnivs false in
abbrev NormalizerType := type_of% @normalizerValue
set_option linter.checkUnivs false in
abbrev RestrictionType := type_of% @restrictionValue
set_option linter.checkUnivs false in
abbrev CentralizerInNormalizerType := type_of% @centralizerInNormalizerValue
set_option linter.checkUnivs false in
abbrev CentralizerType := type_of% @centralizerValue
set_option linter.checkUnivs false in
abbrev WeylGroupType := type_of% @WeylGroupValue
set_option linter.checkUnivs false in
abbrev ActionType := type_of% @actionValue
set_option linter.checkUnivs false in
abbrev DualActionType := type_of% @dualActionValue
abbrev HyperplanesType := type_of% @hyperplanesValue
set_option linter.checkUnivs false in
abbrev CartanSubgroupType := type_of% @cartanSubgroupValue
set_option linter.checkUnivs false in
abbrev CartanActionType := type_of% @cartanActionValue

def memNormalizerType : Prop :=
  ∀ {K L : Type*} [Group K] [AddCommGroup L] [Module ℝ L]
    (ρ : K →* (L ≃ₗ[ℝ] L)) (a : Submodule ℝ L), memNormalizerStatement ρ a

def restrictionApplyType : Prop :=
  ∀ {K L : Type*} [Group K] [AddCommGroup L] [Module ℝ L]
    (ρ : K →* (L ≃ₗ[ℝ] L)) (a : Submodule ℝ L), restrictionApplyStatement ρ a

def memCentralizerType : Prop :=
  ∀ {K L : Type*} [Group K] [AddCommGroup L] [Module ℝ L]
    (ρ : K →* (L ≃ₗ[ℝ] L)) (a : Submodule ℝ L), memCentralizerStatement ρ a

def memCentralizerInNormalizerType : Prop :=
  ∀ {K L : Type*} [Group K] [AddCommGroup L] [Module ℝ L]
    (ρ : K →* (L ≃ₗ[ℝ] L)) (a : Submodule ℝ L), memCentralizerInNormalizerStatement ρ a

def actionMkType : Prop :=
  ∀ {K L : Type*} [Group K] [AddCommGroup L] [Module ℝ L]
    (ρ : K →* (L ≃ₗ[ℝ] L)) (a : Submodule ℝ L), actionMkStatement ρ a

def dualActionApplyType : Prop :=
  ∀ {K L : Type*} [Group K] [AddCommGroup L] [Module ℝ L]
    (ρ : K →* (L ≃ₗ[ℝ] L)) (a : Submodule ℝ L), dualActionApplyStatement ρ a

def cartanActionApplyType : Prop :=
  ∀ {G L : Type*} [Group G] [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : CartanData.Data L) (A : G →* AutomorphismLie.identityComponentValue L),
      cartanActionApplyStatement d A

end Specs.GeoEleven.D01.RestrictedWeyl
