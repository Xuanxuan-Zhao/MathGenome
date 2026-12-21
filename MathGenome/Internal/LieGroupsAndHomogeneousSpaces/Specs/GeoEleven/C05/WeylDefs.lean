import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieGroups
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.TorusDefs
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Topology.Algebra.Group.Quotient

open scoped ContDiff Manifold
open Topology Manifold

namespace Specs.GeoEleven.WeylDefs

variable {G : Type*} [Group G]

def WeylGroupType : Type _ := ∀ {G : Type*} [Group G], Subgroup G → Type _

/-- The denominator is the copy of the torus in the normalizer. -/
abbrev WeylGroupValue (T : Subgroup G) :=
  (Subgroup.normalizer (T : Set G)) ⧸ T.subgroupOf (Subgroup.normalizer (T : Set G))

def weylGroupMkType : Type _ :=
  ∀ {G : Type*} [Group G] (T : Subgroup G),
    Subgroup.normalizer (T : Set G) →* WeylGroupValue T

def weylGroupMkValue (T : Subgroup G) :
    Subgroup.normalizer (T : Set G) →* WeylGroupValue T :=
  QuotientGroup.mk' _

variable [TopologicalSpace G]

def normalizer_conj_trivialType : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] (T : Subgroup G),
    TorusDefs.IsTorusValue T →
    T.subgroupOf (Subgroup.normalizer (T : Set G)) ≤ T.normalizerMonoidHom.ker

private theorem torus_le_ker (T : Subgroup G) (hT : TorusDefs.IsTorusValue T) :
    T.subgroupOf (Subgroup.normalizer (T : Set G)) ≤ T.normalizerMonoidHom.ker := by
  intro g hg
  change T.normalizerMonoidHom g = 1
  ext t
  change (g : G) * (t : G) * (g : G)⁻¹ = (t : G)
  have h := congrArg Subtype.val (hT.2.2 (⟨g, hg⟩ : T) t)
  change (g : G) * (t : G) = (t : G) * (g : G) at h
  rw [h, mul_assoc, mul_inv_cancel, mul_one]

def weylTorusActionType : Type _ :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] {T : Subgroup G},
    TorusDefs.IsTorusValue T → WeylGroupValue T →* MulAut T

/-- Conjugation by normalizer representatives descends as group automorphisms. -/
def weylTorusActionValue {T : Subgroup G} (hT : TorusDefs.IsTorusValue T) :
    WeylGroupValue T →* MulAut T :=
  QuotientGroup.lift _ T.normalizerMonoidHom (torus_le_ker T hT)

def weylTorusAction_mkType : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] {T : Subgroup G}
    (hT : TorusDefs.IsTorusValue T) (g : Subgroup.normalizer (T : Set G)) (t : T),
    ((weylTorusActionValue hT (weylGroupMkValue T g) t : T) : G) =
      (g : G) * (t : G) * (g : G)⁻¹

def WeylOrbitQuotientType : Type _ :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] {T : Subgroup G},
    TorusDefs.IsTorusValue T → Type _

/-- The orbit space of the descended conjugation action, with Mathlib's quotient topology. -/
abbrev WeylOrbitQuotientValue {T : Subgroup G} (hT : TorusDefs.IsTorusValue T) :=
  letI : MulAction (WeylGroupValue T) T := MulAction.compHom T (weylTorusActionValue hT)
  MulAction.orbitRel.Quotient (WeylGroupValue T) T

def ConjugacyQuotientType : Type _ := ∀ (G : Type*) [Group G], Type _

/-- Conjugacy classes of the ambient group, with Mathlib's quotient topology. -/
abbrev ConjugacyQuotientValue (G : Type*) [Group G] :=
  MulAction.orbitRel.Quotient (ConjAct G) G

def weylOrbitProjectionType : Type _ :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] {T : Subgroup G}
    (hT : TorusDefs.IsTorusValue T), T → WeylOrbitQuotientValue hT

def weylOrbitProjectionValue {T : Subgroup G} (hT : TorusDefs.IsTorusValue T) :
    T → WeylOrbitQuotientValue hT :=
  letI : MulAction (WeylGroupValue T) T := MulAction.compHom T (weylTorusActionValue hT)
  Quotient.mk (MulAction.orbitRel (WeylGroupValue T) T)

def conjugacyProjectionType : Type _ :=
  ∀ {G : Type*} [Group G], G → ConjugacyQuotientValue G

def conjugacyProjectionValue {G : Type*} [Group G] : G → ConjugacyQuotientValue G :=
  Quotient.mk (MulAction.orbitRel (ConjAct G) G)

def weylOrbitProjection_isQuotientMapType : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] {T : Subgroup G}
    (hT : TorusDefs.IsTorusValue T), IsQuotientMap (weylOrbitProjectionValue hT)

def conjugacyProjection_isQuotientMapType : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G],
    IsQuotientMap (conjugacyProjectionValue (G := G))

section Tangent

variable {T : Subgroup G} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ChartedSpace F T]

local notation "LieT" => TangentSpace 𝓘(ℝ, F) (1 : T)

set_option linter.checkUnivs false in
def weylLieDifferentialType.{u,v} : Type _ :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] {T : Subgroup G} {F : Type v}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F T],
    TorusDefs.IsTorusValue T → WeylGroupValue T →
      TangentSpace 𝓘(ℝ, F) (1 : T) →L[ℝ] TangentSpace 𝓘(ℝ, F) (1 : T)

/-- Differentiate the descended torus automorphism at the identity. -/
noncomputable def weylLieDifferentialValue (hT : TorusDefs.IsTorusValue T)
    (w : WeylGroupValue T) : LieT →L[ℝ] LieT :=
  LieGroups.groupHomDifferentialValue (weylTorusActionValue hT w).toMonoidHom

end Tangent

/-- An embedded torus uses the subtype topology and its inclusion is a smooth immersion. -/
def weylTorusAction_smoothType : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] {T : Subgroup G}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F T]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G],
    IsImmersion 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (T.subtype : T → G) →
    ∀ (hT : TorusDefs.IsTorusValue T) (w : WeylGroupValue T),
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (weylTorusActionValue hT w : T → T)

def weylLieDifferential_actionType : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] {T : Subgroup G}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F T]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G],
    IsImmersion 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (T.subtype : T → G) →
    ∀ (hT : TorusDefs.IsTorusValue T),
      weylLieDifferentialValue (F := F) hT 1 = ContinuousLinearMap.id ℝ _ ∧
      ∀ w z : WeylGroupValue T,
        weylLieDifferentialValue (F := F) hT (w * z) =
          (weylLieDifferentialValue (F := F) hT w).comp
            (weylLieDifferentialValue (F := F) hT z)

end Specs.GeoEleven.WeylDefs
