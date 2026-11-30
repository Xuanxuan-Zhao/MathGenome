import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruence
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.GroupModuleSignatures
import Mathlib.GroupTheory.QuotientGroup.Defs

universe s u

namespace UniversalAlgebra

variable {G : Type u} [Group G]

/-- On a group, a multiplicative congruence is equivalent to compatibility with
multiplication, inversion, and the nullary unit. -/
private def groupCongruenceToCon (G : Type u) [Group G] :
    Congruence (groupAlgebra.{s, u} G) ≃o Con G where
  toFun θ :=
    { toSetoid := θ.toSetoid
      mul' := by
        intro a b c d hab hcd
        exact θ.compatible ⟨.mul⟩ (Fin.cons a (Fin.cons c Fin.elim0))
          (Fin.cons b (Fin.cons d Fin.elim0)) (Fin.forall_fin_two.mpr ⟨hab, hcd⟩) }
  invFun c :=
    { toSetoid := c.toSetoid
      compatible := by
        rintro ⟨op⟩ a b h
        cases op with
        | mul => exact c.mul (h (0 : Fin 2)) (h (1 : Fin 2))
        | inv => exact c.inv (h (0 : Fin 1))
        | one => exact c.refl 1 }
  left_inv θ := Congruence.toSetoid_injective rfl
  right_inv c := Con.ext fun _ _ => Iff.rfl
  map_rel_iff' := Iff.rfl

/-- Congruences in the group signature correspond in inclusion order to normal subgroups. -/
def groupCongruenceOrderIso (G : Type u) [Group G] :
    Congruence (groupAlgebra.{s, u} G) ≃o {N : Subgroup G // N.Normal} :=
  (groupCongruenceToCon G).trans Subgroup.orderIsoCon.symm

@[simp]
theorem mem_groupCongruenceOrderIso (θ : Congruence (groupAlgebra.{s, u} G)) (x : G) :
    x ∈ (groupCongruenceOrderIso G θ).1 ↔ θ x 1 :=
  Iff.rfl

/-- Two elements are congruent exactly when their right difference lies in the unit class. -/
theorem group_congruence_iff_mul_inv (θ : Congruence (groupAlgebra.{s, u} G)) (x y : G) :
    θ x y ↔ θ (x * y⁻¹) 1 := by
  let c := groupCongruenceToCon G θ
  change c x y ↔ c (x * y⁻¹) 1
  constructor
  · intro h
    simpa only [mul_inv_cancel] using c.mul h (c.refl y⁻¹)
  · intro h
    simpa only [mul_assoc, inv_mul_cancel, mul_one, one_mul] using c.mul h (c.refl y)

@[simp]
theorem groupCongruenceOrderIso_symm_apply
    (N : {N : Subgroup G // N.Normal}) (x y : G) :
    (groupCongruenceOrderIso.{s, u} G).symm N x y ↔ x * y⁻¹ ∈ N.1 := by
  rw [group_congruence_iff_mul_inv, ← mem_groupCongruenceOrderIso,
    OrderIso.apply_symm_apply]

theorem group_congruence_correspondence (G : Type u) [Group G] :
    ∃ e : Congruence (groupAlgebra.{s, u} G) ≃o {N : Subgroup G // N.Normal},
      (∀ θ x, x ∈ (e θ).1 ↔ θ x 1) ∧
      (∀ N x y, e.symm N x y ↔ x * y⁻¹ ∈ N.1) :=
  ⟨groupCongruenceOrderIso G, mem_groupCongruenceOrderIso,
    groupCongruenceOrderIso_symm_apply.{s, u}⟩

variable {A : Type u}

private def normalSubgroupToAddSubgroup (A : Type u) [AddGroup A] :
    {N : Subgroup (Multiplicative A) // N.Normal} ≃o {N : AddSubgroup A // N.Normal} where
  toFun N := ⟨N.1.toAddSubgroup', ⟨N.2.conj_mem⟩⟩
  invFun N := ⟨N.1.toSubgroup, ⟨N.2.conj_mem⟩⟩
  left_inv N := Subtype.ext (AddSubgroup.toSubgroup.apply_symm_apply N.1)
  right_inv N := Subtype.ext (AddSubgroup.toSubgroup.symm_apply_apply N.1)
  map_rel_iff' := Iff.rfl

/-- In additive notation, congruences correspond to normal additive subgroups. -/
def additiveGroupCongruenceOrderIso (A : Type u) [AddGroup A] :
    Congruence (groupAlgebra.{s, u} (Multiplicative A)) ≃o {N : AddSubgroup A // N.Normal} :=
  (groupCongruenceOrderIso (Multiplicative A)).trans (normalSubgroupToAddSubgroup A)

@[simp]
theorem mem_additiveGroupCongruenceOrderIso [AddGroup A]
    (θ : Congruence (groupAlgebra.{s, u} (Multiplicative A))) (x : A) :
    x ∈ (additiveGroupCongruenceOrderIso A θ).1 ↔
      θ (Multiplicative.ofAdd x) (Multiplicative.ofAdd 0) :=
  Iff.rfl

@[simp]
theorem additiveGroupCongruenceOrderIso_symm_apply [AddGroup A]
    (N : {N : AddSubgroup A // N.Normal}) (x y : A) :
    (additiveGroupCongruenceOrderIso.{s, u} A).symm N
      (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔ x - y ∈ N.1 := by
  rw [sub_eq_add_neg]
  exact groupCongruenceOrderIso_symm_apply.{s, u} ((normalSubgroupToAddSubgroup A).symm N)
      (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)

theorem additive_group_congruence_correspondence (A : Type u) [AddGroup A] :
    ∃ e : Congruence (groupAlgebra.{s, u} (Multiplicative A)) ≃o
        {N : AddSubgroup A // N.Normal},
      (∀ θ x, x ∈ (e θ).1 ↔ θ (Multiplicative.ofAdd x) (Multiplicative.ofAdd 0)) ∧
      (∀ N x y, e.symm N (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔ x - y ∈ N.1) :=
  ⟨additiveGroupCongruenceOrderIso A, mem_additiveGroupCongruenceOrderIso,
    additiveGroupCongruenceOrderIso_symm_apply.{s, u}⟩

/-- For an abelian group, the correspondence uses the entire additive subgroup lattice. -/
def abelianGroupCongruenceOrderIso (A : Type u) [AddCommGroup A] :
    Congruence (groupAlgebra.{s, u} (Multiplicative A)) ≃o AddSubgroup A :=
  (additiveGroupCongruenceOrderIso A).trans
    { toFun := Subtype.val
      invFun := fun N => ⟨N, inferInstance⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

@[simp]
theorem mem_abelianGroupCongruenceOrderIso [AddCommGroup A]
    (θ : Congruence (groupAlgebra.{s, u} (Multiplicative A))) (x : A) :
    x ∈ abelianGroupCongruenceOrderIso A θ ↔
      θ (Multiplicative.ofAdd x) (Multiplicative.ofAdd 0) :=
  Iff.rfl

@[simp]
theorem abelianGroupCongruenceOrderIso_symm_apply [AddCommGroup A]
    (N : AddSubgroup A) (x y : A) :
    (abelianGroupCongruenceOrderIso.{s, u} A).symm N
      (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔ x - y ∈ N :=
  additiveGroupCongruenceOrderIso_symm_apply.{s, u} ⟨N, inferInstance⟩ x y

theorem abelian_group_congruence_correspondence (A : Type u) [AddCommGroup A] :
    ∃ e : Congruence (groupAlgebra.{s, u} (Multiplicative A)) ≃o AddSubgroup A,
      (∀ θ x, x ∈ e θ ↔ θ (Multiplicative.ofAdd x) (Multiplicative.ofAdd 0)) ∧
      (∀ N x y, e.symm N (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔ x - y ∈ N) :=
  ⟨abelianGroupCongruenceOrderIso A, mem_abelianGroupCongruenceOrderIso,
    abelianGroupCongruenceOrderIso_symm_apply.{s, u}⟩

end UniversalAlgebra
