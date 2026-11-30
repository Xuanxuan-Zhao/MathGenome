import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.ModuleCongruences
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruence
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.GroupModuleSignatures
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fin.Tuple.Basic

namespace UniversalAlgebra

universe r u

variable {R : Type r} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]

private theorem module_rel_add (θ : Congruence (moduleAlgebra R M))
    {a b c d : M} (hab : θ a b) (hcd : θ c d) : θ (a + c) (b + d) :=
  θ.compatible .add (Fin.cons a (Fin.cons c Fin.elim0))
    (Fin.cons b (Fin.cons d Fin.elim0)) (Fin.forall_fin_two.mpr ⟨hab, hcd⟩)

/-- A pair is related exactly when its difference is related to zero. -/
theorem module_congruence_iff (θ : Congruence (moduleAlgebra R M)) (x y : M) :
    θ x y ↔ θ (x - y) 0 := by
  constructor
  · intro h
    simpa only [sub_eq_add_neg, add_neg_cancel] using
      module_rel_add θ h (θ.iseqv.refl (-y))
  · intro h
    simpa only [sub_add_cancel, zero_add] using
      module_rel_add θ h (θ.iseqv.refl y)

private def moduleZeroClass (θ : Congruence (moduleAlgebra R M)) : Submodule R M where
  carrier := {x | θ x 0}
  zero_mem' := θ.iseqv.refl 0
  add_mem' := by
    intro x y hx hy
    change θ (x + y) 0
    simpa only [add_zero] using module_rel_add θ hx hy
  smul_mem' := by
    intro c x hx
    change θ (c • x) 0
    have h : θ (c • x) (c • (0 : M)) :=
      θ.compatible (.smul c) (fun _ => x) (fun _ => 0) (fun _ => hx)
    simpa only [smul_zero] using h

private def moduleDifferenceCongruence (N : Submodule R M) : Congruence (moduleAlgebra R M) where
  r x y := x - y ∈ N
  iseqv := {
    refl := fun x => by simpa only [sub_self] using N.zero_mem
    symm := fun {x y} h => by
      rw [← neg_sub]
      exact N.neg_mem h
    trans := fun {x y z} hxy hyz => by
      rw [← sub_add_sub_cancel x y z]
      exact N.add_mem hxy hyz }
  compatible := by
    intro op a b h
    cases op with
    | add =>
      change (Fin 2 → M) at a b
      change ∀ i : Fin 2, a i - b i ∈ N at h
      change (a 0 + a 1) - (b 0 + b 1) ∈ N
      rw [add_sub_add_comm]
      exact N.add_mem (h 0) (h 1)
    | neg =>
      change (Fin 1 → M) at a b
      change ∀ i : Fin 1, a i - b i ∈ N at h
      change -(a 0) - -(b 0) ∈ N
      rw [neg_sub_neg, ← neg_sub]
      exact N.neg_mem (h 0)
    | zero =>
      change (0 : M) - 0 ∈ N
      rw [sub_zero]
      exact N.zero_mem
    | smul c =>
      change (Fin 1 → M) at a b
      change ∀ i : Fin 1, a i - b i ∈ N at h
      change c • a 0 - c • b 0 ∈ N
      rw [← smul_sub]
      exact N.smul_mem c (h 0)

/-- The order isomorphism taking a module congruence to its zero class. -/
def moduleCongruenceOrderIso (R : Type r) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] :
    Congruence (moduleAlgebra R M) ≃o Submodule R M where
  toFun := moduleZeroClass
  invFun := moduleDifferenceCongruence
  left_inv θ := Congruence.ext fun x y => (module_congruence_iff θ x y).symm
  right_inv N := Submodule.ext fun x => by
    change x - 0 ∈ N ↔ x ∈ N
    rw [sub_zero]
  map_rel_iff' := by
    intro θ φ
    constructor
    · intro h
      apply Congruence.le_iff.mpr
      intro x y hxy
      exact (module_congruence_iff φ x y).mpr (h ((module_congruence_iff θ x y).mp hxy))
    · intro h x hx
      exact Congruence.le_iff.mp h hx

@[simp]
theorem mem_moduleCongruenceOrderIso (θ : Congruence (moduleAlgebra R M)) (x : M) :
    x ∈ moduleCongruenceOrderIso R M θ ↔ θ x 0 :=
  Iff.rfl

/-- Membership of a pair is tested by its difference in the corresponding submodule. -/
theorem module_congruence_iff_sub_mem (θ : Congruence (moduleAlgebra R M)) (x y : M) :
    θ x y ↔ x - y ∈ moduleCongruenceOrderIso R M θ :=
  (module_congruence_iff θ x y).trans (mem_moduleCongruenceOrderIso θ (x - y)).symm

@[simp]
theorem moduleCongruenceOrderIso_symm_apply (N : Submodule R M) (x y : M) :
    (moduleCongruenceOrderIso R M).symm N x y ↔ x - y ∈ N :=
  Iff.rfl

/-- Congruences correspond in inclusion order to submodules, with both maps given explicitly. -/
theorem module_congruence_correspondence
    (R : Type r) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] :
    ∃ e : Congruence (moduleAlgebra R M) ≃o Submodule R M,
      (∀ (θ : Congruence (moduleAlgebra R M)) (x : M), x ∈ e θ ↔ θ x 0) ∧
      (∀ (N : Submodule R M) (x y : M), e.symm N x y ↔ x - y ∈ N) :=
  ⟨moduleCongruenceOrderIso R M, mem_moduleCongruenceOrderIso, moduleCongruenceOrderIso_symm_apply⟩

end UniversalAlgebra
