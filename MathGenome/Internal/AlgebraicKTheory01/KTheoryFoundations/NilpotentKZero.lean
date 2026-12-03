import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.NilpotentIdempotentLift
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ProjectiveBaseChange
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.NilpotentKZero
import Mathlib.RingTheory.Nilpotent.Basic

/-! Reduction of finite projective right modules along a nilpotent quotient. -/

noncomputable section

universe u v

namespace KTheoryFoundations

open CategoryTheory MulOpposite
open BaseChange (obj unit tmul)
open Specs.NilpotentReduction (oppositeIdeal)

variable {R : Type u} [Ring R] (I : Ideal R) [I.IsTwoSided]

private abbrev columns (R : Type u) [Ring R] (n : ℕ) : RightModuleCat.{u,u} R :=
  (FiniteProjective.freeColumns R n).obj

private theorem unit_surjective (P : RightModuleCat.{u,v} R) :
    Function.Surjective (unit (Ideal.Quotient.mk I) P) := by
  let π := Ideal.Quotient.mk I
  let := Specs.BaseChange.scalarAction π
  intro x
  induction x using P103.BalancedTensor.induction_on with
  | h0 => exact ⟨0, map_zero _⟩
  | ht p s =>
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) s
    exact ⟨op r • p, by
      change tmul π (op r • p) 1 = tmul π p (π r)
      rw [BaseChange.balance, mul_one]⟩
  | ha x y hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, map_add _ _ _⟩

private theorem unit_eq_zero_iff (P : FiniteProjective.{u,v} R) (p : P.obj) :
    unit (Ideal.Quotient.mk I) P.obj p = 0 ↔
      p ∈ oppositeIdeal I • (⊤ : Submodule Rᵐᵒᵖ P.obj) := by
  classical
  let π := Ideal.Quotient.mk I
  constructor
  · intro hp
    obtain ⟨n, Q, ⟨e⟩⟩ :=
      (projective_iff_exists_finiteProjective_summand R P.obj).1 P.property.2
    let j : P.obj →ₗ[Rᵐᵒᵖ] columns R n :=
      e.toLinearMap.comp (LinearMap.inl Rᵐᵒᵖ P.obj Q.obj)
    let q : columns R n →ₗ[Rᵐᵒᵖ] P.obj :=
      (LinearMap.fst Rᵐᵒᵖ P.obj Q.obj).comp e.symm.toLinearMap
    have hq (x : P.obj) : q (j x) = x := by simp [q, j]
    have hz : unit π (columns R n) (j p) = 0 := by
      rw [← BaseChange.mapLinear_unit π j p, hp, map_zero]
    have hmem (i : Fin n) : j p i ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have he := congrArg (fun x => BaseChange.columnsEquiv π n x i) hz
      change BaseChange.columnsEquiv π n (tmul π (j p) 1) i =
        BaseChange.columnsEquiv π n 0 i at he
      rw [BaseChange.columnsEquiv_tmul, mul_one, map_zero] at he
      exact he
    have hsum : j p = ∑ i : Fin n, op (j p i) • (Pi.single i (1 : R) : columns R n) := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← hq p, hsum, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem_smul (hmem i) Submodule.mem_top
  · intro hp
    have hle : oppositeIdeal I • (⊤ : Submodule Rᵐᵒᵖ P.obj) ≤
        LinearMap.ker (unit π P.obj) := by
      refine Submodule.smul_le.mpr fun r hr x _ => ?_
      rw [LinearMap.mem_ker, map_smulₛₗ]
      have h : π (unop r) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
      change op (π (unop r)) • unit π P.obj x = 0
      rw [h, op_zero, zero_smul]
    exact hle hp

/-- The base-change unit identifies tensor reduction with quotient reduction. -/
theorem reduction_unit : Specs.NilpotentReduction.ReductionUnit.{u,v} := by
  intro R _ I _ P
  exact ⟨unit_surjective I P.obj, unit_eq_zero_iff I P⟩

private theorem lift_reduction_map (P Q : FiniteProjective.{u,v} R)
    (a : obj (Ideal.Quotient.mk I) P.obj →ₗ[(R ⧸ I)ᵐᵒᵖ] obj (Ideal.Quotient.mk I) Q.obj) :
    ∃ b : P.obj →ₗ[Rᵐᵒᵖ] Q.obj, ∀ p,
      unit (Ideal.Quotient.mk I) Q.obj (b p) = a (unit (Ideal.Quotient.mk I) P.obj p) := by
  let π := Ideal.Quotient.mk I
  let := Module.compHom (obj π Q.obj) π.op
  let q : Q.obj →ₗ[Rᵐᵒᵖ] obj π Q.obj :=
    { toFun := unit π Q.obj
      map_add' := map_add _
      map_smul' := (unit π Q.obj).map_smul' }
  let a₀ : P.obj →ₗ[Rᵐᵒᵖ] obj π Q.obj :=
    { toFun := fun p => a (unit π P.obj p)
      map_add' := fun p p' => by rw [map_add, map_add]
      map_smul' := fun r p => by
        change a (unit π P.obj (r • p)) = π.op r • a (unit π P.obj p)
        rw [map_smulₛₗ, map_smul] }
  obtain ⟨b, hb⟩ := Module.projective_lifting_property q a₀ (unit_surjective I Q.obj)
  exact ⟨b, fun p => DFunLike.congr_fun hb p⟩

private theorem end_pow_mem (P : FiniteProjective.{u,v} R) (a : Module.End Rᵐᵒᵖ P.obj)
    (ha : ∀ p, a p ∈ oppositeIdeal I • (⊤ : Submodule Rᵐᵒᵖ P.obj)) (k : ℕ) :
    ∀ p, (a ^ k) p ∈ oppositeIdeal (I ^ k) • (⊤ : Submodule Rᵐᵒᵖ P.obj) := by
  induction k with
  | zero =>
    intro p
    have htop : oppositeIdeal (I ^ 0) = ⊤ := by
      ext r
      change unop r ∈ I ^ 0 ↔ r ∈ (⊤ : Ideal Rᵐᵒᵖ)
      simp [Submodule.pow_zero]
    simp [htop]
  | succ k ih =>
    intro p
    rw [pow_succ]
    change (a ^ k) (a p) ∈ oppositeIdeal (I ^ (k + 1)) • (⊤ : Submodule Rᵐᵒᵖ P.obj)
    have hx := Submodule.mem_map_of_mem (f := a ^ k) (ha p)
    rw [Submodule.map_smul'', Submodule.map_top] at hx
    have hle : LinearMap.range (a ^ k) ≤
        oppositeIdeal (I ^ k) • (⊤ : Submodule Rᵐᵒᵖ P.obj) := by
      rintro _ ⟨x, rfl⟩
      exact ih x
    have hprod : oppositeIdeal I * oppositeIdeal (I ^ k) ≤ oppositeIdeal (I ^ (k + 1)) := by
      refine Ideal.mul_le.mpr fun x hx y hy => ?_
      change unop y * unop x ∈ I ^ (k + 1)
      rw [Submodule.pow_succ]
      exact Ideal.mul_mem_mul hy hx
    have hx' : (a ^ k) (a p) ∈
        oppositeIdeal I • (oppositeIdeal (I ^ k) • (⊤ : Submodule Rᵐᵒᵖ P.obj)) :=
      Submodule.smul_le.mpr (fun r hr x hxr => Submodule.smul_mem_smul hr (hle hxr)) hx
    rw [← Submodule.smul_assoc] at hx'
    exact Submodule.smul_le.mpr (fun r hr x ht => Submodule.smul_mem_smul (hprod hr) ht) hx'

private theorem isUnit_of_reduces_to_identity (hI : IsNilpotent I)
    (P : FiniteProjective.{u,v} R) (a : Module.End Rᵐᵒᵖ P.obj)
    (ha : ∀ p, unit (Ideal.Quotient.mk I) P.obj (a p) = unit (Ideal.Quotient.mk I) P.obj p) :
    IsUnit a := by
  have hz (p : P.obj) : (a - 1) p ∈ oppositeIdeal I • (⊤ : Submodule Rᵐᵒᵖ P.obj) := by
    apply (unit_eq_zero_iff I P _).mp
    change unit (Ideal.Quotient.mk I) P.obj (a p - p) = 0
    rw [map_sub, ha, sub_self]
  obtain ⟨k, hk⟩ := hI
  change I ^ k = ⊥ at hk
  have hbot : oppositeIdeal (I ^ k) = ⊥ := by
    ext r
    change unop r ∈ I ^ k ↔ r ∈ (⊥ : Ideal Rᵐᵒᵖ)
    simp only [hk, Ideal.mem_bot, unop_eq_zero_iff]
  have hnil : IsNilpotent (a - 1) := by
    refine ⟨k, LinearMap.ext fun p => ?_⟩
    simpa [hbot] using end_pow_mem I P (a - 1) hz k p
  simpa only [sub_add_cancel] using hnil.isUnit_add_one

private theorem reduction_injective (hI : IsNilpotent I) :
    Function.Injective (ProjectiveClass.map (Ideal.Quotient.mk I)) := by
  intro x y hxy
  obtain ⟨P, rfl⟩ := ProjectiveClass.of_surjective x
  obtain ⟨Q, rfl⟩ := ProjectiveClass.of_surjective y
  rw [ProjectiveClass.map_of, ProjectiveClass.map_of, ProjectiveClass.of_eq_iff] at hxy
  obtain ⟨e⟩ := hxy
  let π := Ideal.Quotient.mk I
  change obj π P.obj ≃ₗ[(R ⧸ I)ᵐᵒᵖ] obj π Q.obj at e
  obtain ⟨f, hf⟩ := lift_reduction_map I P Q e.toLinearMap
  obtain ⟨g, hg⟩ := lift_reduction_map I Q P e.symm.toLinearMap
  have hgf : IsUnit (g.comp f) := by
    apply isUnit_of_reduces_to_identity I hI P
    intro p
    change unit π P.obj (g (f p)) = unit π P.obj p
    rw [hg, hf, LinearEquiv.coe_coe, LinearEquiv.coe_coe, e.symm_apply_apply]
  have hfg : IsUnit (f.comp g) := by
    apply isUnit_of_reduces_to_identity I hI Q
    intro q
    change unit π Q.obj (f (g q)) = unit π Q.obj q
    rw [hf, hg, LinearEquiv.coe_coe, LinearEquiv.coe_coe, e.apply_symm_apply]
  have hfi : Function.Injective f := by
    intro p p' h
    exact ((Module.End.isUnit_iff _).mp hgf).1 (congrArg g h)
  have hfs : Function.Surjective f := by
    intro q
    obtain ⟨q', hq'⟩ := ((Module.End.isUnit_iff _).mp hfg).2 q
    exact ⟨g q', hq'⟩
  exact (ProjectiveClass.of_eq_iff P Q).mpr ⟨LinearEquiv.ofBijective f ⟨hfi, hfs⟩⟩

open FiniteProjective (matrixToEnd)

private theorem columnsEquiv_map_matrix {S : Type v} [Ring S] (π : R →+* S) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) R) (x : obj π (columns R n)) :
    BaseChange.columnsEquiv π n (BaseChange.mapLinear π (matrixToEnd R n A) x) =
      matrixToEnd S n (π.mapMatrix A) (BaseChange.columnsEquiv π n x) := by
  have h : (BaseChange.columnsEquiv π n).toLinearMap.comp
      (BaseChange.mapLinear π (matrixToEnd R n A)) =
      (matrixToEnd S n (π.mapMatrix A)).comp (BaseChange.columnsEquiv π n).toLinearMap := by
    apply BaseChange.linear_ext π
    intro p
    change BaseChange.columnsEquiv π n (BaseChange.mapLinear π (matrixToEnd R n A)
      (unit π (columns R n) p)) =
      matrixToEnd S n (π.mapMatrix A) (BaseChange.columnsEquiv π n (unit π (columns R n) p))
    rw [BaseChange.mapLinear_unit]
    have hp (y : columns R n) : BaseChange.columnsEquiv π n (unit π (columns R n) y) =
        π ∘ y := by
      funext i
      change BaseChange.columnsEquiv π n (tmul π y 1) i = π (y i)
      rw [BaseChange.columnsEquiv_tmul, mul_one]
    rw [hp, hp, FiniteProjective.matrixToEnd_apply, FiniteProjective.matrixToEnd_apply]
    exact funext fun i => RingHom.map_mulVec π A p i
  exact DFunLike.congr_fun h x

/-- In the standard free column coordinates, scalar extension carries the
image of an idempotent to the image of its entrywise scalar extension. -/
private def idempotent_image_equiv {S : Type v} [Ring S] (π : R →+* S) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) R) (hA : IsIdempotentElem A) :
    obj π (ModuleCat.of Rᵐᵒᵖ (matrixToEnd R n A).range) ≃ₗ[Sᵐᵒᵖ]
      (matrixToEnd S n (π.mapMatrix A)).range := by
  let a := matrixToEnd R n A
  let a' := matrixToEnd S n (π.mapMatrix A)
  let P := ModuleCat.of Rᵐᵒᵖ a.range
  have ha : IsIdempotentElem a := hA.map (matrixToEnd R n)
  let hproj := LinearMap.IsIdempotentElem.isProj_range a ha
  let j : P →ₗ[Rᵐᵒᵖ] columns R n := a.range.subtype
  let q : columns R n →ₗ[Rᵐᵒᵖ] P := hproj.codRestrict
  have hqj : q.comp j = .id := LinearMap.ext hproj.codRestrict_apply_cod
  let E := BaseChange.columnsEquiv π n
  let J := E.toLinearMap.comp (BaseChange.mapLinear π j)
  let Q := (BaseChange.mapLinear π q).comp E.symm.toLinearMap
  have hQJ : Function.LeftInverse Q J := by
    intro y
    change BaseChange.mapLinear π q (E.symm (E (BaseChange.mapLinear π j y))) = y
    rw [E.symm_apply_apply]
    exact DFunLike.congr_fun (BaseChange.mapLinear_split π j q hqj) y
  have hmap : (BaseChange.mapLinear π j).comp (BaseChange.mapLinear π q) =
      BaseChange.mapLinear π a := by
    apply BaseChange.linear_ext π
    intro p
    change BaseChange.mapLinear π j (BaseChange.mapLinear π q (unit π (columns R n) p)) =
      BaseChange.mapLinear π a (unit π (columns R n) p)
    rw [BaseChange.mapLinear_unit, BaseChange.mapLinear_unit, BaseChange.mapLinear_unit]
    rfl
  have hJQ : J.comp Q = a' := by
    apply LinearMap.ext
    intro y
    change E (((BaseChange.mapLinear π j).comp (BaseChange.mapLinear π q)) (E.symm y)) = a' y
    rw [hmap, columnsEquiv_map_matrix π n A, E.apply_symm_apply]
  have hRange : J.range = a'.range := by
    rw [← LinearMap.range_comp_of_range_eq_top J (LinearMap.range_eq_top.mpr hQJ.surjective), hJQ]
  exact (LinearEquiv.ofInjective J hQJ.injective).trans (LinearEquiv.ofEq _ _ hRange)

private theorem reduction_surjective (hI : IsNilpotent I) :
    Function.Surjective (ProjectiveClass.map (Ideal.Quotient.mk I)) := by
  intro x
  obtain ⟨P, rfl⟩ := ProjectiveClass.of_surjective x
  obtain ⟨n, a, ha, ⟨e⟩⟩ :=
    (projective_iff_exists_idempotent (R ⧸ I) P.obj).mp P.property.2
  obtain ⟨A, hA, hred⟩ := exists_matrix_idempotent_lift I hI n a ha
  let Q : FiniteProjective R :=
    ⟨ModuleCat.of Rᵐᵒᵖ (matrixToEnd R n A).range, (idempotent_range_complement R n A hA).2.1⟩
  refine ⟨ProjectiveClass.of Q, ?_⟩
  rw [ProjectiveClass.map_of, ProjectiveClass.of_eq_iff]
  have e' := idempotent_image_equiv (Ideal.Quotient.mk I) n A hA
  rw [hred] at e'
  exact ⟨e'.trans e.symm⟩

/-- Quotient reduction is an additive equivalence on the monoids of
finite projective isomorphism classes. -/
def ProjectiveClass.reduction (hI : IsNilpotent I) :
    ProjectiveClass R ≃+ ProjectiveClass (R ⧸ I) :=
  AddEquiv.ofBijective (ProjectiveClass.map (Ideal.Quotient.mk I))
    ⟨reduction_injective I hI, reduction_surjective I hI⟩

theorem projectiveClass_reduction : Specs.NilpotentReduction.ProjectiveClassReduction := by
  intro R _ I _ hI
  refine ⟨ProjectiveClass.reduction I hI, fun P => ?_⟩
  exact ⟨BaseChange.preservesFiniteProjective _ P, ProjectiveClass.map_of _ P⟩

private theorem kzero_map_bijective (hI : IsNilpotent I) :
    Function.Bijective (KZero.map (Ideal.Quotient.mk I)) := by
  let π := Ideal.Quotient.mk I
  let F := ProjectiveClass.map π
  have hF : Function.Bijective F := ⟨reduction_injective I hI, reduction_surjective I hI⟩
  have hmap (a b : ProjectiveClass R) : KZero.map π (MonoidCompletion.mk a b) =
      MonoidCompletion.mk (F a) (F b) := by
    change MonoidCompletion.lift (KZero.ofClass.comp F) (MonoidCompletion.mk a b) = _
    rw [MonoidCompletion.lift_mk, MonoidCompletion.mk_eq_sub]
    rfl
  constructor
  · intro x y h
    obtain ⟨a, b, rfl⟩ := MonoidCompletion.exists_mk x
    obtain ⟨c, d, rfl⟩ := MonoidCompletion.exists_mk y
    rw [hmap, hmap, MonoidCompletion.mk_eq_mk_iff] at h
    obtain ⟨t, ht⟩ := h
    obtain ⟨s, rfl⟩ := hF.2 t
    exact MonoidCompletion.mk_eq_mk_iff.mpr ⟨s, hF.1 (by simpa only [map_add] using ht)⟩
  · intro y
    obtain ⟨a, b, rfl⟩ := MonoidCompletion.exists_mk y
    obtain ⟨c, rfl⟩ := hF.2 a
    obtain ⟨d, rfl⟩ := hF.2 b
    exact ⟨MonoidCompletion.mk c d, hmap c d⟩

/-- The isomorphism on projective Grothendieck groups induced by reduction. -/
def KZero.reduction (hI : IsNilpotent I) : KZero R ≃+ KZero (R ⧸ I) :=
  AddEquiv.ofBijective (KZero.map (Ideal.Quotient.mk I)) (kzero_map_bijective I hI)

theorem kzero_reduction : Specs.NilpotentReduction.KZeroReduction := by
  intro R _ I _ hI
  exact ⟨KZero.reduction I hI, KZero.extension_formula (Ideal.Quotient.mk I)⟩

end KTheoryFoundations
