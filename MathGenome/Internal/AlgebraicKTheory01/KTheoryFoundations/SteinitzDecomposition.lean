import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.SteinitzDecomposition
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.DedekindTorsionFreeModules
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.FiniteMinimalPrimes
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ModuleChineseRemainder
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.TorsionFree

open scoped DirectSum nonZeroDivisors TensorProduct

namespace KTheoryFoundations.SteinitzDecomposition

open Specs.KTheoryFoundations.SteinitzDecomposition
open FractionalIdeal

universe u v w

variable {R : Type u} {F : Type v} [CommRing R] [IsDedekindDomain R]
  [Field F] [Algebra R F] [IsFractionRing R F]

private noncomputable def integralEquiv (A : Ideal R) :
    A ≃ₗ[R] ↥((A : FractionalIdeal R⁰ F) : Submodule R F) :=
  Submodule.equivMapOfInjective (Algebra.linearMap R F) (IsFractionRing.injective R F) A

private noncomputable def scaleEquiv (a : F) (ha : a ≠ 0) (J : FractionalIdeal R⁰ F) :
    ↥(J : Submodule R F) ≃ₗ[R] ↥((spanSingleton R⁰ a * J : FractionalIdeal R⁰ F) :
      Submodule R F) := by
  let f : F →ₗ[R] F := (Algebra.lmul R F) a
  have hf : Function.Injective f := mul_right_injective₀ ha
  refine (Submodule.equivMapOfInjective f hf _).trans (LinearEquiv.ofEq _ _ ?_)
  ext y
  rw [Submodule.mem_map]
  change (∃ x ∈ J, a * x = y) ↔ y ∈ spanSingleton R⁰ a * J
  rw [mem_singleton_mul]
  exact exists_congr fun x => and_congr_right fun _ => eq_comm

omit [IsDedekindDomain R] in
private theorem integral_prod (A B : Ideal R) (h : A ⊔ B = ⊤) :
    Nonempty ((A × B) ≃ₗ[R] (R × ↥(A * B))) := by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp h)
  let sum : A × B →ₗ[R] R := A.subtype.coprod B.subtype
  let sectionMap : R →ₗ[R] A × B := LinearMap.toSpanSingleton R _ (⟨a, ha⟩, ⟨b, hb⟩)
  let kernelMap : ↥(A * B) →ₗ[R] A × B :=
    (Submodule.inclusion (show A * B ≤ A from Ideal.mul_le_left)).prod
      (-(Submodule.inclusion (show A * B ≤ B from Ideal.mul_le_right)))
  have hsection : sum.comp sectionMap = LinearMap.id := by
    apply LinearMap.ext
    intro r
    change r * a + r * b = r
    rw [← mul_add, hab, mul_one]
  have hexact : LinearMap.range kernelMap = LinearMap.ker sum := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change (y : R) + -(y : R) = 0
      exact add_neg_cancel _
    · intro hx
      change (x.1 : R) + (x.2 : R) = 0 at hx
      have hy : -(x.1 : R) = (x.2 : R) := neg_eq_of_add_eq_zero_right hx
      have hxB : (x.1 : R) ∈ B := by
        have hneg : -(x.1 : R) ∈ B := hy ▸ x.2.property
        rw [← neg_neg (x.1 : R)]
        exact B.neg_mem hneg
      refine ⟨⟨x.1, by rw [Ideal.mul_eq_inf_of_coprime h]; exact ⟨x.1.property, hxB⟩⟩, ?_⟩
      exact Prod.ext (Subtype.ext rfl) (Subtype.ext hy)
  have hinj : Function.Injective kernelMap := by
    intro x y hxy
    exact Subtype.ext (congrArg (fun z : A × B => (z.1 : R)) hxy)
  exact ⟨(lequivProdOfRightSplitExact hinj hexact hsection).symm ≪≫ₗ
    LinearEquiv.prodComm R _ _⟩

omit [IsDedekindDomain R] [IsFractionRing R F] in
private theorem ideal_smul_eq_fractional_mul (A : Ideal R) (L : FractionalIdeal R⁰ F) :
    A • (L : Submodule R F) = ↑((A : FractionalIdeal R⁰ F) * L) := by
  rw [coe_mul]
  apply le_antisymm
  · rw [Submodule.smul_le]
    intro r hr x hx
    rw [Algebra.smul_def]
    exact Submodule.mul_mem_mul (mem_coeIdeal_of_mem R⁰ hr) hx
  · rw [Submodule.mul_le]
    intro x hx y hy
    obtain ⟨r, hr, rfl⟩ := (mem_coeIdeal R⁰).mp hx
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem_smul hr hy

private theorem exists_coprime_scaling (A : Ideal R) (hA : A ≠ ⊥) (hAt : A ≠ ⊤)
    (J : FractionalIdeal R⁰ F) (hJ : J ≠ 0) :
    ∃ (z : F) (B : Ideal R), z ≠ 0 ∧
      spanSingleton R⁰ z * J = B ∧ A ⊔ B = ⊤ := by
  classical
  let S := A.minimalPrimes
  let L := (J⁻¹ : FractionalIdeal R⁰ F)
  let N := (L : Submodule R F)
  let _ : Finite S := (finiteMinimalPrimes R A).to_subtype
  have hmax (p : S) : (p : Ideal R).IsMaximal :=
    p.property.1.1.isMaximal (ne_bot_of_le_ne_bot hA p.property.1.2)
  have hpair : Pairwise (fun (p q : S) => IsCoprime (p : Ideal R) (q : Ideal R)) := by
    intro p q hpq
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    exact hpq (Subtype.ext (((hmax p).eq_of_le hm.ne_top (le_sup_left.trans hle)).trans
      ((hmax q).eq_of_le hm.ne_top (le_sup_right.trans hle)).symm))
  have hcancel : L * J = 1 := by
    rw [mul_comm]
    exact DedekindFractionalIdeals.mul_inv_cancel J hJ
  have hmap (p : S) :
      ((p : Ideal R) • (⊤ : Submodule R N)).map N.subtype =
        ↑(((p : Ideal R) : FractionalIdeal R⁰ F) * L) := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
    exact ideal_smul_eq_fractional_mul _ _
  -- Invertibility lets us cancel the inverse ideal to prove that each residue is nontrivial.
  have hproper (p : S) : (p : Ideal R) • (⊤ : Submodule R N) ≠ ⊤ := by
    intro heq
    have hL : ((p : Ideal R) : FractionalIdeal R⁰ F) * L = L := by
      apply FractionalIdeal.coeToSubmodule_injective
      change (↑(((p : Ideal R) : FractionalIdeal R⁰ F) * L) : Submodule R F) = N
      rw [← hmap p, heq, Submodule.map_top, Submodule.range_subtype]
    have h1 : ((p : Ideal R) : FractionalIdeal R⁰ F) = 1 := by
      rw [← mul_one (((p : Ideal R) : FractionalIdeal R⁰ F)), ← hcancel, ← mul_assoc, hL]
    exact (hmax p).ne_top (by simpa using (coeIdeal_eq_one.mp h1))
  have hnonzero (p : S) :
      ∃ y : N ⧸ ((p : Ideal R) • (⊤ : Submodule R N)), y ≠ 0 := by
    by_contra! h
    apply hproper p
    apply top_unique
    intro x _
    exact (Submodule.Quotient.mk_eq_zero _).mp (h (Submodule.Quotient.mk x))
  choose y hy using hnonzero
  obtain ⟨z, hz⟩ := moduleChineseRemainder (M := N) (fun p : S => (p : Ideal R)) hpair y
  have hznot (p : S) : z ∉ (p : Ideal R) • (⊤ : Submodule R N) := by
    intro h
    apply hy p
    rw [← congrFun hz p]
    exact (Submodule.Quotient.mk_eq_zero _).mpr h
  have hz0 : (z : F) ≠ 0 := by
    obtain ⟨p, hp, hAp⟩ := Ideal.exists_le_maximal A hAt
    let _ := hp.isPrime
    let q : S := ⟨p, Ideal.mem_minimalPrimes_of_ne_bot hA hAp⟩
    intro h
    exact hznot q ((Subtype.ext h : z = 0).symm ▸ Submodule.zero_mem _)
  have hzJ : spanSingleton R⁰ (z : F) * J ≤ 1 := by
    apply le_trans (mul_le_mul_left ((spanSingleton_le_iff_mem).mpr z.property) J)
    exact hcancel.le
  obtain ⟨B, hB⟩ := le_one_iff_exists_coeIdeal.mp hzJ
  refine ⟨z, B, hz0, hB.symm, ?_⟩
  by_contra htop
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ htop
  let _ := hp.isPrime
  let q : S := ⟨p, Ideal.mem_minimalPrimes_of_ne_bot hA (le_sup_left.trans hle)⟩
  have hzle : spanSingleton R⁰ (z : F) ≤ (p : FractionalIdeal R⁰ F) * L := by
    calc
      spanSingleton R⁰ (z : F) = (spanSingleton R⁰ (z : F) * J) * L := by
        rw [mul_assoc, DedekindFractionalIdeals.mul_inv_cancel J hJ, mul_one]
      _ ≤ (p : FractionalIdeal R⁰ F) * L := by
        rw [← hB]
        exact mul_le_mul_left ((coeIdeal_le_coeIdeal F).mpr (le_sup_right.trans hle)) L
  have hzmem := hzle (mem_spanSingleton_self R⁰ (z : F))
  change (z : F) ∈ (((p : Ideal R) : FractionalIdeal R⁰ F) * L : FractionalIdeal R⁰ F) at hzmem
  have hw : (z : F) ∈ ((q : Ideal R) • (⊤ : Submodule R N)).map N.subtype :=
    (hmap q).symm ▸ hzmem
  obtain ⟨x, hx, hxz⟩ := hw
  exact hznot q ((Subtype.ext hxz : x = z) ▸ hx)

/-- Two nonzero fractional ideals split as a copy of the ring and their product. -/
theorem fractionalIdeal_prod (I J : FractionalIdeal R⁰ F) (hI : I ≠ 0) (hJ : J ≠ 0) :
    Nonempty ((↥(I : Submodule R F) × ↥(J : Submodule R F)) ≃ₗ[R]
      (R × ↥((I * J : FractionalIdeal R⁰ F) : Submodule R F))) := by
  obtain ⟨a, A, ha, hIA⟩ := exists_eq_spanSingleton_mul I
  have ham : algebraMap R F a ≠ 0 := by
    intro h
    exact ha ((IsFractionRing.injective R F) (h.trans (map_zero _).symm))
  have ha' : (algebraMap R F a)⁻¹ ≠ 0 := inv_ne_zero ham
  have hA : A ≠ ⊥ := ideal_factor_ne_zero hI hIA
  by_cases hAt : A = ⊤
  · have htop : (A : FractionalIdeal R⁰ F) = 1 := by simp [hAt]
    have eI : R ≃ₗ[R] ↥(I : Submodule R F) :=
      Submodule.topEquiv.symm ≪≫ₗ
        (LinearEquiv.ofEq _ _ (show (⊤ : Ideal R) = A from hAt.symm)) ≪≫ₗ
        integralEquiv A ≪≫ₗ scaleEquiv _ ha' _ ≪≫ₗ
        LinearEquiv.ofEq _ _ (congrArg FractionalIdeal.coeToSubmodule hIA.symm)
    have hIJ : I * J = spanSingleton R⁰ (algebraMap R F a)⁻¹ * J := by
      rw [hIA, htop, mul_one]
    exact ⟨eI.symm.prodCongr (scaleEquiv _ ha' _ ≪≫ₗ
      LinearEquiv.ofEq _ _ (congrArg FractionalIdeal.coeToSubmodule hIJ.symm))⟩
  · obtain ⟨z, B, hz, hZ, hc⟩ := exists_coprime_scaling A hA hAt J hJ
    obtain ⟨eAB⟩ := integral_prod A B hc
    have eI : A ≃ₗ[R] ↥(I : Submodule R F) :=
      integralEquiv A ≪≫ₗ scaleEquiv _ ha' _ ≪≫ₗ
        LinearEquiv.ofEq _ _ (congrArg FractionalIdeal.coeToSubmodule hIA.symm)
    have eJ : ↥(J : Submodule R F) ≃ₗ[R] B :=
      scaleEquiv _ hz _ ≪≫ₗ
        LinearEquiv.ofEq _ _ (congrArg FractionalIdeal.coeToSubmodule hZ) ≪≫ₗ
        (integralEquiv B).symm
    have hIJ : spanSingleton R⁰ (algebraMap R F a * z) * (I * J) =
        ((A * B : Ideal R) : FractionalIdeal R⁰ F) := by
      rw [coeIdeal_mul, ← hZ, hIA, map_mul]
      calc
        _ = ((spanSingleton R⁰ (algebraMap R F a) *
            spanSingleton R⁰ (algebraMap R F a)⁻¹)) *
            ((A : FractionalIdeal R⁰ F) * (spanSingleton R⁰ z * J)) := by ac_rfl
        _ = _ := by rw [← map_mul, mul_inv_cancel₀ ham, map_one, one_mul]
    have eIJ : ↥(↑((I * J) : FractionalIdeal R⁰ F) : Submodule R F) ≃ₗ[R] ↥(A * B) :=
      scaleEquiv _ (mul_ne_zero ham hz) _ ≪≫ₗ
        LinearEquiv.ofEq _ _ (congrArg FractionalIdeal.coeToSubmodule hIJ) ≪≫ₗ
        (integralEquiv (A * B)).symm
    exact ⟨eI.symm.prodCongr eJ ≪≫ₗ eAB ≪≫ₗ (LinearEquiv.refl R R).prodCongr eIJ.symm⟩

private theorem genericRank_eq_finrank (P : Type w) [AddCommGroup P] [Module R P] :
    genericRank R F P = Module.finrank R P := by
  exact (isLocalizedModule_iff_isBaseChange R⁰ F (TensorProduct.mk R F P 1)).mp
    inferInstance |>.finrank_eq

/-- A finite projective module of generic rank zero is trivial and its determinant is the ring. -/
theorem rank_zero (R : Type u) (F : Type v) (P : Type w)
    [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] (h : genericRank R F P = 0) :
    Subsingleton P ∧ Nonempty (determinant R F P ≃ₗ[R] R) := by
  let f : P →ₗ[R] F ⊗[R] P := TensorProduct.mk R F P 1
  have hf : Function.Injective f :=
    (IsLocalizedModule.injective_iff_isRegular R⁰ f).2 fun d =>
      (isRegular_iff_mem_nonZeroDivisors.mpr d.property).isSMulRegular
  have hs : Subsingleton (F ⊗[R] P) := (Module.finrank_zero_iff (R := F)).mp h
  exact ⟨hf.subsingleton, by
    change Nonempty (⋀[R]^(genericRank R F P) P ≃ₗ[R] R)
    rw [h]
    exact ⟨exteriorPower.zeroEquiv R P⟩⟩

private def finPiSplit {n : ℕ} (M : Fin (n + 1) → Type*)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    (∀ i, M i) ≃ₗ[R] M 0 × (∀ i : Fin n, M i.succ) where
  toFun x := (x 0, fun i => x i.succ)
  invFun x := Fin.cases x.1 x.2
  left_inv x := by funext i; cases i using Fin.cases <;> simp
  right_inv x := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem combine_fractionalIdeals (n : ℕ)
    (I : Fin (n + 1) → FractionalIdeal R⁰ F) (hI : ∀ i, I i ≠ 0) :
    ∃ J : FractionalIdeal R⁰ F, J ≠ 0 ∧
      Nonempty ((∀ i, ↥(I i : Submodule R F)) ≃ₗ[R]
        ((Fin n → R) × ↥(J : Submodule R F))) := by
  induction n with
  | zero =>
    let tail := fun i : Fin 0 => ↥(I i.succ : Submodule R F)
    let _ : Unique ((i : Fin 0) → tail i) := uniqueOfSubsingleton 0
    let _ : Unique (Fin 0 → R) := uniqueOfSubsingleton 0
    exact ⟨I 0, hI 0, ⟨finPiSplit _ ≪≫ₗ LinearEquiv.prodUnique ≪≫ₗ
      LinearEquiv.uniqueProd.symm⟩⟩
  | succ n ih =>
    let M := ↥(I 0 : Submodule R F)
    obtain ⟨J, hJ, ⟨e⟩⟩ := ih (fun i => I i.succ) (fun i => hI i.succ)
    let N := ↥(J : Submodule R F)
    let L := ↥((I 0 * J : FractionalIdeal R⁰ F) : Submodule R F)
    let free := Fin n → R
    obtain ⟨e'⟩ := fractionalIdeal_prod (I 0) J (hI 0) hJ
    have hn : I 0 * J ≠ 0 := by
      intro hz
      apply hI 0
      calc
        I 0 = (I 0 * J) * J⁻¹ := by
          rw [mul_assoc, DedekindFractionalIdeals.mul_inv_cancel J hJ, mul_one]
        _ = 0 := by rw [hz, zero_mul]
    refine ⟨I 0 * J, hn, ⟨finPiSplit _ ≪≫ₗ (LinearEquiv.refl R M).prodCongr e ≪≫ₗ ?_⟩⟩
    exact (LinearEquiv.prodAssoc R M free N).symm ≪≫ₗ
      (LinearEquiv.prodComm R M free).prodCongr (LinearEquiv.refl R N) ≪≫ₗ
      LinearEquiv.prodAssoc R free M N ≪≫ₗ (LinearEquiv.refl R free).prodCongr e' ≪≫ₗ
      (LinearEquiv.prodAssoc R free R L).symm ≪≫ₗ
      (LinearEquiv.prodComm R free R).prodCongr (LinearEquiv.refl R L) ≪≫ₗ
      (finPiSplit (R := R) (fun _ : Fin (n + 1) => R)).symm.prodCongr (LinearEquiv.refl R L)

private theorem finrank_ideal (A : Ideal R) (hA : A ≠ ⊥) :
    Module.finrank R A = 1 := by
  have hle := LinearMap.finrank_le_finrank_of_injective A.injective_subtype
  rw [Module.finrank_self] at hle
  let _ : Nontrivial A := Submodule.nontrivial_iff_ne_bot.mpr hA
  have hpos : 0 < Module.finrank R A := Module.finrank_pos
  omega

private noncomputable def exteriorEquiv {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (n : ℕ) (e : M ≃ₗ[R] N) : (⋀[R]^n M) ≃ₗ[R] (⋀[R]^n N) :=
  LinearEquiv.ofLinearMap (exteriorPower.map n e.toLinearMap)
    (exteriorPower.map n e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp, e.comp_symm, exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp, e.symm_comp, exteriorPower.map_id])

private theorem exterior_torsionFree {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Projective R M] (n : ℕ) : Module.IsTorsionFree R (⋀[R]^n M) := by
  obtain ⟨i, hi⟩ := (Module.projective_def' (R := R) (P := M)).mp inferInstance
  let f := exteriorPower.map n i
  have hf : Function.Injective f := exteriorPower.map_injective _ hi
  exact Function.Injective.moduleIsTorsionFree f hf (map_smul f)

/-- The determinant of a free module with one ideal summand is the ideal. -/
private theorem exterior_ideal (n : ℕ) (A : Ideal R) (hA : A ≠ ⊥)
    [Module.Projective R A] :
    Nonempty ((⋀[R]^(n + 1) (A × (Fin n → R))) ≃ₗ[R] A) := by
  classical
  let M := A × (Fin n → R)
  let V := Fin (n + 1) → R
  let e : V ≃ₗ[R] R × (Fin n → R) := finPiSplit (fun _ => R)
  let f : M →ₗ[R] V := e.symm.toLinearMap.comp (A.subtype.prodMap LinearMap.id)
  have f_zero (x : M) : f x 0 = (x.1 : R) := rfl
  have f_succ (x : M) (i : Fin n) : f x i.succ = x.2 i := rfl
  obtain ⟨a, ha, ha0⟩ := A.ne_bot_iff.mp hA
  -- The embedding has a left inverse up to multiplication by a nonzero scalar.
  let s : V →ₗ[R] M :=
    ((LinearMap.toSpanSingleton R A ⟨a, ha⟩).prodMap (a • LinearMap.id)).comp e.toLinearMap
  have hsf : s.comp f = a • LinearMap.id := by
    apply LinearMap.ext
    intro x
    simp only [s, f, LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply,
      LinearMap.prodMap_apply, LinearMap.id_coe, id_eq, LinearMap.toSpanSingleton_apply,
      LinearMap.smul_apply]
    exact Prod.ext (Subtype.ext (mul_comm _ _)) rfl
  let _ : Module.IsTorsionFree R (⋀[R]^(n + 1) M) := exterior_torsionFree (n + 1)
  have hpower : exteriorPower.map (n + 1) (a • LinearMap.id (R := R) (M := M)) =
      a ^ (n + 1) • LinearMap.id := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro x
    simp only [LinearMap.compAlternatingMap_apply, exteriorPower.map_apply_ιMulti,
      LinearMap.smul_apply, LinearMap.id_coe, id_eq]
    change (exteriorPower.ιMulti R (n + 1)) (fun i => a • x i) =
      a ^ (n + 1) • (exteriorPower.ιMulti R (n + 1)) x
    simpa using (exteriorPower.ιMulti R (n + 1) (M := M)).map_smul_univ (fun _ => a) x
  have hf : Function.Injective (exteriorPower.map (n + 1) f) := by
    intro x y hxy
    have hxy' := congrArg (exteriorPower.map (n + 1) s) hxy
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← exteriorPower.map_comp, hsf, hpower] at hxy'
    exact ((isRegular_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero (n + 1) ha0))).isSMulRegular).eq_iff.mp hxy'
  let d : (⋀[R]^(n + 1) V) →ₗ[R] R :=
    exteriorPower.alternatingMapLinearEquiv Matrix.detRowAlternating
  have hd : Function.Injective d := by
    have hr : Module.finrank R (⋀[R]^(n + 1) V) = 1 := by
      rw [exteriorPower.finrank_eq, Module.finrank_pi, Fintype.card_fin, Nat.choose_self]
    obtain ⟨b⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hr
    have hb (r : R) : d (b r) = r * d (b 1) := by
      calc
        d (b r) = d (b (r • (1 : R))) := by simp
        _ = r * d (b 1) := by rw [map_smul, map_smul, smul_eq_mul]
    let rows : Fin (n + 1) → V := fun i j => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j
    let oneWedge := exteriorPower.ιMulti R (n + 1) rows
    have hd1 : d oneWedge = 1 := by
      dsimp only [d, oneWedge]
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      exact Matrix.det_one
    have hb0 : d (b 1) ≠ 0 := by
      intro hz
      have h := hb (b.symm oneWedge)
      rw [b.apply_symm_apply, hd1, hz, mul_zero] at h
      exact one_ne_zero h
    intro x y h
    obtain ⟨r, rfl⟩ := b.surjective x
    obtain ⟨t, rfl⟩ := b.surjective y
    rw [hb r, hb t] at h
    exact congrArg b (mul_left_injective₀ hb0 h)
  let alt := (Matrix.detRowAlternating (R := R) (n := Fin (n + 1))).compLinearMap f
  have halt (x : Fin (n + 1) → M) : alt x ∈ A := by
    let mat : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of (fun i => f (x i))
    change mat.det ∈ A
    rw [Matrix.det_succ_column_zero mat]
    apply A.sum_mem
    intro i _
    have hi : mat i 0 ∈ A := by
      change (x i).1.val ∈ A
      exact (x i).1.property
    rw [mul_comm _ (Matrix.det _)]
    exact A.mul_mem_left _ (A.mul_mem_left _ hi)
  let dA := exteriorPower.alternatingMapLinearEquiv (alt.codRestrict A halt)
  have hcomp : A.subtype.comp dA = d.comp (exteriorPower.map (n + 1) f) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro x
    simp [dA, d, alt, Function.comp_def]
  have hsurr : Function.Surjective dA := by
    intro x
    let rows : Fin (n + 1) → M := Fin.cases (x, 0) (fun i => (0, Pi.single i 1))
    refine ⟨exteriorPower.ιMulti R (n + 1) rows, Subtype.ext ?_⟩
    dsimp only [dA]
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    let mat : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of (fun i => f (rows i))
    change mat.det = (x : R)
    have hrows : mat = Matrix.diagonal (Fin.cons (x : R) 1) := by
      ext i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [mat, f_zero, f_succ, rows, Matrix.diagonal, Pi.single_apply, eq_comm]
    rw [hrows, Matrix.det_diagonal, Fin.prod_univ_succ]
    simp
  refine ⟨LinearEquiv.ofBijective dA ⟨?_, hsurr⟩⟩
  intro x y hxy
  apply hf
  apply hd
  change (d.comp (exteriorPower.map (n + 1) f)) x =
    (d.comp (exteriorPower.map (n + 1) f)) y
  rw [← hcomp]
  exact congrArg A.subtype hxy

/-- The Steinitz decomposition with the determinant given by the actual top exterior power. -/
theorem decomposition (R : Type u) (F : Type v) (P : Type w)
    [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] (h : 0 < genericRank R F P) :
    Nonempty (P ≃ₗ[R] ((Fin (genericRank R F P - 1) → R) × determinant R F P)) := by
  classical
  obtain ⟨⟨m, I, hI, hzero, ⟨e⟩⟩, _⟩ :=
    DedekindTorsionFreeModules.directSum_fractionalIdeals R F P
  cases m with
  | zero =>
    let _ : Subsingleton P := hzero.mp rfl
    rw [genericRank_eq_finrank, (Module.finrank_zero_iff (R := R)).mpr ‹_›] at h
    exact (Nat.lt_irrefl 0 h).elim
  | succ n =>
    obtain ⟨J, hJ, ⟨e'⟩⟩ := combine_fractionalIdeals n I hI
    let A := J.num
    let j : ↥(J : Submodule R F) ≃ₗ[R] A :=
      FractionalIdeal.equivNum (mem_nonZeroDivisors_iff_ne_zero.mp J.den.property)
    have hA : A ≠ ⊥ := by
      intro hA
      have hs : Subsingleton A := Submodule.subsingleton_iff_eq_bot.mpr hA
      exact hJ (FractionalIdeal.coeToSubmodule_eq_bot.mp
        (Submodule.subsingleton_iff_eq_bot.mp j.injective.subsingleton))
    let eP : P ≃ₗ[R] ((Fin n → R) × A) :=
      e ≪≫ₗ DirectSum.linearEquivFunOnFintype R _ _ ≪≫ₗ e' ≪≫ₗ
        (LinearEquiv.refl R _).prodCongr j
    have hr : genericRank R F P = n + 1 := by
      let eF := (LinearEquiv.baseChange R F _ _ eP).trans (TensorProduct.prodRight R F F (Fin n → R) A)
      change Module.finrank F (F ⊗[R] P) = n + 1
      rw [eF.finrank_eq, Module.finrank_prod]
      change genericRank R F (Fin n → R) + genericRank R F A = n + 1
      rw [genericRank_eq_finrank, genericRank_eq_finrank, Module.finrank_pi,
        Fintype.card_fin, finrank_ideal A hA]
    let _ : Module.Projective R ↥(J : Submodule R F) :=
      (DedekindFractionalIdeals.finite_projective J hJ).2
    let _ : Module.Projective R A := Module.Projective.of_equiv j
    obtain ⟨eA⟩ := exterior_ideal n A hA
    have detE : (⋀[R]^(n + 1) P) ≃ₗ[R] A :=
      exteriorEquiv (n + 1) (eP ≪≫ₗ LinearEquiv.prodComm R _ _) ≪≫ₗ eA
    change Nonempty (P ≃ₗ[R] ((Fin (genericRank R F P - 1) → R) × ⋀[R]^(genericRank R F P) P))
    rw [hr, Nat.add_sub_cancel]
    exact ⟨eP ≪≫ₗ (LinearEquiv.refl R _).prodCongr detE.symm⟩

end KTheoryFoundations.SteinitzDecomposition
