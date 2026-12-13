import Mathlib.Algebra.Category.ModuleCat.Biproducts
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgZero
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Koszul
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.KoszulZeroLocus
import Mathlib.LinearAlgebra.TensorProduct.Quotient

noncomputable section
open CategoryTheory AlgebraicGeometry DerivedFormalization AdvCommAlg.Koszul HomologicalComplex
open Specs.DerivedFormalization.Affine.KoszulZeroLocus
open Specs.DerivedFormalization.Affine.TensorResolutionComparison
open DerivedFormalization.Affine.KoszulZeroLocus
open scoped TensorProduct
universe u
namespace GeoVolumeTwo.DgZero
variable {k : Type u} [Field k] [CharZero k]
set_option maxHeartbeats 800000

namespace Chart
variable (C : Chart k)
omit [CharZero k] in
theorem hzero : C.truncation := by
  refine ⟨listForm_range _, ?_, ?_⟩
  · intro x
    rw [Koszul.eps, Ideal.Quotient.eq_zero_iff_mem, ← listForm_range]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨(exteriorPower.oneEquiv C.R C.V).symm v, ?_⟩
      apply (exteriorPower.zeroEquiv C.R C.V).injective
      rw [differential_one, LinearEquiv.apply_symm_apply]
      exact hv
    · rintro ⟨y, rfl⟩
      rw [differential_one]
      exact LinearMap.mem_range_self _ _
  · exact (Ideal.Quotient.mk_surjective).comp (exteriorPower.zeroEquiv C.R C.V).surjective

omit [CharZero k] in
theorem reduce_surj : Function.Surjective C.reduce :=
  (ExteriorAlgebra.baseChangeEquiv C.R C.V C.Q).surjective.comp
    (Algebra.TensorProduct.includeRight_surjective C.L Ideal.Quotient.mk_surjective)

omit [CharZero k] in
theorem reduce_scalar (a : C.R) :
    C.reduce (C.coeff a) = algebraMap C.Q C.Z (Ideal.Quotient.mk C.I a) := by
  change exteriorScalarMap C.Q (algebraMap C.R C.L a) = _
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply C.R C.Q]
  rfl

omit [CharZero k] in
theorem reduce_d (x : C.L) : C.reduce (C.d x) = 0 := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [contraction_scalar, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | ι_mul a e ha =>
    have he : C.form e ∈ C.I := C.hzero.1 ▸ LinearMap.mem_range_self C.form e
    rw [contraction_generator_mul, Algebra.smul_def, map_sub, map_mul, map_mul,
      ha, reduce_scalar, Ideal.Quotient.eq_zero_iff_mem.mpr he, map_zero,
      zero_mul, mul_zero, sub_zero]

omit [CharZero k] in
theorem restricted : C.restriction := by
  refine ⟨C.reduce_surj, C.reduce_d, ?_, fun n => ⟨exteriorPowerScalarEquiv C.Q n, fun _ => rfl⟩⟩
  intro n z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | tmul q y =>
    apply (exteriorPowerScalarEquiv C.Q n).injective
    rw [map_zero]
    apply Subtype.ext
    change ExteriorAlgebra.baseChangeEquiv C.R C.V C.Q (q ⊗ₜ[C.R] C.d y.val) = 0
    rw [exteriorBaseChange_tmul]
    exact (congrArg (q • ·) (C.reduce_d y.val)).trans (smul_zero _)

omit [CharZero k] in
theorem resolution (h : regular C) : QuasiIso (koszulCochainAugmentation C.a) := by
  rcases h with h|h
  · exact (Koszul.regular _ h).1
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_exactAt _ _ (Koszul.unit _ h i)]
  have : Subsingleton C.Q := Ideal.Quotient.subsingleton_iff.mpr h
  rw [exactAt_iff_isZero_homology]
  exact ((stalk C.R) ⋙ homologyFunctor _ _ i).map_isZero
    (ModuleCat.isZero_iff_subsingleton.mpr this : Limits.IsZero (ModuleCat.of C.R C.Q))

omit [CharZero k] in
theorem redLift {D : Chart k} (f : C.L →+* D.L) (ρ : C.R →+* D.R)
    (hf : ∀ a, f (C.coeff a) = D.coeff (ρ a)) (hi : Ideal.map ρ C.I = D.I) :
    ∃ g : C.Z →+* D.Z, ∀ x, g (C.reduce x) = D.reduce (f x) := by
  have hker : RingHom.ker C.reduce ≤ RingHom.ker (D.reduce.comp f) := by
    intro x hx
    have hx' : (1 : C.Q) ⊗ₜ[C.R] x = 0 :=
      (ExteriorAlgebra.baseChangeEquiv C.R C.V C.Q).injective
        ((RingHom.mem_ker.mp hx).trans (map_zero _).symm)
    have hm : x ∈ C.I • (⊤ : Submodule C.R C.L) := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      rw [← TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, hx', map_zero]
    change D.reduce (f x) = 0
    refine Submodule.smul_induction_on hm ?_ ?_
    · intro r hr y _
      have hr' : ρ r ∈ D.I := hi ▸ Ideal.mem_map_of_mem ρ hr
      rw [Algebra.smul_def, map_mul, hf, map_mul, reduce_scalar,
        Ideal.Quotient.eq_zero_iff_mem.mpr hr', map_zero, zero_mul]
    · intro x y hx hy; rw [map_add, map_add, hx, hy, add_zero]
  exact ⟨RingHom.liftOfSurjective C.reduce C.reduce_surj ⟨_, hker⟩, fun x =>
    DFunLike.congr_fun (RingHom.liftOfSurjective_comp C.reduce C.reduce_surj ⟨_, hker⟩) x⟩

end Chart

variable {X : SchemeOverRing k} (A : Atlas X) {i j l : A.J}
namespace Atlas
omit [CharZero k] in
theorem arrow (h : A.U j ≤ A.U i) :
    ∃ f : (A.c i).L →+* (A.c j).L,
    (∀ a, f ((A.c i).coeff a) = (A.c j).coeff (A.ρ h a)) ∧
    (∀ x, f ((A.c i).gen x) = (A.c j).gen (A.v h x)) ∧
    (∀ n, letI := (A.ρ h).toAlgebra
      ∃ e : (A.c j).R ⊗[(A.c i).R] Koszul.Power (A.c i).a n ≃ₗ[(A.c j).R]
        Koszul.Power (A.c j).a n, ∀ x : Koszul.Power (A.c i).a n,
      (e (1 ⊗ₜ[(A.c i).R] x)).val = f x.val) ∧
    Ideal.map (A.ρ h) (A.c i).I = (A.c j).I := by
  let := (A.ρ h).toAlgebra
  obtain ⟨e, he⟩ := A.linear h
  let f := (ExteriorAlgebra.map e.toLinearMap).toRingHom.comp
    (exteriorScalarMap (A.c j).R).toRingHom
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro a
    change ExteriorAlgebra.map e.toLinearMap (exteriorScalarMap (A.c j).R
      (algebraMap (A.c i).R (A.c i).L a)) = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply (A.c i).R (A.c j).R, AlgHom.commutes]
    rfl
  · intro x
    change ExteriorAlgebra.map e.toLinearMap (exteriorScalarMap (A.c j).R
      (ExteriorAlgebra.ι (A.c i).R x)) = _
    rw [exteriorScalarMap_generator, ExteriorAlgebra.map_apply_ι, LinearEquiv.coe_coe, he]
  · intro n
    let g := LinearEquiv.ofBijective (exteriorPower.map n e.toLinearMap)
      ⟨exteriorPower.map_injective e.symm.toLinearMap (by apply LinearMap.ext; intro z; exact e.symm_apply_apply z),
       exteriorPower.map_surjective e.surjective⟩
    refine ⟨(exteriorPowerScalarEquiv (A.c j).R n).trans g, fun x => ?_⟩
    exact exteriorPower.coe_map e.toLinearMap
      (exteriorPowerScalarEquiv (A.c j).R n (1 ⊗ₜ[(A.c i).R] x))
  · apply le_antisymm
    · apply Ideal.map_le_iff_le_comap.mpr
      intro r hr
      obtain ⟨x, rfl⟩ := show r ∈ LinearMap.range (A.c i).form by rw [(A.c i).hzero.1]; exact hr
      rw [Ideal.mem_comap, ← A.section_eq, ← (A.c j).hzero.1]
      exact LinearMap.mem_range_self _ _
    · rw [← (A.c j).hzero.1]
      rintro _ ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := e.surjective y
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
      | tmul r x =>
        rw [show r ⊗ₜ[(A.c i).R] x = r • ((1 : (A.c j).R) ⊗ₜ[(A.c i).R] x) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, he, map_smul, A.section_eq]
        apply Submodule.smul_mem
        apply Ideal.mem_map_of_mem
        rw [← (A.c i).hzero.1]
        exact LinearMap.mem_range_self _ _

omit [CharZero k] in
theorem descend : Nonempty (Descent A) := by
  choose f hs hv hg hi using fun i j (h : A.U j ≤ A.U i) => A.arrow h
  choose g hn using fun i j (h : A.U j ≤ A.U i) =>
    (A.c i).redLift (f i j h) (A.ρ h) (hs i j h) (hi i j h)
  have hid (i : A.J) (x : (A.c i).L) : f i i le_rfl x = x := by
    induction x using ExteriorAlgebra.induction with
    | algebraMap a =>
      have he : A.ρ (i := i) (j := i) le_rfl a = a := by
        apply (A.coord i).injective
        rw [A.res]
        simp
      rw [hs, he]
    | ι x => rw [hv, A.id]
    | mul x y hx hy => rw [map_mul, hx, hy]
    | add x y hx hy => rw [map_add, hx, hy]
  have hcomp (i j l : A.J) (h : A.U j ≤ A.U i) (p : A.U l ≤ A.U j) (x : (A.c i).L) :
      f j l p (f i j h x) = f i l (p.trans h) x := by
    induction x using ExteriorAlgebra.induction with
    | algebraMap a =>
      have he : A.ρ p (A.ρ h a) = A.ρ (p.trans h) a := by
        apply (A.coord l).injective
        rw [A.res, A.res, A.res, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
        rfl
      rw [hs, hs, hs, he]
    | ι x => rw [hv, hv, hv, A.comp]
    | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  refine ⟨⟨fun {i j} => f i j, fun {i j} => hs i j, fun {i j} => hv i j,
    fun {i j} => hg i j, ?_, hid, fun {i j l} => hcomp i j l, fun {i j} => hi i j,
    fun {i j} => g i j, fun {i j} => hn i j, ?_, ?_⟩⟩
  · intro i j h x
    induction x using CliffordAlgebra.left_induction with
    | algebraMap a => rw [hs, contraction_scalar, contraction_scalar, map_zero]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | ι_mul a x ha =>
      rw [map_mul, hv, contraction_generator_mul, contraction_generator_mul,
        map_sub, map_mul, hv, ha, A.section_eq, Algebra.smul_def, Algebra.smul_def, map_mul, hs]
  · intro i x
    obtain ⟨y, rfl⟩ := (A.c i).reduce_surj x
    rw [hn, hid]
  · intro i j l h p x
    obtain ⟨y, rfl⟩ := (A.c i).reduce_surj x
    rw [hn, hn, hn, hcomp]
end Atlas

open DerivedFormalization.Affine
open NonpositiveCDGA (ordinary ordinaryMap ordinaryFunctor)
open AdvCommAlg.Koszul.PolynomialExample
open private ordinaryHom_ext from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedAffineBaseChange
open private exteriorImage_coefficient exteriorImage_generator exteriorCochain_scalar exteriorCochain_monomial exteriorAugmentation_cochain
  exteriorCochainIso_apply exteriorImage_mul from
  MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.KoszulZeroLocus

/-- The polynomial resolution relative to an arbitrary affine chart. -/
theorem relativeResolution (R : CommAlgCat.{u} k) (r : ℕ) (P : polynomialKoszul R r) :
    ∃ H : PolynomialResolution R r, H.koszul = P := by
  have h : NonpositiveCDGA.DegreewiseSurjective P.augmentation ∧
      NonpositiveCDGA.IsQuasiIso P.augmentation := by
    cases subsingleton_or_nontrivial R with
    | inr h => exact augmentation_isResolution P (variableList_regular R r)
    | inl h =>
      let B := polynomial R r
      let a := variableList R r
      have : Subsingleton B := Module.subsingleton R B
      have z (M : ModuleCat.{u} B) : Limits.IsZero M :=
        ModuleCat.isZero_iff_subsingleton.mpr (Module.subsingleton B M)
      have hz (Y : CochainComplex (ModuleCat.{u} B) ℤ) :
          Limits.IsZero ((restrictCochains B).obj Y) := by
        apply Functor.map_isZero
        rw [Limits.IsZero.iff_id_eq_zero]
        apply HomologicalComplex.Hom.ext
        funext i
        exact (z (Y.X i)).eq_of_src _ _
      have h₁ := (hz (koszulCochain a)).of_iso P.cochain
      have h₂ := (hz ((stalk B).obj (ModuleCat.of B (B ⧸ listIdeal a)))).of_iso
        (quotientStalkIso B MvPolynomial.X).symm
      have : IsIso P.augmentation.chainMap := h₁.isIso h₂ _
      constructor
      · intro i
        exact (ModuleCat.epi_iff_surjective _).mp
          (inferInstance : Epi (P.augmentation.chainMap.f i))
      · change QuasiIso P.augmentation.chainMap
        infer_instance
  let c : quotientRing (R := MvPolynomial (Fin r) R) MvPolynomial.X ≃ₐ[k] R :=
    (quotientCoefficientsEquiv (A := R) (r := r)).restrictScalars k
  have hc (p : MvPolynomial (Fin r) R) :
      c (Ideal.Quotient.mk _ p) = MvPolynomial.eval (fun _ => 0) p :=
    quotientCoefficientsEquiv_mk p
  let G : quotientAlg (polynomial R r) MvPolynomial.X ≅ R := CommAlgCat.isoMk c
  let φ := ((ordinaryFunctor k) ⋙ NonpositiveCDGA.forgetComplex k).mapIso G
  refine ⟨⟨P, c, hc, ?_, ?_, ?_⟩, rfl⟩
  · rw [← Category.assoc, P.augmentation_base]
    exact ordinaryHom_ext hc
  · intro i
    exact ((ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi (φ.hom.f i))).comp (h.1 i)
  · change QuasiIso (P.augmentation.chainMap ≫ φ.hom)
    have : QuasiIso P.augmentation.chainMap := h.2
    have hφ : QuasiIso φ.hom := by infer_instance
    exact quasiIso_comp P.augmentation.chainMap φ.hom (hφ' := hφ)

theorem multiplicative (C : Chart k) : ∃ P : KoszulAlgebra C.R C.f, C.mult P := by
  obtain ⟨ε, hε, -⟩ := exists_exterior_augmentation C.R C.f
  refine ⟨⟨exteriorAlgebra C.R C.f, exteriorBase C.R C.f, exteriorPresentation C.R C.f,
    exterior_d_generator C.R C.f, exteriorCochainIso C.R C.f, exteriorCochain_scalar C.R C.f,
    exteriorCochain_monomial C.R C.f, ε, hε, exteriorAugmentation_cochain C.R C.f ε hε⟩, ?_⟩
  have he (p : ℕ) (z : (exteriorAlgebra C.R C.f).complex.X (-(p : ℤ))) :
      (koszulCochainTermIso C.a p).hom ((exteriorCochainIso C.R C.f).hom.f (-(p : ℤ)) z) =
        exteriorTermEquiv C.R C.f p z := exteriorCochainIso_apply C.R C.f p z
  refine ⟨?_, ?_, ?_⟩
  · intro a
    dsimp only
    rw [he]
    exact exteriorImage_coefficient C.R C.f a
  · intro i
    dsimp only
    rw [he, Chart.b, Module.Basis.reindex_apply]
    exact exteriorImage_generator C.R C.f i
  intro m n x y
  dsimp only
  rw [he, he, he]
  exact exteriorImage_mul C.R C.f x y

namespace Chart
variable (C D : Chart k)
omit [CharZero k]
theorem form_b (i : Fin C.r) : C.form (C.b i) = C.f i := by
  rw [b, Module.Basis.reindex_apply, listForm_basis]
  simp

theorem extend_b (i : Fin C.r) : C.extend (C.b i) = C.total.b i :=
  C.b.constr_basis C.R _ i

theorem inductionV (p : C.V → Prop) (hb : ∀ i, p (C.b i))
    (hz : p 0) (ha : ∀ x y, p x → p y → p (x+y))
    (hs : ∀ (a : C.R) x, p x → p (a • x)) (x : C.V) : p x := by
  have hx : x ∈ Submodule.span C.R (Set.range C.b) := by rw [C.b.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨i,rfl⟩ := h; exact hb i
  | zero => exact hz
  | add x y _ _ h g => exact ha x y h g
  | smul a x _ h => exact hs a x h

theorem makeArrow (ρ : C.R →+* D.R) (y : Fin C.r → D.V)
    (hy : ∀ i, D.form (y i) = ρ (C.f i)) :
    ∃ f : C.Arrow D ρ, ∀ i, f.map (C.gen (C.b i)) = D.gen (y i) := by
  let := ρ.toAlgebra
  let e := (C.b.baseChange D.R).constr D.R y
  let f := (ExteriorAlgebra.map e).toRingHom.comp (exteriorScalarMap D.R).toRingHom
  have hs (a : C.R) : f (C.coeff a) = D.coeff (ρ a) := by
    change ExteriorAlgebra.map e (exteriorScalarMap D.R (algebraMap C.R C.L a)) = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply C.R D.R, AlgHom.commutes]
    rfl
  have hv (x : C.V) : f (C.gen x) = D.gen (e (1 ⊗ₜ[C.R] x)) := by
    change ExteriorAlgebra.map e (exteriorScalarMap D.R (ExteriorAlgebra.ι C.R x)) = _
    rw [exteriorScalarMap_generator, ExteriorAlgebra.map_apply_ι]
  have he (i) : e (1 ⊗ₜ[C.R] C.b i) = y i := by
    rw [← Module.Basis.baseChange_apply]
    exact Module.Basis.constr_basis _ _ _ _
  have hd (x : C.V) : D.form (e (1 ⊗ₜ[C.R] x)) = ρ (C.form x) := by
    induction x using C.inductionV with
    | hb i => rw [he, hy, form_b]
    | hz => simp
    | ha x y hx hy => rw [TensorProduct.tmul_add,map_add,map_add,hx,hy,map_add,map_add]
    | hs a x hx =>
      erw [← TensorProduct.smul_tmul, show a • (1 : D.R) = ρ a • (1 : D.R) by rfl, ← TensorProduct.smul_tmul',
        map_smul, map_smul, hx, map_smul, smul_eq_mul, smul_eq_mul, map_mul]
  refine ⟨⟨f, hs, fun x => ⟨_, hv x⟩, ?_⟩, fun i => (hv _).trans (congrArg D.gen (he i))⟩
  intro z
  induction z using CliffordAlgebra.left_induction with
  | algebraMap a => rw [hs, contraction_scalar, contraction_scalar, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | ι_mul a x ha =>
    rw [map_mul, hv, contraction_generator_mul, contraction_generator_mul,
      map_sub, map_mul, hv, ha, hd, Algebra.smul_def, Algebra.smul_def, map_mul, hs]

theorem extL {B : Type u} [Ring B] (f g : C.total.L →+* B)
    (hs : ∀ a, f (C.total.coeff a) = g (C.total.coeff a))
    (hv : ∀ x, f (C.total.gen (C.extend x)) = g (C.total.gen (C.extend x)))
    (z : C.total.L) : f z = g z := by
  induction z using ExteriorAlgebra.induction with
  | algebraMap a => exact hs a
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | mul x y hx hy => rw [map_mul,map_mul,hx,hy]
  | ι x =>
    induction x using C.total.inductionV with
    | hb i => rw [← C.extend_b]; exact hv _
    | hz => simp
    | ha x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | hs a x hx => rw [map_smul, Algebra.smul_def,map_mul,map_mul,hs,hx]

end Chart
namespace Atlas
variable {X : SchemeOverRing k} (A : Atlas X) {i j l : A.J}
omit [CharZero k]

theorem rho_id (i : A.J) (a : (A.c i).R) : A.ρ (i:=i) (j:=i) le_rfl a = a := by
  apply (A.coord i).injective
  rw [A.res]
  simp

theorem rho_comp (h : A.U j ≤ A.U i) (p : A.U l ≤ A.U j) (a : (A.c i).R) :
    A.ρ p (A.ρ h a) = A.ρ (p.trans h) a := by
  apply (A.coord l).injective
  rw [A.res, A.res, A.res, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem v_add (h : A.U j ≤ A.U i) (x y) : A.v h (x+y) = A.v h x + A.v h y := by
  let := (A.ρ h).toAlgebra
  obtain ⟨e,he⟩ := A.linear h
  rw [← he,← he,← he, TensorProduct.tmul_add,map_add]

theorem v_smul (h : A.U j ≤ A.U i) (a : (A.c i).R) (x) :
    A.v h (a • x) = A.ρ h a • A.v h x := by
  let := (A.ρ h).toAlgebra
  obtain ⟨e,he⟩ := A.linear h
  erw [← he,← he,← TensorProduct.smul_tmul,
    show a • (1 : (A.c j).R) = A.ρ h a • (1 : (A.c j).R) by rfl,
    ← TensorProduct.smul_tmul',map_smul]

end Atlas
namespace Chart
variable (C : Chart k)
omit [CharZero k]

theorem extend_smul (a : C.R) (x) :
    C.extend (a • x) = (MvPolynomial.C a : C.total.R) • C.extend x := by
  rw [map_smul]
  funext i
  exact Algebra.smul_def a (C.extend x i)

theorem pullback : ∃ f : C.total.Arrow C C.ev, ∀ x,
    f.map (C.total.gen (C.extend x)) = C.gen x := by
  obtain ⟨f,hf⟩ := C.total.makeArrow C C.ev C.b fun i =>
    (C.form_b i).trans (MvPolynomial.eval_X i).symm
  refine ⟨f, fun x => ?_⟩
  induction x using C.inductionV with
  | hb i => rw [C.extend_b,hf]
  | hz => simp
  | ha x y hx hy => rw [map_add,map_add,map_add,hx,hy,map_add]
  | hs a x hx =>
    rw [C.extend_smul,map_smul,Algebra.smul_def,map_mul,f.scalar,hx,
      show C.ev (MvPolynomial.C a) = a from MvPolynomial.eval_C _,map_smul,Algebra.smul_def]

abbrev t (x : C.V) := C.total.form (C.extend x)
theorem t_b (i) : C.t (C.b i) = MvPolynomial.X i := by
  rw [t,extend_b,form_b]

theorem eval_t (x) : C.ev (C.t x) = C.form x ∧ C.origin (C.t x) = 0 := by
  induction x using C.inductionV with
  | hb i => rw [t_b,form_b]; exact ⟨MvPolynomial.eval_X _,MvPolynomial.eval_X _⟩
  | hz => simp [t]
  | ha x y hx hy =>
    rw [show C.t (x+y) = C.t x + C.t y by simp [t],map_add,map_add,hx.1,hy.1,
      map_add,hx.2,hy.2,add_zero]
    exact ⟨rfl,rfl⟩
  | hs a x hx =>
    rw [show C.t (a • x) = MvPolynomial.C a * C.t x by rw [t,extend_smul,map_smul]; rfl,
      map_mul,map_mul,hx.1,hx.2,mul_zero,map_smul]
    exact ⟨congrArg (· * C.form x) (MvPolynomial.eval_C a),rfl⟩

end Chart

namespace Atlas
variable {X : SchemeOverRing k} (A : Atlas X) {i j l : A.J}
omit [CharZero k]

def poly (h : A.U j ≤ A.U i) : (A.c i).total.R →+* (A.c j).total.R :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (A.ρ h))
    (fun n => (A.c j).t (A.v h ((A.c i).b n)))

theorem poly_C (h : A.U j ≤ A.U i) (a) :
    A.poly h (MvPolynomial.C a) = MvPolynomial.C (A.ρ h a) :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem v_zero (h : A.U j ≤ A.U i) : A.v h 0 = 0 := by
  simpa using A.v_smul h 0 0

theorem poly_t (h : A.U j ≤ A.U i) (x) :
    A.poly h ((A.c i).t x) = (A.c j).t (A.v h x) := by
  induction x using (A.c i).inductionV with
  | hb n => rw [Chart.t_b]; simp [poly]
  | hz => simp [Chart.t,A.v_zero]
  | ha x y hx hy =>
    unfold Chart.t at *
    rw [map_add,map_add,map_add,hx,hy,A.v_add,map_add,map_add]
  | hs a x hx =>
    unfold Chart.t at *
    rw [Chart.extend_smul,map_smul,smul_eq_mul,map_mul,A.poly_C,hx,A.v_smul,
      Chart.extend_smul,map_smul,smul_eq_mul]

theorem lifting (h : A.U j ≤ A.U i) :
    ∃ f : (A.c i).total.Arrow (A.c j).total (A.poly h), ∀ x,
    f.map ((A.c i).total.gen ((A.c i).extend x)) =
      (A.c j).total.gen ((A.c j).extend (A.v h x)) := by
  obtain ⟨f,hf⟩ := (A.c i).total.makeArrow (A.c j).total (A.poly h)
    (fun n => (A.c j).extend (A.v h ((A.c i).b n))) (fun n => by
      have e := A.poly_t h ((A.c i).b n)
      rw [Chart.t_b] at e
      exact e.symm)
  refine ⟨f,fun x => ?_⟩
  induction x using (A.c i).inductionV with
  | hb n => rw [Chart.extend_b,hf]
  | hz => simp [A.v_zero]
  | ha x y hx hy =>
    rw [map_add,map_add,map_add,hx,hy,A.v_add,map_add,map_add]
  | hs a x hx =>
    rw [Chart.extend_smul,map_smul,Algebra.smul_def,map_mul,f.scalar,A.poly_C,hx,A.v_smul,
      Chart.extend_smul,map_smul,Algebra.smul_def]

theorem diagram (D : Descent A) : Nonempty (Diagram A D) := by
  choose f hf using fun i => (A.c i).pullback
  choose g hg using fun i j (h : A.U j ≤ A.U i) => A.lifting h
  have hz {i j} (h : A.U j ≤ A.U i) :
      (A.c j).origin.comp (A.poly h) = (A.ρ h).comp (A.c i).origin := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp only [RingHom.comp_apply,A.poly_C,Chart.origin,MvPolynomial.eval_C]
    · intro n
      rw [RingHom.comp_apply,← (A.c i).t_b,A.poly_t,(Chart.eval_t _ _).2,
        RingHom.comp_apply,(Chart.eval_t _ _).2,map_zero]
  have he {i j} (h : A.U j ≤ A.U i) :
      (A.c j).ev.comp (A.poly h) = (A.ρ h).comp (A.c i).ev := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp only [RingHom.comp_apply,A.poly_C,Chart.ev,MvPolynomial.eval_C]
    · intro n
      rw [RingHom.comp_apply,← (A.c i).t_b,A.poly_t,(Chart.eval_t _ _).1,
        RingHom.comp_apply,(Chart.eval_t _ _).1,A.section_eq]
  refine ⟨⟨f,hf,fun {_ _} => A.poly, fun {_ _} => A.poly_C,fun {_ _} => A.poly_t,
    fun {_ _} h => DFunLike.congr_fun (hz h), fun {_ _} h => DFunLike.congr_fun (he h),
    fun {i j} => g i j, fun {i j} => hg i j, ?_, ?_, ?_⟩⟩
  · intro i j h
    apply (A.c i).extL ((f j).map.comp (g i j h).map) ((D.map h).comp (f i).map)
    · intro a
      rw [RingHom.comp_apply,RingHom.comp_apply,Chart.Arrow.scalar,Chart.Arrow.scalar,Chart.Arrow.scalar,D.scalar]
      exact congrArg (A.c j).coeff (DFunLike.congr_fun (he h) a)
    · intro x; simp only [RingHom.comp_apply,hg,hf,D.generator]
  · intro i
    have ep : A.poly (i:=i) (j:=i) le_rfl = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro a; rw [A.poly_C,A.rho_id]; rfl
      · intro n; rw [← (A.c i).t_b,A.poly_t,A.id]; rfl
    apply (A.c i).extL (g i i le_rfl).map (RingHom.id _)
    · intro a; rw [Chart.Arrow.scalar,ep]; rfl
    · intro x; rw [hg,A.id]; rfl
  · intro i j l h p
    have ep : (A.poly p).comp (A.poly h) = A.poly (p.trans h) := by
      apply MvPolynomial.ringHom_ext
      · intro a; rw [RingHom.comp_apply,A.poly_C,A.poly_C,A.rho_comp,A.poly_C]
      · intro n; rw [RingHom.comp_apply,← (A.c i).t_b,A.poly_t,A.poly_t,A.comp,A.poly_t]
    apply (A.c i).extL ((g j l p).map.comp (g i j h).map) (g i l (p.trans h)).map
    · intro a
      rw [RingHom.comp_apply,Chart.Arrow.scalar,Chart.Arrow.scalar,Chart.Arrow.scalar]
      exact congrArg (A.c l).total.coeff (DFunLike.congr_fun ep a)
    · intro x; rw [RingHom.comp_apply,hg,hg,A.comp,hg]
end Atlas

namespace Frame
open Scheme.Modules CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
variable {Y : Scheme.{u}} (E : Y.Modules)
omit [CharZero k]

abbrev O (U : Y.Opens) := (SheafOfModules.unit Y.ringCatSheaf).over U
abbrev family (U : Y.Opens) (r : ℕ) := fun _ : Fin r => O (Y:=Y) U

local instance (U : Y.Opens) (r : ℕ) : HasBiproduct (family (Y:=Y) U r) := HasBiproduct.of_hasCoproduct _
theorem frameIso (U : Y.Opens) (r : ℕ)
    (a : E.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin r))) :
    Nonempty (SheafOfModules.over E U ≅ ⨁ family (Y:=Y) U r) := by
  let F := (overEquiv U).functor
  let b := (overFunctorEquiv U).app (SheafOfModules.unit Y.ringCatSheaf) ≪≫ restrictUnitIso U.ι
  let c := SheafOfModules.mapFreeIso F (ULift.{u} (Fin r)) b.symm
  exact ⟨F.preimageIso ((overFunctorEquiv U).app E ≪≫ a ≪≫ c) ≪≫
    Sigma.reindex Equiv.ulift (family U r) ≪≫ (biproduct.isoCoproduct _).symm⟩

variable {E} {U : Y.Opens} {r : ℕ}
  (a : SheafOfModules.over E U ≅ ⨁ family (Y:=Y) U r)
include a

def coords {V : Y.Opens} (h : V ≤ U) :
    Γ(E,V) ≃ₗ[Γ(Y,V)] (Fin r → Γ(Y,V)) := by
  let F := SheafOfModules.evaluation.{u} (Y.ringCatSheaf.over U) (.op (Over.mk (homOfLE h)))
  let : F.Additive := ⟨rfl⟩
  let b := F.mapIso a ≪≫ F.mapBiproduct (family U r) ≪≫ ModuleCat.biproductIsoPi _
  exact b.toLinearEquiv

theorem coords_apply {V : Y.Opens} (h : V ≤ U) (x : Γ(E,V)) (i : Fin r) :
    coords a h x i =
      ((a.hom ≫ biproduct.π _ i).val.app (.op (Over.mk (homOfLE h)))) x := by
  let F := SheafOfModules.evaluation.{u} (Y.ringCatSheaf.over U) (.op (Over.mk (homOfLE h)))
  let : F.Additive := ⟨rfl⟩
  let f := family (Y:=Y) U r
  let b := F.mapIso a ≪≫ F.mapBiproduct f ≪≫ ModuleCat.biproductIsoPi _
  have hb : b.hom ≫ ((ModuleCat.biproductIsoPi (F.obj ∘ f)).inv ≫ biproduct.π _ i) =
      F.map (a.hom ≫ biproduct.π _ i) := by
    simp only [b, Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc, CategoryTheory.Functor.mapBiproduct_hom, Functor.mapIso_hom, Functor.map_comp]
    exact congrArg (F.map a.hom ≫ ·) (biproduct.lift_π (f := F.obj ∘ f) (fun j => F.map (biproduct.π f j)) i)
  rw [ModuleCat.biproductIsoPi_inv_comp_π] at hb
  exact ConcreteCategory.congr_hom hb x

theorem enough (V : Y.Opens) (ha : IsAffineOpen V) (h : V ≤ U) :
    ∃ i : Frame E, i.U = V := by
  refine ⟨⟨V,ha,r,fun {_} g => coords a (g.trans h),?_⟩,rfl⟩
  intro W Z p q x i
  rw [coords_apply,coords_apply]
  let g : Over.mk (homOfLE (q.trans (p.trans h))) ⟶ Over.mk (homOfLE (p.trans h)) :=
    Over.homMk (homOfLE q)
  exact ConcreteCategory.congr_hom ((a.hom ≫ biproduct.π _ i).val.naturality g.op) x

omit a in
theorem cover (hf : IsFiniteLocallyFree E) (W : Y.Opens) (x : Y) (hx : x ∈ W) :
    ∃ i : Frame E, x ∈ i.U ∧ i.U ≤ W := by
  obtain ⟨U,hxU,r,⟨e⟩⟩ := hf x
  obtain ⟨a⟩ := frameIso E U r e
  obtain ⟨V,ha,hxV,h⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show x ∈ U ⊓ W from ⟨hxU,hx⟩)
  obtain ⟨i,rfl⟩ := enough a V ha (h.trans inf_le_left)
  exact ⟨i,hxV,h.trans inf_le_right⟩
end Frame

namespace Frame
set_option backward.isDefEq.respectTransparency false
variable {X : SchemeOverRing k} {E : X.left.Modules} (s : Γ(E,⊤))
  (i : Frame E) {j l : Frame E}
omit [CharZero k]

abbrev chart : Chart k :=
  letI := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appTop ≫
    X.left.presheaf.map (homOfLE (show i.U ≤ ⊤ from le_top)).op).hom.toAlgebra
  ⟨CommAlgCat.of k Γ(X.left,i.U), i.r, i.values s⟩

def db {V : X.left.Opens} (h : V ≤ i.U) :
    Module.Basis (Fin i.r) Γ(X.left,V) (Module.Dual Γ(X.left,V) Γ(E,V)) :=
  (Pi.basisFun Γ(X.left,V) (Fin i.r)).dualBasis.map (i.e h).dualMap

theorem db_apply {V : X.left.Opens} (h : V ≤ i.U) (n : Fin i.r) (x : Γ(E,V)) :
    i.db h n x = i.e h x n := by
  change (Pi.basisFun Γ(X.left,V) (Fin i.r)).toDual
    (Pi.basisFun Γ(X.left,V) (Fin i.r) n) (i.e h x) = _
  rw [Module.Basis.toDual_apply_right,Pi.basisFun_repr]

def dual : (i.chart s).V ≃ₗ[Γ(X.left,i.U)] Module.Dual Γ(X.left,i.U) Γ(E,i.U) :=
  (i.chart s).b.equiv (i.db le_rfl) (Equiv.refl _)

theorem dual_eval (x : (i.chart s).V) :
    i.dual s x (E.presheaf.map (homOfLE le_top).op s) = (i.chart s).form x := by
  induction x using (i.chart s).inductionV with
  | hb n =>
    rw [dual,Module.Basis.equiv_apply,db_apply,Chart.form_b]
    rfl
  | hz => simp
  | ha x y hx hy => rw [map_add,LinearMap.add_apply,hx,hy,map_add]
  | hs a x hx => rw [map_smul,LinearMap.smul_apply,hx,map_smul]

variable {i}
abbrev res (h : j.U ≤ i.U) : (i.chart s).R →+* (j.chart s).R :=
  (X.left.presheaf.map (homOfLE h).op).hom

def transition (h : j.U ≤ i.U) :
    letI := (res s h).toAlgebra
    (j.chart s).R ⊗[(i.chart s).R] (i.chart s).V ≃ₗ[(j.chart s).R] (j.chart s).V :=
  let := (res s h).toAlgebra
  (((i.chart s).b.baseChange (j.chart s).R).equiv (i.db h) (Equiv.refl _)).trans
    (j.dual s).symm

def changeFrame (h : j.U ≤ i.U) (x : (i.chart s).V) : (j.chart s).V :=
  let := (res s h).toAlgebra
  transition s h (1 ⊗ₜ[(i.chart s).R] x)

theorem natural (h : j.U ≤ i.U) (x : (i.chart s).V) (y : Γ(E,i.U)) :
    j.dual s (changeFrame s h x) (E.presheaf.map (homOfLE h).op y) =
      res s h (i.dual s x y) := by
  let := (res s h).toAlgebra
  unfold changeFrame
  induction x using (i.chart s).inductionV with
  | hb n =>
    rw [transition,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
      ← Module.Basis.baseChange_apply,Module.Basis.equiv_apply,db_apply,
      dual,Module.Basis.equiv_apply,db_apply]
    exact i.nat le_rfl h y n
  | hz => simp
  | ha x z hx hz =>
    rw [TensorProduct.tmul_add,map_add,map_add,LinearMap.add_apply,hx,hz,
      map_add,LinearMap.add_apply,map_add]
  | hs a x hx =>
    erw [← TensorProduct.smul_tmul,
      show a • (1 : (j.chart s).R) = res s h a • (1 : (j.chart s).R) by rfl,
      ← TensorProduct.smul_tmul',map_smul,map_smul,LinearMap.smul_apply,hx,
      map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,map_mul]

theorem detect (h : j.U ≤ i.U) {x z : (j.chart s).V}
    (he : ∀ y : Γ(E,i.U), j.dual s x (E.presheaf.map (homOfLE h).op y) =
      j.dual s z (E.presheaf.map (homOfLE h).op y)) : x = z := by
  apply (j.dual s).injective
  apply ((Pi.basisFun Γ(X.left,j.U) (Fin i.r)).map (i.e h).symm).ext
  intro n
  let y := (i.e le_rfl).symm (Pi.basisFun Γ(X.left,i.U) (Fin i.r) n)
  have hy : (i.e h).symm (Pi.basisFun Γ(X.left,j.U) (Fin i.r) n) =
      E.presheaf.map (homOfLE h).op y := by
    apply (i.e h).injective
    rw [LinearEquiv.apply_symm_apply]
    funext m
    rw [i.nat le_rfl h,show i.e le_rfl y = _ from LinearEquiv.apply_symm_apply _ _]
    simp [Pi.basisFun_apply,Pi.single_apply,apply_ite]
    split <;> simp_all
  rw [Module.Basis.map_apply,hy]
  exact he y

theorem realize (hf : IsFiniteLocallyFree E) : ∃ A : Atlas X, Realizes A E s := by
  have sec {i j : Frame E} (h : j.U ≤ i.U) (x) :
      (j.chart s).form (changeFrame s h x) = res s h ((i.chart s).form x) := by
    rw [← dual_eval,← dual_eval,← natural s h x,← ConcreteCategory.comp_apply,
      ← Functor.map_comp]
    rfl
  have ident (i : Frame E) (x) : changeFrame s (i:=i) (j:=i) le_rfl x = x := by
    apply detect s (i:=i) le_rfl
    intro y
    rw [natural]
    simp [res]
  have comp {i j l : Frame E} (h : j.U ≤ i.U) (p : l.U ≤ j.U) (x) :
      changeFrame s p (changeFrame s h x) = changeFrame s (p.trans h) x := by
    apply detect s (p.trans h)
    intro y
    rw [natural s (p.trans h)]
    have eq : E.presheaf.map (homOfLE (p.trans h)).op y =
        E.presheaf.map (homOfLE p).op (E.presheaf.map (homOfLE h).op y) := by
      rw [← ConcreteCategory.comp_apply,← Functor.map_comp]; rfl
    rw [eq,natural,natural]
    exact (ConcreteCategory.congr_hom (X.left.presheaf.map_comp
      (homOfLE h).op (homOfLE p).op).symm _)
  let A : Atlas X :=
    { J := Frame E
      U := Frame.U
      affine := Frame.affine
      basis := cover hf
      c := chart s
      coord := fun _ => RingEquiv.refl _
      over := fun _ _ => rfl
      ρ := fun {_ _} => res s
      res := fun _ _ => rfl
      v := fun {_ _} => changeFrame s
      linear := fun h => ⟨transition s h,fun _ => rfl⟩
      section_eq := sec
      id := ident
      comp := comp }
  exact ⟨A,⟨fun i => (dual s i).toEquiv, fun i => map_add (dual s i),
    fun i => map_smul (dual s i),dual_eval s,fun {_ _} => natural s⟩,fun h => h⟩
end Frame

open DerivedFormalization.Affine
open private tensorIsPushout from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedAffineBaseChange
namespace Chart
variable (C : Chart k) (P : KoszulAlgebra C.R C.f)

theorem image_add (n : ℕ) (x y) :
    C.image P n (x+y) = C.image P n x + C.image P n y := by
  unfold image
  rw [map_add]
  exact congrArg (fun z : Koszul.Power C.a n => z.val) ((koszulCochainTermIso C.a n).hom.hom.map_add _ _)

theorem image_induction (n : ℕ)
    (p : P.obj.complex.X (-(n : ℤ)) → Prop)
    (hmon : ∀ s, p (P.obj.mul 0 _ _ (zero_add _) (P.base.chainMap.f 0 (1 : C.R))
      (orderedProduct P.obj P.generator n s)))
    (hz : p 0) (ha : ∀ x y, p x → p y → p (x+y))
    (hs : ∀ (a : C.R) x, p x →
      p (P.obj.mul 0 _ _ (zero_add _) (P.base.chainMap.f 0 a) x))
    (x : P.obj.complex.X (-(n : ℤ))) : p x := by
  let t : P.obj.complex.X (-(n : ℤ)) → Koszul.Power C.a n :=
    fun y => (koszulCochainTermIso C.a n).hom (P.cochain.hom.f _ y)
  have hi : Function.Injective t :=
    (ConcreteCategory.bijective_of_isIso (koszulCochainTermIso C.a n).hom).1.comp
      (ConcreteCategory.bijective_of_isIso (P.cochain.hom.f _)).1
  suffices h : ∃ y, p y ∧ t y = t x by
    obtain ⟨y,hy,e⟩ := h
    exact hi e ▸ hy
  have h : t x ∈ Submodule.span C.R (exteriorPower.ιMulti C.R n ''
      {a | Set.range a ⊆ Set.range C.b}) := by
    rw [exteriorPower.ιMulti_span_of_span _ _ _ C.b.span_eq]; trivial
  generalize t x = z at *
  induction h using Submodule.span_induction with
  | mem z h =>
    obtain ⟨v,hv,rfl⟩ := h
    choose s he using fun i => show ∃ j, C.b j = v i from hv (Set.mem_range_self i)
    refine ⟨_,hmon s,?_⟩
    have hm := P.monomial n s 1
    rw [one_smul] at hm
    refine hm.trans ?_
    unfold coordinateWedge
    congr 1
    funext j
    rw [← he j,b,Module.Basis.reindex_apply]
    rfl
  | zero =>
    refine ⟨_,hz,?_⟩
    apply Subtype.ext
    change C.image P n 0 = 0
    simp [image]
    exact (koszulCochainTermIso C.a n).hom.hom.map_zero
  | add z w _ _ h g =>
    obtain ⟨y,hy,rfl⟩ := h
    obtain ⟨y',hy',rfl⟩ := g
    exact ⟨_,ha _ _ hy hy',Subtype.ext (C.image_add P n y y')⟩
  | smul a z _ h =>
    obtain ⟨y,hy,rfl⟩ := h
    refine ⟨_,hs a y hy,?_⟩
    apply Subtype.ext
    exact congrArg (fun z : Koszul.Power C.a n => z.val) ((congrArg (koszulCochainTermIso C.a n).hom.hom (P.cochain_scalar _ a y)).trans ((koszulCochainTermIso C.a n).hom.hom.map_smul _ _))


theorem image_scalar (n : ℕ) (a : C.R) (x) :
    C.image P n (P.obj.mul 0 _ _ (zero_add _) (P.base.chainMap.f 0 a) x) =
      C.coeff a * C.image P n x := by
  rw [← Algebra.smul_def]
  exact congrArg (fun z : Koszul.Power C.a n => z.val)
    ((congrArg (koszulCochainTermIso C.a n).hom.hom (P.cochain_scalar _ a x)).trans
      ((koszulCochainTermIso C.a n).hom.hom.map_smul _ _))

theorem image_mon (n : ℕ) (s : Fin n → Fin C.r) :
    C.image P n (P.obj.mul 0 _ _ (zero_add _) (P.base.chainMap.f 0 (1 : C.R))
      (orderedProduct P.obj P.generator n s)) =
      ExteriorAlgebra.ιMulti C.R n (C.b ∘ s) := by
  have hm := P.monomial n s 1
  rw [one_smul] at hm
  refine (congrArg (fun z : Koszul.Power C.a n => z.val) hm).trans ?_
  rw [coordinateWedge,exteriorPower.ιMulti_apply_coe]
  congr 1
  funext j
  rw [Function.comp_apply,b,Module.Basis.reindex_apply]
  rfl

theorem tensor_pull {T : Specs.DerivedFormalization.Affine.Tensor.ModuleTensor.{u,u} k}
    (S : CoproductModel T) (H : PolynomialResolution C.R C.r) :
    C.tensorPull S H P := by
  obtain ⟨e,he,hg⟩ := tensorComparison S H.koszul C.evalMap P (fun i => MvPolynomial.aeval_X C.f i)
  refine ⟨e,he,hg,?_⟩
  intro f hf n x
  let B := H.koszul
  let m := S.inl B.base C.evalMap ≫ e.hom
  have hb : B.base ≫ m = C.evalMap ≫ P.base := by
    rw [← he,← Category.assoc,(tensorIsPushout S B.base C.evalMap).w,Category.assoc]
  have hbase (a : C.total.R) :
      m.chainMap.f 0 (B.base.chainMap.f 0 a) = P.base.chainMap.f 0 (C.ev a) := by
    have h := congrArg (fun g : NonpositiveCDGA.ordinary C.total.R ⟶ P.obj => g.chainMap.f 0 a) hb
    change m.chainMap.f 0 (B.base.chainMap.f 0 a) =
      P.base.chainMap.f 0 (MvPolynomial.aeval C.f a) at h
    rw [MvPolynomial.aeval_eq_eval] at h
    exact h
  have hw (q : ℕ) (s : Fin q → Fin C.r) :
      m.chainMap.f (-(q : ℤ)) (orderedProduct B.obj B.generator q s) =
        orderedProduct P.obj P.generator q s := by
    induction q with
    | zero => exact m.map_one
    | succ q ih =>
      rw [orderedProduct,orderedProduct,m.map_mul,ih]
      rw [show m.chainMap.f (-1) (B.generator (s 0)) = P.generator (s 0) from hg _]
  have hv (q : ℕ) (s : Fin q → Fin C.r) :
      f.map (ExteriorAlgebra.ιMulti C.total.R q (C.total.b ∘ s)) =
        ExteriorAlgebra.ιMulti C.R q (C.b ∘ s) := by
    induction q with
    | zero => rw [ExteriorAlgebra.ιMulti_zero_apply,ExteriorAlgebra.ιMulti_zero_apply,map_one]
    | succ q ih =>
      rw [ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.ιMulti_succ_apply,map_mul,
        Function.comp_apply,← C.extend_b,hf]
      exact congrArg (C.gen (C.b (s 0)) * ·) (ih (Fin.tail s))
  change f.map (C.total.image B n x) = C.image P n (m.chainMap.f _ x)
  induction x using C.total.image_induction B n with
  | hmon s =>
    rw [image_mon,hv,m.map_mul,hbase,hw,map_one,image_mon]
  | hz =>
    rw [map_zero]
    have iz (D : Chart k) (Q : KoszulAlgebra D.R D.f) : D.image Q n 0 = 0 := by
      simp [image]
      exact (koszulCochainTermIso D.a n).hom.hom.map_zero
    rw [iz,iz,map_zero]
  | ha x y hx hy => rw [image_add,map_add,hx,hy,map_add,image_add]
  | hs a y hy => rw [image_scalar,map_mul,f.scalar,hy,m.map_mul,hbase,image_scalar]
end Chart

theorem globalModel : Specs.globalModel.{u} := by
  intro k _ _
  obtain ⟨T, S, calcK, -⟩ := koszulZeroLocus (k := k)
  choose F hF using fun r => (calcK.2.1 (CommAlgCat.of k k) AlgEquiv.refl r).2
  refine ⟨T, S, F, ?_⟩
  intro X
  refine ⟨fun E hf s => Frame.realize s hf, ?_⟩
  intro A
  obtain ⟨D⟩ := A.descend
  refine ⟨⟨D,A.diagram D⟩, fun i => ⟨?_, (A.c i).hzero, (A.c i).restricted⟩, ?_⟩
  · let C := A.c i
    obtain ⟨P, hp⟩ := multiplicative C
    refine ⟨P, hp, wedgeDifferential P, hF C.r C.R C.f P, ?_, ?_⟩
    · obtain ⟨B,hB⟩ := multiplicative C.total
      obtain ⟨H,rfl⟩ := relativeResolution C.R C.r B
      exact ⟨H, hB, C.tensor_pull P S H⟩
    · intro h
      exact (calcK.2.2 C.R C.r C.f P h).2
  · intro h x
    obtain ⟨i, hi, hr⟩ := h x
    exact ⟨i, hi, (A.c i).resolution hr⟩

end GeoVolumeTwo.DgZero
