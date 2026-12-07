import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PerfectFlatComplex
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.DerivedTensor
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Algebra.Module.FinitePresentation

namespace SchemeFoundations

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Specs.SchemeFoundations.PerfectFlatComplex
open scoped TensorProduct

universe v u

noncomputable section

attribute [local instance] HasDerivedCategory.standard

set_option linter.style.haveILetI false

variable {A : Type u} [CommRing A]
local notation "upZ" => ComplexShape.up ℤ

private lemma succ_rel (i : ℤ) : (upZ).Rel i (i + 1) := rfl

private lemma prev_eq (i : ℤ) : (upZ).prev i = i - 1 :=
  (upZ).prev_eq' (show (upZ).Rel (i - 1) i by change i - 1 + 1 = i; omega)

private lemma next_eq (i : ℤ) : (upZ).next i = i + 1 :=
  (upZ).next_eq' (succ_rel i)

private lemma quasiIso_left_of_acyclic_right (S : ShortComplex (Complex.{v} A))
    (hs : S.ShortExact) (h : S.X₃.Acyclic) : QuasiIso S.f := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hzero (j : ℤ) : IsZero (S.X₃.homology j) := (exactAt_iff_isZero_homology ..).1 (h j)
  have hm : Mono (homologyMap S.f i) :=
    (hs.homology_exact₁ (i - 1) i (by change i - 1 + 1 = i; omega)).mono_g
      ((hzero _).eq_of_src _ _)
  have he : Epi (homologyMap S.f i) :=
    (hs.homology_exact₂ i).epi_f ((hzero _).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

private lemma quasiIso_right_of_acyclic_left (S : ShortComplex (Complex.{v} A))
    (hs : S.ShortExact) (h : S.X₁.Acyclic) : QuasiIso S.g := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hzero (j : ℤ) : IsZero (S.X₁.homology j) := (exactAt_iff_isZero_homology ..).1 (h j)
  have hm : Mono (homologyMap S.g i) :=
    (hs.homology_exact₂ i).mono_g ((hzero _).eq_of_src _ _)
  have he : Epi (homologyMap S.g i) :=
    (hs.homology_exact₃ i (i + 1) (succ_rel i)).epi_f ((hzero _).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

private lemma flat_ker_of_surjective {M N : ModuleCat.{v} A} (f : M →ₗ[A] N)
    [Module.Flat A M] [Module.Flat A N] (hf : Function.Surjective f) :
    Module.Flat A (LinearMap.ker f) := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro X Y _ _ _ _ g hg
  have hcomm :
      ((LinearMap.ker f).subtype.lTensor Y).comp (g.rTensor (LinearMap.ker f)) =
        (g.rTensor M).comp ((LinearMap.ker f).subtype.lTensor X) := by
    apply TensorProduct.ext'
    intro x y
    rfl
  intro x y hxy
  apply LinearMap.lTensor_injective_of_exact_of_flat f hf
    (LinearMap.ker f).subtype (LinearMap.ker f).injective_subtype
    (LinearMap.exact_subtype_ker_map f) X
  apply Module.Flat.rTensor_preserves_injective_linearMap g hg
  exact (congrFun (congrArg DFunLike.coe hcomm) x).symm.trans <|
    (congrArg ((LinearMap.ker f).subtype.lTensor Y) hxy).trans
      (congrFun (congrArg DFunLike.coe hcomm) y)

private abbrev disk (t : ℤ) (M : ModuleCat.{v} A) : Complex.{v} A :=
  HomologicalComplex.double (𝟙 M) (succ_rel t)

private abbrev diskFirst (t : ℤ) (M : ModuleCat.{v} A) : (disk t M).X t ≅ M :=
  doubleXIso₀ _ _

private abbrev diskLast (t : ℤ) (M : ModuleCat.{v} A) : (disk t M).X (t + 1) ≅ M :=
  doubleXIso₁ _ _ (by omega)

private lemma disk_d (t : ℤ) (M : ModuleCat.{v} A) :
    (disk t M).d t (t + 1) = (diskFirst t M).hom ≫ (diskLast t M).inv := by
  rw [double_d _ _ (by omega), Category.id_comp]

private lemma disk_acyclic (t : ℤ) (M : ModuleCat.{v} A) : (disk t M).Acyclic := by
  intro i
  rw [(disk t M).exactAt_iff' (i - 1) i (i + 1) (prev_eq i) (next_eq i)]
  by_cases h₁ : i = t
  · subst i
    have h : IsIso ((disk t M).d t (t + 1)) := by rw [disk_d]; infer_instance
    apply (ShortComplex.exact_iff_mono _ (double_d_eq_zero₀ (𝟙 M) (succ_rel t) _ _ (by omega))).2
    change Mono ((disk t M).d t (t + 1))
    infer_instance
  by_cases h₂ : i = t + 1
  · subst i
    have h : IsIso ((disk t M).d (t + 1 - 1) (t + 1)) := by
      rw [show t + 1 - 1 = t by omega, disk_d]
      infer_instance
    apply (ShortComplex.exact_iff_epi _ (double_d_eq_zero₀ (𝟙 M) (succ_rel t) _ _ (by omega))).2
    change Epi ((disk t M).d (t + 1 - 1) (t + 1))
    infer_instance
  apply ShortComplex.exact_of_isZero_X₂
  exact isZero_double_X (𝟙 M) (succ_rel t) i h₁ h₂

/-- A map into an identity disk is determined by its last component. -/
private def toDisk {X : Complex.{v} A} {M : ModuleCat.{v} A} (t : ℤ) (p : X.X (t + 1) ⟶ M) :
    X ⟶ disk t M := CochainComplex.ofHom (fun i =>
  if h : i = t + 1 then eqToHom (congrArg X.X h) ≫ p ≫ (diskLast t M).inv ≫ eqToHom (congrArg (disk t M).X h.symm)
  else if h : i = t then
    eqToHom (congrArg X.X h) ≫ X.d t (t + 1) ≫ p ≫ (diskFirst t M).inv ≫ eqToHom (congrArg (disk t M).X h.symm)
  else 0) (by
    intro i
    by_cases h₀ : i = t
    · subst i
      simp [disk_d, show t ≠ t + 1 by omega]
    by_cases h₁ : i + 1 = t
    · subst t
      simp [show i ≠ i + 1 by omega, show i ≠ i + 1 + 1 by omega,
        show i + 1 ≠ i + 1 + 1 by omega, d_comp_d_assoc]
    have hn : i + 1 ≠ t + 1 := by omega
    rw [dite_eq_right hn, dite_eq_right h₁, comp_zero]
    rw [double_d_eq_zero₀ _ _ _ _ h₀, comp_zero])

@[simp] private lemma toDisk_f_last {X : Complex.{v} A} {M : ModuleCat.{v} A} (t : ℤ)
    (p : X.X (t + 1) ⟶ M) : (toDisk t p).f (t + 1) = p ≫ (diskLast t M).inv := by
  simp [toDisk]

@[simp] private lemma toDisk_f_first {X : Complex.{v} A} {M : ModuleCat.{v} A} (t : ℤ)
    (p : X.X (t + 1) ⟶ M) : (toDisk t p).f t =
      X.d t (t + 1) ≫ p ≫ (diskFirst t M).inv := by
  simp [toDisk, show t ≠ t + 1 by omega]

private abbrev product (X Y : Complex.{v} A) : Complex.{v} A :=
  CochainComplex.of (fun i => ModuleCat.of A (X.X i × Y.X i))
    (fun i => ModuleCat.ofHom ((X.d i (i + 1)).hom.prodMap (Y.d i (i + 1)).hom))
    (fun i => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      exact Prod.ext
        (ConcreteCategory.congr_hom (X.d_comp_d i (i + 1) (i + 1 + 1)) z.1)
        (ConcreteCategory.congr_hom (Y.d_comp_d i (i + 1) (i + 1 + 1)) z.2))

private def productFst (X Y : Complex.{v} A) : product X Y ⟶ X :=
  CochainComplex.ofHom (fun _ => ModuleCat.ofHom (LinearMap.fst ..)) (fun i => by
    simp only [product, CochainComplex.of_d]
    rfl)

private def productSnd (X Y : Complex.{v} A) : product X Y ⟶ Y :=
  CochainComplex.ofHom (fun _ => ModuleCat.ofHom (LinearMap.snd ..)) (fun i => by
    simp only [product, CochainComplex.of_d]
    rfl)

private def productInr (X Y : Complex.{v} A) : Y ⟶ product X Y :=
  CochainComplex.ofHom (fun _ => ModuleCat.ofHom (LinearMap.inr ..)) (fun i => by
    simp only [product, CochainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    apply Prod.ext
    · change X.d i (i + 1) 0 = 0
      exact map_zero (X.d i (i + 1)).hom
    · rfl)

private lemma productFst_quasiIso (X Y : Complex.{v} A) (hY : Y.Acyclic) :
    QuasiIso (productFst X Y) := by
  have hzero : productInr X Y ≫ productFst X Y = 0 := by ext i x; rfl
  let S := ShortComplex.mk (productInr X Y) (productFst X Y) hzero
  apply quasiIso_right_of_acyclic_left S _ hY
  apply shortExact_of_degreewise_shortExact
  intro i
  refine ShortComplex.ShortExact.mk'
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 ?_)
    ((ModuleCat.mono_iff_injective _).2 ?_)
    ((ModuleCat.epi_iff_surjective _).2 ?_)
  · intro ⟨x, y⟩
    change x = 0 ↔ ∃ z, (0, z) = (x, y)
    constructor
    · rintro rfl
      exact ⟨y, rfl⟩
    · rintro ⟨z, hz⟩
      exact (congrArg Prod.fst hz).symm
  · intro x y h
    exact congrArg Prod.snd h
  · intro x
    exact ⟨(x, 0), rfl⟩

/-- The kernel of a cochain map, presented termwise as submodules. -/
private abbrev kernelComplex {X Y : Complex.{v} A} (f : X ⟶ Y) : Complex.{v} A :=
  CochainComplex.of (fun i => ModuleCat.of A (LinearMap.ker (f.f i).hom))
    (fun i => ModuleCat.ofHom (LinearMap.restrict (X.d i (i + 1)).hom (by
      intro x hx
      change f.f (i + 1) (X.d i (i + 1) x) = 0
      have h := ConcreteCategory.congr_hom (f.comm i (i + 1)) x
      change Y.d i (i + 1) (f.f i x) = f.f (i + 1) (X.d i (i + 1) x) at h
      rw [← h, show f.f i x = 0 from hx, map_zero])))
    (fun i => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact ConcreteCategory.congr_hom (X.d_comp_d i (i + 1) (i + 1 + 1)) x.val)

private def kernelIncl {X Y : Complex.{v} A} (f : X ⟶ Y) : kernelComplex f ⟶ X :=
  CochainComplex.ofHom (fun _ => ModuleCat.ofHom (Submodule.subtype _)) (fun i => by
    simp only [kernelComplex, CochainComplex.of_d]
    rfl)

private lemma kernelIncl_quasiIso {X Y : Complex.{v} A} (f : X ⟶ Y)
    (hf : ∀ i, Function.Surjective (f.f i)) (hY : Y.Acyclic) :
    QuasiIso (kernelIncl f) := by
  have hzero : kernelIncl f ≫ f = 0 := by
    ext i x
    exact x.property
  let S := ShortComplex.mk (kernelIncl f) f hzero
  apply quasiIso_left_of_acyclic_right S _ hY
  apply shortExact_of_degreewise_shortExact
  intro i
  refine ShortComplex.ShortExact.mk'
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
      (LinearMap.exact_subtype_ker_map (f.f i).hom))
    ((ModuleCat.mono_iff_injective _).2 ?_)
    ((ModuleCat.epi_iff_surjective _).2 (hf i))
  exact Subtype.val_injective

private lemma flat_product (M N : Type v) [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [Module.Flat A M] [Module.Flat A N] :
    Module.Flat A (M × N) := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro X Y _ _ _ _ f hf
  let eX := TensorProduct.prodRight A A X M N
  let eY := TensorProduct.prodRight A A Y M N
  have h :
      eY.toLinearMap.comp (f.rTensor (M × N)) =
        ((f.rTensor M).prodMap (f.rTensor N)).comp eX.toLinearMap := by
    apply TensorProduct.ext'
    intro x m
    rfl
  intro x y hxy
  have he := congrArg eY hxy
  change (eY.toLinearMap.comp (f.rTensor (M × N))) x =
    (eY.toLinearMap.comp (f.rTensor (M × N))) y at he
  rw [h] at he
  apply eX.injective
  apply Prod.ext
  · exact Module.Flat.rTensor_preserves_injective_linearMap f hf (congrArg Prod.fst he)
  · exact Module.Flat.rTensor_preserves_injective_linearMap f hf (congrArg Prod.snd he)

private lemma disk_flat (t : ℤ) (M : ModuleCat.{v} A) [Module.Flat A M] (i : ℤ) :
    Module.Flat A ((disk t M).X i) := by
  by_cases h₁ : i = t
  · subst i
    exact Module.Flat.of_linearEquiv (diskFirst t M).toLinearEquiv
  by_cases h₂ : i = t + 1
  · subst i
    exact Module.Flat.of_linearEquiv (diskLast t M).toLinearEquiv
  letI := ModuleCat.subsingleton_of_isZero (isZero_double_X (𝟙 M) (succ_rel t) i h₁ h₂)
  infer_instance

private def epiToDisk (X : Complex.{v} A) (t : ℤ) {F : ModuleCat.{v} A}
    (p : F ⟶ X.X (t + 1)) : product X (disk t F) ⟶ disk t (X.X (t + 1)) :=
  toDisk t ((productFst X (disk t F)).f (t + 1) +
    (productSnd X (disk t F)).f (t + 1) ≫ (diskLast t F).hom ≫ p)

private lemma epiToDisk_last (X : Complex.{v} A) (t : ℤ) {F : ModuleCat.{v} A}
    (p : F ⟶ X.X (t + 1)) (x : X.X (t + 1)) (y : (disk t F).X (t + 1)) :
    (diskLast t (X.X (t + 1))).hom ((epiToDisk X t p).f (t + 1) (x, y)) =
      x + p ((diskLast t F).hom y) := by
  rw [epiToDisk, toDisk_f_last]
  change (diskLast t (X.X (t + 1))).hom
    ((diskLast t (X.X (t + 1))).inv (x + p ((diskLast t F).hom y))) = _
  exact (diskLast t (X.X (t + 1))).toLinearEquiv.apply_symm_apply _

private lemma epiToDisk_first (X : Complex.{v} A) (t : ℤ) {F : ModuleCat.{v} A}
    (p : F ⟶ X.X (t + 1)) (x : X.X t) (y : (disk t F).X t) :
    (diskFirst t (X.X (t + 1))).hom ((epiToDisk X t p).f t (x, y)) =
      X.d t (t + 1) x + p ((diskFirst t F).hom y) := by
  rw [epiToDisk, toDisk_f_first]
  simp only [product, CochainComplex.of_d]
  change (diskFirst t (X.X (t + 1))).hom ((diskFirst t (X.X (t + 1))).inv
    (X.d t (t + 1) x + p ((diskLast t F).hom ((disk t F).d t (t + 1) y)))) = _
  rw [show ∀ z, (diskFirst t (X.X (t + 1))).hom
      ((diskFirst t (X.X (t + 1))).inv z) = z from
    (diskFirst t (X.X (t + 1))).toLinearEquiv.apply_symm_apply]
  rw [disk_d]
  congr 2
  exact (diskLast t F).toLinearEquiv.apply_symm_apply _

private lemma epiToDisk_surjective (X : Complex.{v} A) (t : ℤ) {F : ModuleCat.{v} A}
    (p : F ⟶ X.X (t + 1))
    (hp : ∀ c : X.X (t + 1), ∃ x : X.X t, ∃ y : F, X.d t (t + 1) x + p y = c) :
    ∀ i, Function.Surjective ((epiToDisk X t p).f i) := by
  intro i c
  by_cases h₁ : i = t
  · subst i
    obtain ⟨x, y, hxy⟩ := hp ((diskFirst t (X.X (t + 1))).hom c)
    refine ⟨(x, (diskFirst t F).inv y), ?_⟩
    apply (diskFirst t (X.X (t + 1))).toLinearEquiv.injective
    change (diskFirst t (X.X (t + 1))).hom _ = (diskFirst t (X.X (t + 1))).hom c
    rw [epiToDisk_first]
    exact (congrArg (fun z : F => X.d t (t + 1) x + p z)
      ((diskFirst t F).toLinearEquiv.apply_symm_apply y)).trans hxy
  by_cases h₂ : i = t + 1
  · subst i
    refine ⟨((diskLast t (X.X (t + 1))).hom c, 0), ?_⟩
    apply (diskLast t (X.X (t + 1))).toLinearEquiv.injective
    change (diskLast t (X.X (t + 1))).hom _ = (diskLast t (X.X (t + 1))).hom c
    rw [epiToDisk_last]
    change _ + p.hom ((diskLast t F).hom.hom 0) = _
    rw [map_zero, map_zero, add_zero]
  exact ⟨0, @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero
    (isZero_double_X _ _ _ h₁ h₂)) _ _⟩

private def replacementLastEquiv (X : Complex.{v} A) (t : ℤ) {F : ModuleCat.{v} A}
    (p : F ⟶ X.X (t + 1)) :
    (kernelComplex (epiToDisk X t p)).X (t + 1) ≃ₗ[A] F := by
  let E := (diskLast t F).toLinearEquiv
  let k := ((epiToDisk X t p).f (t + 1)).hom
  let j : F →ₗ[A] _ := (-p.hom).prod E.symm.toLinearMap
  have hj (y : F) : j y ∈ LinearMap.ker k := by
    apply (diskLast t (X.X (t + 1))).toLinearEquiv.injective
    change (diskLast t (X.X (t + 1))).hom ((epiToDisk X t p).f (t + 1) (-p y, E.symm y)) =
      (diskLast t (X.X (t + 1))).hom 0
    rw [epiToDisk_last, map_zero]
    change -p y + p (E (E.symm y)) = 0
    simp
  refine LinearEquiv.ofLinearMap
    (E.toLinearMap.comp ((LinearMap.snd ..).comp (LinearMap.ker k).subtype))
    (j.codRestrict _ hj) ?_ ?_
  · ext y
    exact E.apply_symm_apply y
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (-p (E x.val.2), E.symm (E x.val.2)) = x.val
    have hk := x.property
    change (epiToDisk X t p).f (t + 1) (x.val.1, x.val.2) = 0 at hk
    have hz := epiToDisk_last X t p x.val.1 x.val.2
    rw [hk, map_zero] at hz
    exact Prod.ext (neg_eq_iff_add_eq_zero.mpr ((add_comm _ _).trans hz.symm))
      (E.symm_apply_apply x.val.2)

private def replacementOtherEquiv (X : Complex.{v} A) (t : ℤ) {F : ModuleCat.{v} A}
    (p : F ⟶ X.X (t + 1)) (i : ℤ) (h₁ : i ≠ t) (h₂ : i ≠ t + 1) :
    (kernelComplex (epiToDisk X t p)).X i ≃ₗ[A] X.X i := by
  letI := ModuleCat.subsingleton_of_isZero (isZero_double_X (𝟙 F) (succ_rel t) i h₁ h₂)
  letI := ModuleCat.subsingleton_of_isZero
    (isZero_double_X (𝟙 (X.X (t + 1))) (succ_rel t) i h₁ h₂)
  let k := ((epiToDisk X t p).f i).hom
  refine LinearEquiv.ofLinearMap
    ((LinearMap.fst ..).comp (LinearMap.ker k).subtype)
    ((LinearMap.inl ..).codRestrict _ (fun _ => Subsingleton.elim _ _)) ?_ ?_
  · rfl
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact Prod.ext rfl (Subsingleton.elim _ _)

private lemma finite_opcycles [IsNoetherianRing A] (X : Complex.{v} A) (i : ℤ)
    [Module.Finite A (X.homology i)] [Module.Finite A (X.X (i + 1))] :
    Module.Finite A (X.opcycles i) := by
  let g := (X.fromOpcycles i (i + 1)).hom
  let S := ShortComplex.mk (X.homologyι i) (X.fromOpcycles i (i + 1))
    (X.homologyι_comp_fromOpcycles i (i + 1))
  have hS : S.Exact := ShortComplex.exact_of_f_is_kernel S
    (X.homologyIsKernel i (i + 1) (next_eq i))
  have hker : LinearMap.range (X.homologyι i).hom = LinearMap.ker g :=
    hS.moduleCat_range_eq_ker
  exact Module.Finite.of_exact (LinearMap.exact_iff.2 (by
    rw [LinearMap.ker_rangeRestrict, hker])) g.surjective_rangeRestrict

private lemma finite_cover (X : Complex.{max u v} A) (t : ℤ)
    [Module.Finite A (X.opcycles (t + 1))] :
    ∃ (F : ModuleCat.{max u v} A) (p : F ⟶ X.X (t + 1)),
      Module.Finite A F ∧ Module.Projective A F ∧
      ∀ c : X.X (t + 1), ∃ x : X.X t, ∃ y : F, X.d t (t + 1) x + p y = c := by
  obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' A (X.opcycles (t + 1))
  let F := ModuleCat.of A (ULift.{v} (Fin n → A))
  let q' : F →ₗ[A] X.opcycles (t + 1) := q.comp ULift.moduleEquiv.toLinearMap
  let π := X.pOpcycles (t + 1)
  have hπ := (ModuleCat.epi_iff_surjective π).1 inferInstance
  haveI : Module.Projective A F := inferInstanceAs (Module.Projective A (ULift.{v} (Fin n → A)))
  obtain ⟨p, hp⟩ := Module.projective_lifting_property π.hom q' hπ
  refine ⟨F, ModuleCat.ofHom p, inferInstanceAs (Module.Finite A (ULift.{v} (Fin n → A))),
    inferInstance, ?_⟩
  intro c
  obtain ⟨z, hz⟩ := hq (π c)
  let y : F := ULift.up z
  have hy : π (p y) = π c := by
    have hh := DFunLike.congr_fun hp y
    exact hh.trans hz
  have he : Function.Exact (X.d t (t + 1)) π := by
    have h : (upZ).prev (t + 1) = t := (upZ).prev_eq' (succ_rel t)
    let S := ShortComplex.mk (X.d t (t + 1)) π (X.d_pOpcycles t (t + 1))
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1
      (ShortComplex.exact_of_g_is_cokernel S (X.opcyclesIsCokernel t (t + 1) h))
  obtain ⟨x, hx⟩ := (he (c - p y)).mp (by rw [map_sub, hy, sub_self])
  exact ⟨x, y, by change X.d t (t + 1) x + p y = c; rw [hx, sub_add_cancel]⟩

private lemma finite_projective_zero (M : ModuleCat.{v} A) (h : IsZero M) :
    Module.Finite A M ∧ Module.Projective A M := by
  haveI := ModuleCat.subsingleton_of_isZero h
  exact ⟨Module.Finite.of_surjective (0 : A →ₗ[A] M)
    (fun _ => ⟨0, Subsingleton.elim _ _⟩), inferInstance⟩

private lemma replace_term [IsNoetherianRing A] (X : Complex.{max u v} A) (t : ℤ)
    (hflat : ∀ i, Module.Flat A (X.X i)) (hfin : Module.Finite A (X.homology (t + 1)))
    (hnext : Module.Finite A (X.X (t + 1 + 1))) :
    ∃ (Y : Complex.{max u v} A) (p : Y ⟶ X), QuasiIso p ∧
      (∀ i, Module.Flat A (Y.X i)) ∧
      (Module.Finite A (Y.X (t + 1)) ∧ Module.Projective A (Y.X (t + 1))) ∧
      ∀ i, i ≠ t → i ≠ t + 1 → Nonempty (Y.X i ≃ₗ[A] X.X i) := by
  haveI := finite_opcycles X (t + 1)
  obtain ⟨F, p, hFfin, hFproj, hp⟩ := finite_cover X t
  let f := epiToDisk X t p
  let Y := kernelComplex f
  haveI := kernelIncl_quasiIso f (epiToDisk_surjective X t p hp) (disk_acyclic t (X.X (t + 1)))
  haveI := productFst_quasiIso X (disk t F) (disk_acyclic t F)
  refine ⟨Y, kernelIncl f ≫ productFst X (disk t F), inferInstance, ?_, ?_, ?_⟩
  · intro i
    haveI := hflat (t + 1)
    haveI := disk_flat t (X.X (t + 1)) i
    haveI := hflat i
    haveI := disk_flat t F i
    haveI : Module.Flat A ((product X (disk t F)).X i) :=
      flat_product (X.X i) ((disk t F).X i)
    exact flat_ker_of_surjective (f.f i).hom (epiToDisk_surjective X t p hp i)
  · have e := replacementLastEquiv X t p
    exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv' e.symm⟩
  · intro i hi hj
    exact ⟨replacementOtherEquiv X t p i hi hj⟩

/-- Descend through the finite degree interval, replacing one term at a time.
The last flat term is finite because it has no incoming differential. -/
private lemma finite_projective_representative [IsNoetherianRing A]
    (C : Complex.{max u v} A) (a b : ℤ) (hab : a ≤ b)
    (hbound : ∀ i, i < a ∨ b < i → IsZero (C.X i))
    (hflat : ∀ i, Module.Flat A (C.X i)) (hfinite : ∀ i, Module.Finite A (C.homology i)) :
    ∃ (P : Complex.{max u v} A) (f : P ⟶ C),
      (∀ i, i < a ∨ b < i → IsZero (P.X i)) ∧
      (∀ i, Module.Finite A (P.X i) ∧ Module.Projective A (P.X i)) ∧ QuasiIso f := by
  have build (n : ℕ) : a ≤ b - (n : ℤ) →
      ∃ (P : Complex.{max u v} A) (f : P ⟶ C), QuasiIso f ∧
        (∀ i, i < a ∨ b < i → IsZero (P.X i)) ∧
        (∀ i, Module.Flat A (P.X i)) ∧
        ∀ i, b - (n : ℤ) < i → Module.Finite A (P.X i) ∧ Module.Projective A (P.X i) := by
    induction n with
    | zero =>
      intro _
      exact ⟨C, 𝟙 C, inferInstance, hbound, hflat, fun i hi =>
        finite_projective_zero _ (hbound i (Or.inr (by omega)))⟩
    | succ n ih =>
      intro ha
      obtain ⟨X, f, hf, hB, hF, htop⟩ := ih (by omega)
      let t := b - (n : ℤ) - 1
      have ht : t + 1 = b - (n : ℤ) := by omega
      haveI := hfinite (t + 1)
      have hcoh : Module.Finite A (X.homology (t + 1)) :=
        Module.Finite.equiv (asIso (homologyMap f (t + 1))).toLinearEquiv.symm
      have hnext := (htop (t + 1 + 1) (by omega)).1
      obtain ⟨Y, g, hg, hG, hterm, hother⟩ := replace_term X t hF hcoh hnext
      refine ⟨Y, g ≫ f, inferInstance, ?_, hG, ?_⟩
      · intro i hi
        have ⟨e⟩ := hother i (by omega) (by omega)
        haveI := ModuleCat.subsingleton_of_isZero (hB i hi)
        exact ModuleCat.isZero_iff_subsingleton.2 e.injective.subsingleton
      · intro i hi
        by_cases he : i = t + 1
        · subst i
          exact hterm
        have ⟨e⟩ := hother i (by omega) he
        have h := htop i (by omega)
        letI := h.1
        letI := h.2
        exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv' e.symm⟩
  obtain ⟨P, f, hf, hB, hF, htop⟩ := build (b - a).toNat (by omega)
  refine ⟨P, f, hB, ?_, hf⟩
  intro i
  rcases lt_trichotomy i a with hi | rfl | hi
  · exact finite_projective_zero _ (hB i (Or.inl hi))
  · haveI := hfinite i
    have hcoh : Module.Finite A (P.homology i) :=
      Module.Finite.equiv (asIso (homologyMap f i)).toLinearEquiv.symm
    haveI := hcoh
    haveI := (htop (i + 1) (by omega)).1
    haveI := finite_opcycles P i
    have hd : P.d (i - 1) i = 0 := (hB (i - 1) (Or.inl (by omega))).eq_of_src _ _
    haveI := Module.Finite.equiv (P.pOpcyclesIso _ _ (prev_eq i) hd).toLinearEquiv.symm
    haveI := hF i
    haveI : Module.FinitePresentation A (P.X i) := Module.finitePresentation_of_finite A (P.X i)
    exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩
  · exact htop i (by omega)

open DerivedFormalization.CochainTensor (tensor ι pure)

private abbrev stalkZero (N : ModuleCat.{v} A) :
    ((stalk A).obj N).X 0 ≅ N := singleObjXSelf upZ 0 N

private def stalkTensorTerm (X : Complex.{v} A) (N : ModuleCat.{v} A) (n : ℤ) :
    (termTensor X N).X n ⟶ (tensor X ((stalk A).obj N)).X n :=
  ModuleCat.ofHom (TensorProduct.map LinearMap.id (stalkZero N).inv.hom) ≫
    ι X ((stalk A).obj N) n 0 n (add_zero n)

private lemma stalkTensorTerm_apply (X : Complex.{v} A) (N : ModuleCat.{v} A)
    (n : ℤ) (x : X.X n) (y : N) :
    stalkTensorTerm X N n (x ⊗ₜ[A] y) =
      pure X ((stalk A).obj N) (add_zero n) x ((stalkZero N).inv y) := rfl

private lemma stalkSummand_isIso (X : Complex.{v} A) (N : ModuleCat.{v} A) (n : ℤ) :
    IsIso (ι X ((stalk A).obj N) n 0 n (add_zero n)) := by
  classical
  let S := (stalk A).obj N
  let I := {p : ℤ × ℤ // p.1 + p.2 = n}
  let p₀ : I := ⟨(n, 0), add_zero n⟩
  let J (p : I) := ModuleCat.of A (X.X p.1.1 ⊗[A] S.X p.1.2)
  let c : Cofan J := Cofan.mk (J p₀) (fun p =>
    if h : p = p₀ then eqToHom (congrArg J h) else 0)
  let hc := DerivedFormalization.CochainTensor.tensorCofanIsColimit X S n
  let r : (tensor X S).X n ⟶ J p₀ := hc.desc c
  have hr : ι X S n 0 n (add_zero n) ≫ r = 𝟙 _ := by
    have h := hc.fac c (Discrete.mk p₀)
    change ι X S n 0 n (add_zero n) ≫ r = (if hp : p₀ = p₀ then
      eqToHom (congrArg J hp) else 0) at h
    simpa using h
  refine ⟨⟨r, hr, ?_⟩⟩
  apply DerivedFormalization.CochainTensor.term_hom_ext
  intro i j h x y
  by_cases hj : j = 0
  · subst j
    have hi : i = n := by omega
    subst i
    exact ConcreteCategory.congr_hom
      (show ι X S n 0 n (add_zero n) ≫ (r ≫ ι X S n 0 n (add_zero n)) =
        ι X S n 0 n (add_zero n) ≫ 𝟙 _ by rw [← Category.assoc, hr, Category.id_comp, Category.comp_id])
      (x ⊗ₜ[A] y)
  · haveI := ModuleCat.subsingleton_of_isZero (isZero_single_obj_X upZ 0 N j hj)
    have hy : y = 0 := Subsingleton.elim _ _
    subst y
    change (r ≫ ι X S n 0 n (add_zero n)) (ι X S i j n h (x ⊗ₜ[A] (0 : S.X j))) =
      (𝟙 ((tensor X S).X n)) (ι X S i j n h (x ⊗ₜ[A] (0 : S.X j)))
    rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero]

private lemma stalkTensorTerm_isIso (X : Complex.{v} A) (N : ModuleCat.{v} A) (i : ℤ) :
    IsIso (stalkTensorTerm X N i) := by
  have h : IsIso (ModuleCat.ofHom (TensorProduct.map
      (LinearMap.id (R := A) (M := X.X i)) (stalkZero N).inv.hom)) := by
    let e := TensorProduct.congr (LinearEquiv.refl A (X.X i)) (stalkZero N).symm.toLinearEquiv
    change IsIso e.toModuleIso.hom
    infer_instance
  haveI := stalkSummand_isIso X N i
  exact IsIso.comp_isIso

/-- The total tensor with a degree-zero module is canonically the termwise tensor. -/
private def stalkTensorIso (X : Complex.{v} A) (N : ModuleCat.{v} A) :
    termTensor X N ≅ tensor X ((stalk A).obj N) := by
  let φ (i : ℤ) := stalkTensorTerm X N i
  haveI (i : ℤ) : IsIso (φ i) := stalkTensorTerm_isIso X N i
  refine HomologicalComplex.Hom.isoOfComponents (fun i => asIso (φ i)) ?_
  intro i j hij
  obtain rfl : i + 1 = j := hij
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  change (tensor X ((stalk A).obj N)).d i (i + 1) (φ i (x ⊗ₜ[A] y)) =
    φ (i + 1) ((termTensor X N).d i (i + 1) (x ⊗ₜ[A] y))
  simp only [termTensor, CochainComplex.of_d]
  change (tensor X ((stalk A).obj N)).d i (i + 1)
      (pure X ((stalk A).obj N) (add_zero i) x ((stalkZero N).inv y)) =
    pure X ((stalk A).obj N) (add_zero (i + 1)) (X.d i (i + 1) x) ((stalkZero N).inv y)
  have h := DerivedFormalization.CochainTensor.differential X ((stalk A).obj N)
    i 0 i (add_zero i) x ((stalkZero N).inv y)
  rw [single_obj_d] at h
  change _ = _ + i.negOnePow • (ι X ((stalk A).obj N) i (0 + 1) (i + 1) (by omega))
    (x ⊗ₜ[A] (0 : ((stalk A).obj N).X (0 + 1))) at h
  have hz : ι X ((stalk A).obj N) i (0 + 1) (i + 1) (by omega)
      (x ⊗ₜ[A] (0 : ((stalk A).obj N).X (0 + 1))) = 0 :=
    (congrArg (fun z => ι X ((stalk A).obj N) i (0 + 1) (i + 1) (by omega) z)
       (TensorProduct.tmul_zero (R := A) (((stalk A).obj N).X (0 + 1)) x)).trans
      ((ι X ((stalk A).obj N) i (0 + 1) (i + 1) (by omega)).hom.map_zero)
  rw [hz, smul_zero, add_zero] at h
  exact h

private lemma stalkTensorIso_f (X : Complex.{v} A) (N : ModuleCat.{v} A) (i : ℤ) :
    (stalkTensorIso X N).hom.f i = stalkTensorTerm X N i := rfl

private lemma stalkTensor_natural {X Y : Complex.{v} A} {N M : ModuleCat.{v} A}
    (f : X ⟶ Y) (g : N ⟶ M) :
    termTensorMap f g ≫ (stalkTensorIso Y M).hom =
      (stalkTensorIso X N).hom ≫ DerivedFormalization.CochainTensor.map f ((stalk A).map g) := by
  ext i : 1
  simp only [HomologicalComplex.comp_f, stalkTensorIso_f]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  change stalkTensorTerm Y M i (f.f i x ⊗ₜ[A] g y) =
    (DerivedFormalization.CochainTensor.map f ((stalk A).map g)).f i
      (stalkTensorTerm X N i (x ⊗ₜ[A] y))
  rw [stalkTensorTerm_apply, stalkTensorTerm_apply,
    DerivedFormalization.CochainTensor.map_on_pure f ((stalk A).map g) i 0 i (add_zero i)]
  rfl

private lemma termTensorMap_comp {X Y Z : Complex.{v} A}
    {N M L : ModuleCat.{v} A} (f : X ⟶ Y) (f' : Y ⟶ Z) (g : N ⟶ M) (g' : M ⟶ L) :
    termTensorMap f g ≫ termTensorMap f' g' = termTensorMap (f ≫ f') (g ≫ g') := by
  ext i : 1
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  rfl

open Specs.DerivedFormalization.Cochains (qValue)
open Specs.DerivedFormalization.CochainTensorTransport (AdequateModel)
open Specs.DerivedFormalization.DerivedTensor (Model)

private def ordinaryTensorComparison {B : Type v} [CommRing B] {e : A ≃+* B}
    {D : AdequateModel e} (T : Model D) (X : Complex.{v} A)
    (hX : DerivedFormalization.CochainTensor.IsKFlat X) (N : ModuleCat.{v} A) :
    T.toDescent.tensorFunctor.obj ((qValue A).obj X, (qValue A).obj ((stalk A).obj N)) ≅
      (qValue A).obj (termTensor X N) :=
  T.compare X ((stalk A).obj N) (Or.inl hX) ≪≫ (qValue A).mapIso (stalkTensorIso X N).symm

private lemma ordinaryTensorComparison_natural
    {B : Type v} [CommRing B] {e : A ≃+* B} {D : AdequateModel e} (T : Model D)
    {X Y : Complex.{v} A} (hX : DerivedFormalization.CochainTensor.IsKFlat X)
    (hY : DerivedFormalization.CochainTensor.IsKFlat Y)
    {N M : ModuleCat.{v} A} (f : X ⟶ Y) (g : N ⟶ M) :
    T.toDescent.tensorFunctor.map ((qValue A).map f, (qValue A).map ((stalk A).map g)) ≫
        (ordinaryTensorComparison T Y hY M).hom =
      (ordinaryTensorComparison T X hX N).hom ≫ (qValue A).map (termTensorMap f g) := by
  have hn :
      DerivedFormalization.CochainTensor.map f ((stalk A).map g) ≫ (stalkTensorIso Y M).inv =
        (stalkTensorIso X N).inv ≫ termTensorMap f g := by
    apply (cancel_mono (stalkTensorIso Y M).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, stalkTensor_natural]
    simp
  unfold ordinaryTensorComparison
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Category.assoc, T.compare_natural f ((stalk A).map g) (Or.inl hX) (Or.inl hY)]
  simp only [Category.assoc, ← Functor.map_comp, hn]

/-- A bounded flat complex with finite cohomology has a finite projective
representative whose termwise tensors compute the derived tensors. -/
theorem perfectFlatComplex : perfectFlatComplexType.{v,u} := by
  intro A _ _ C a b hab hbound hflat hfinite
  obtain ⟨P, f, hPbound, hPproj, hf⟩ :=
    finite_projective_representative C a b hab hbound hflat hfinite
  have hC : DerivedFormalization.CochainTensor.IsKFlat C :=
    DerivedFormalization.CochainTensorInvariance.boundedAboveFlatIsKFlat A C hflat
      ⟨b, fun i hi => hbound i (Or.inr hi)⟩
  have hP : DerivedFormalization.CochainTensor.IsKFlat P :=
    DerivedFormalization.CochainTensorInvariance.boundedAboveFlatIsKFlat A P
      (fun i => haveI := (hPproj i).2; inferInstance) ⟨b, fun i hi => hPbound i (Or.inr hi)⟩
  let e : A ≃+* ULift.{v} A := ULift.ringEquiv.symm
  let D := DerivedFormalization.CochainTensorTransport.adequateModelData e
  let T := DerivedFormalization.DerivedTensor.model D
  let q := qValue.{max u v} A
  let s := stalk.{max u v} A
  let F := T.toDescent.tensorFunctor
  let c := ordinaryTensorComparison T C hC
  let p := ordinaryTensorComparison T P hP
  have hq : IsIso (q.map f) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).2 hf
  have hi (N : ModuleCat.{max u v} A) : IsIso (q.map (termTensorMap f (𝟙 N))) := by
    have h := ordinaryTensorComparison_natural T hP hC f (𝟙 N)
    change F.map (Prod.mkHom (q.map f) (q.map (s.map (𝟙 N)))) ≫ (c N).hom =
      (p N).hom ≫ q.map (termTensorMap f (𝟙 N)) at h
    have hs : q.map (s.map (𝟙 N)) = 𝟙 (q.obj (s.obj N)) :=
      (congrArg (fun g : s.obj N ⟶ s.obj N => q.map g) (s.map_id N)).trans (q.map_id _)
    have h' : F.map (Prod.mkHom (q.map f) (𝟙 (q.obj (s.obj N)))) ≫ (c N).hom =
        (p N).hom ≫ q.map (termTensorMap f (𝟙 N)) :=
      (congrArg (fun k : q.obj (s.obj N) ⟶ q.obj (s.obj N) =>
        F.map (Prod.mkHom (q.map f) k) ≫ (c N).hom) hs).symm.trans h
    let E := (asIso (q.map f)).prod (Iso.refl (q.obj (s.obj N)))
    have hE : IsIso (F.map (Prod.mkHom (q.map f) (𝟙 (q.obj (s.obj N))))) :=
      inferInstanceAs (IsIso (F.map E.hom))
    apply (isIso_comp_left_iff (p N).hom _).1
    exact h' ▸ (inferInstance : IsIso (F.map (Prod.mkHom (q.map f) (𝟙 (q.obj (s.obj N)))) ≫ (c N).hom))
  refine ⟨P, f, hPbound, hPproj, hf,
    fun N => (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 (hi N), D, T, ?_⟩
  let comparison (N : ModuleCat.{max u v} A) := c N ≪≫ (asIso (q.map (termTensorMap f (𝟙 N)))).symm
  have comparison_fac (N : ModuleCat.{max u v} A) :
      (comparison N).hom ≫ q.map (termTensorMap f (𝟙 N)) = (c N).hom := by
    simp [comparison]
  refine ⟨comparison, c, comparison_fac, ?_⟩
  intro N M g
  have hc := ordinaryTensorComparison_natural T hC hC (𝟙 C) g
  change F.map (Prod.mkHom (q.map (𝟙 C)) (q.map (s.map g))) ≫ (c M).hom =
    (c N).hom ≫ q.map (termTensorMap (𝟙 C) g) at hc
  have hc' : F.map (Prod.mkHom (𝟙 (q.obj C)) (q.map (s.map g))) ≫ (c M).hom =
      (c N).hom ≫ q.map (termTensorMap (𝟙 C) g) :=
    (congrArg (fun k : q.obj C ⟶ q.obj C =>
      F.map (Prod.mkHom k (q.map (s.map g))) ≫ (c M).hom) (q.map_id C)).symm.trans hc
  refine ⟨?_, hc'⟩
  have hw :
      q.map (termTensorMap (𝟙 P) g) ≫ q.map (termTensorMap f (𝟙 M)) =
        q.map (termTensorMap f (𝟙 N)) ≫ q.map (termTensorMap (𝟙 C) g) := by
    have hcomm : termTensorMap (𝟙 P) g ≫ termTensorMap f (𝟙 M) =
        termTensorMap f (𝟙 N) ≫ termTensorMap (𝟙 C) g := by
      simp only [termTensorMap_comp, Category.id_comp, Category.comp_id]
    exact (q.map_comp _ _).symm.trans ((congrArg (fun k => q.map k) hcomm).trans (q.map_comp _ _))
  apply (cancel_mono (q.map (termTensorMap f (𝟙 M)))).1
  rw [Category.assoc, Category.assoc, hw, ← Category.assoc (comparison N).hom]
  change F.map (Prod.mkHom (𝟙 (q.obj C)) (q.map (s.map g))) ≫
      ((comparison M).hom ≫ q.map (termTensorMap f (𝟙 M))) =
    ((comparison N).hom ≫ q.map (termTensorMap f (𝟙 N))) ≫ q.map (termTensorMap (𝟙 C) g)
  exact (congrArg (fun z => F.map (Prod.mkHom (𝟙 (q.obj C)) (q.map (s.map g))) ≫ z)
    (comparison_fac M)).trans
    (hc'.trans (congrArg (fun z => z ≫ q.map (termTensorMap (𝟙 C) g)) (comparison_fac N)).symm)

end
end SchemeFoundations
