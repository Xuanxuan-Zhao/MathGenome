import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TraceBound
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SURA09
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SURA06
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RegularModelHOne
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.Discriminant
open scoped nonZeroDivisors
noncomputable section
namespace GeoVolumeTwo.TraceBound
universe u
section
open Algebra Matrix
variable {R A K L : Type*} [CommRing R] [CommRing A] [Field K] [Field L]
  [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [Algebra.IsSeparable K L]

/-- The trace coordinates of a dual vector are integral even before
clearing denominators. Cramer's rule clears its basis coordinates. -/
lemma dual_integral [FiniteDimensional K L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (hb : ∀ i, IsIntegral R (b i)) (i : ι) :
    IsIntegral R (discr K b • b.traceDual i) := by
  have h : Function.Injective (traceMatrix K b).mulVec := by
    rw [mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det]
    exact discr_isUnit_of_basis K b
  have e := mulVec_cramer (traceMatrix K b) fun j => trace K L (b.traceDual i * b j)
  rw [← traceMatrix_of_basis_mulVec, ← mulVec_smul, h.eq_iff, traceMatrix_of_basis_mulVec] at e
  rw [← b.equivFun.symm_apply_apply (discr K b • _), b.equivFun_symm_apply]
  apply IsIntegral.sum
  intro j _
  rw [map_smul, discr_def, ← e, Algebra.smul_def]
  refine RingHom.IsIntegralElem.mul _ (IsIntegral.algebraMap ?_) (hb _)
  rw [cramer_apply]
  apply IsIntegral.det
  intro m n
  rw [updateCol_apply]
  split
  · rw [Module.Basis.trace_traceDual_mul]
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  · exact isIntegral_trace ((hb m).mul (hb n))

variable [IsDomain R] [IsFractionRing R K] [Algebra R A] [Module.Finite R A]
  [IsIntegrallyClosed A] [Algebra A L] [IsFractionRing A L] [IsScalarTower R A L]

include R A in
lemma finiteField : FiniteDimensional K L := by
  have := IsIntegralClosure.isLocalization R K L A
  exact .of_isLocalization R A R⁰

/-- Uniform identity with both families of multipliers in A. -/
lemma trace_identity [IsIntegrallyClosed R] :
    ∃ d : R, d ≠ 0 ∧ ∃ (s : Finset L) (b c : s → A),
      ∀ z : L, algebraMap R L d * z =
        ∑ i, trace K L (z * algebraMap A L (b i)) • algebraMap A L (c i) := by
  classical
  have := finiteField (R := R) (A := A) (K := K) (L := L)
  obtain ⟨s,B,hB⟩ := FiniteDimensional.exists_is_basis_integral R K L
  obtain ⟨d,hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp (discr_isIntegral K hB)
  choose b hb using fun i => (IsIntegralClosure.isIntegral_iff (A := A)).mp (hB i)
  choose c hc using fun i => (IsIntegralClosure.isIntegral_iff (A := A)).mp (dual_integral B hB i)
  refine ⟨d, fun h => discr_not_zero_of_basis K B ?_, s, b, c, fun z => ?_⟩
  · rw [← hd,h,map_zero]
  · rw [IsScalarTower.algebraMap_apply R K L, hd, ← Algebra.smul_def,
      ← B.traceDual.sum_repr z, Finset.smul_sum]
    simp_rw [B.traceDual.sum_repr, hb, hc, Module.Basis.traceDual_repr_apply, traceForm_apply]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
end
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open SchemeFoundations.LineBundles (unit)
open Specs.SchemeFoundations.ReesCohomologyFiniteness (baseMul baseSection)
open Specs.SchemeFoundations.AcyclicPushforwardCohomology
open Specs.SchemeFoundations.DerivedSchemeSections
open private cohomology_baseMul from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ReesCohomologyFiniteness
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {A : CommRingCat.{u}} {Y Z T : Scheme.{u}}
lemma derived_additive {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [EnoughInjectives C] (G : C ⥤ D) [G.Additive] (n : ℕ) : (G.rightDerived n).Additive := by
  constructor
  intro X Y f g
  let I := injectiveResolution X
  let J := injectiveResolution Y
  have hf := InjectiveResolution.desc_commutes_zero f J I
  have hg := InjectiveResolution.desc_commutes_zero g J I
  have he : I.ι.f 0 ≫ (InjectiveResolution.desc f J I + InjectiveResolution.desc g J I).f 0 =
      (f+g) ≫ J.ι.f 0 := by
    rw [HomologicalComplex.add_f_apply, Preadditive.comp_add, hf, hg, Preadditive.add_comp]
  rw [← cancel_mono (J.isoRightDerivedObj G n).hom, Preadditive.add_comp,
    InjectiveResolution.isoRightDerivedObj_hom_naturality _ I J _ he,
    InjectiveResolution.isoRightDerivedObj_hom_naturality _ I J _ hf,
    InjectiveResolution.isoRightDerivedObj_hom_naturality _ I J _ hg,
    Functor.map_add, Preadditive.comp_add]


lemma sum_vanish (h : Subsingleton ((cohomology (X := T) ⊤ 1).obj (unit T)))
    (F : T.Modules) {ι : Type u} [Fintype ι] (p : ι → (F ⟶ unit T))
    (q : ι → (unit T ⟶ F)) :
    (cohomology (X := T) ⊤ 1).map (∑ i, p i ≫ q i) = 0 := by
  have : (cohomology (X := T) ⊤ 1).Additive := derived_additive _ _
  rw [Functor.map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [Functor.map_comp, (ModuleCat.isZero_iff_subsingleton.mpr h).eq_of_tgt
    ((cohomology (X := T) ⊤ 1).map (p i)) 0, Limits.zero_comp]

open SchemeFoundations.DerivedSchemeSections (inverseImageScalars sections)
open AdvancedHomologicalAlgebra.GrothendieckSpectralSequence
lemma finite_vanish (g : Z ⟶ T) (F : Z.Modules)
    (L : Package (Scheme.Modules.pushforward g) (sections ⊤))
    [IsIso ((rowEdgeValue g ⊤ L 1).app F)] (a : F ⟶ F)
    (ha : (cohomology (X := T) ⊤ 1).map ((Scheme.Modules.pushforward g).map a) = 0) :
    (cohomology (X := Z) ⊤ 1).map a = 0 := by
  have h := (rowEdgeValue g ⊤ L 1).naturality a
  simp only [Functor.comp_map] at h
  rw [ha, Limits.zero_comp] at h
  have he : (inverseImageScalars g ⊤).map ((cohomology (g ⁻¹ᵁ ⊤) 1).map a) = 0 := by
    rw [← cancel_epi ((rowEdgeValue g ⊤ L 1).app F), Limits.comp_zero]
    exact h.symm
  have : (inverseImageScalars g ⊤).Faithful := by unfold inverseImageScalars; infer_instance
  have hz := (inverseImageScalars g ⊤).map_injective (he.trans (Functor.map_zero _ _ _).symm)
  rw [Scheme.Hom.preimage_top] at hz
  exact hz

lemma scalar_push (π : Z ⟶ Y) (f : Y ⟶ Spec A) (a : A) (F : Z.Modules) :
    (Scheme.Modules.pushforward π).map (baseMul (π ≫ f) F a) =
      baseMul f ((Scheme.Modules.pushforward π).obj F) a := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have e : baseSection (π ≫ f) (π ⁻¹ᵁ U.unop) = baseSection f U.unop ≫ π.app U.unop := by
    simp [baseSection, Scheme.Hom.appLE]
  change F.val.obj (Opposite.op (π ⁻¹ᵁ U.unop)) at x
  change baseSection (π ≫ f) (π ⁻¹ᵁ U.unop) a • x = π.app U.unop (baseSection f U.unop a) • x
  rw [e]
  rfl

lemma descend_scalar (π : Z ⟶ Y) (f : Y ⟶ Spec A) (a : A)
    (L : Package (Scheme.Modules.pushforward π) (sections ⊤))
    [Mono ((rowEdgeValue π ⊤ L 1).app (unit Z))]
    (e : unit Y ≅ (Scheme.Modules.pushforward π).obj (unit Z))
    (hz : (cohomology (X := Z) ⊤ 1).map (baseMul (π ≫ f) (unit Z) a) = 0) :
    ∀ x : (baseCohomology f ⊤ 1).obj (unit Y), a • x = 0 := by
  let H := cohomology (X := Y) ⊤ 1
  have hz' : (cohomology (π ⁻¹ᵁ ⊤) 1).map (baseMul (π ≫ f) (unit Z) a) = 0 := by
    rw [Scheme.Hom.preimage_top]
    exact hz
  have he := (rowEdgeValue π ⊤ L 1).naturality (baseMul (π ≫ f) (unit Z) a)
  simp only [Functor.comp_map, hz', Functor.map_zero, Limits.comp_zero, scalar_push] at he
  have h : H.map (baseMul f _ a) ≫ H.map e.hom =
      H.map e.hom ≫ H.map (baseMul f _ a) := by
    rw [← H.map_comp, ← H.map_comp]
    congr 1
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ((e.hom.val.app U).hom.map_smul (baseSection f U.unop a) x)
  have h0 : H.map (baseMul f (unit Y) a) = 0 := by
    rw [← cancel_mono (H.map e.hom), h, Limits.zero_comp,
      ← cancel_mono ((rowEdgeValue π ⊤ L 1).app (unit Z)), Category.assoc, he,
      Limits.comp_zero, Limits.zero_comp]
  unfold H cohomology at h0
  rw [cohomology_baseMul] at h0
  intro x
  exact congrArg (fun m : ModuleCat.of _ _ ⟶ _ => m
    (show (cohomology (X := Y) ⊤ 1).obj (unit Y) from x)) h0
section
open Specs.SchemeFoundations.NormalSchemes (isNormal)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable [IsIntegral T] [IsIntegral Z] {K L : Type u} [Field K] [Field L]
  [Algebra K L] [FiniteDimensional K L]

def ev {X : Scheme.{u}} [IsIntegral X] {E : Type u} [Field E]
    (j : X.functionField ⟶ CommRingCat.of E) (U : X.Opens) [Nonempty U] :
    Γ(X,U) →+* E := (X.germToFunctionField U ≫ j).hom

lemma ev_inj {X : Scheme.{u}} [IsIntegral X] {E : Type u} [Field E]
    (j : X.functionField ⟶ CommRingCat.of E) (U : X.Opens) [Nonempty U] :
    Function.Injective (ev j U) :=
  j.hom.injective.comp (X.germToFunctionField_injective U)

lemma ev_res {X : Scheme.{u}} [IsIntegral X] {E : Type u} [Field E]
    (j : X.functionField ⟶ CommRingCat.of E) {U V : X.Opens} [Nonempty U] [Nonempty V]
    (i : V ⟶ U) (x : Γ(X,U)) : ev j V (X.presheaf.map i.op x) = ev j U x := by
  unfold ev
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, Scheme.germToFunctionField]
  congr 1
  exact X.presheaf.germ_res_apply i _ _ x

lemma lift_ev (j : T.functionField ⟶ CommRingCat.of K)
    (U : T.Opens) [Nonempty U] (z : K)
    (h : ∀ V : T.Opens, V ≤ U → IsAffineOpen V → ∀ [Nonempty V], ∃ y, ev j V y = z) :
    ∃ y, ev j U y = z := by
  let I := {V : T.Opens // V ≤ U ∧ IsAffineOpen V ∧ Nonempty V}
  let O : I → T.Opens := Subtype.val
  have hne (i : I) : Nonempty (O i) := i.2.2.2
  have cov : U ≤ iSup O := by
    intro x hx
    obtain ⟨V,hV,hxV,hle⟩ := exists_isAffineOpen_mem_and_subset (X := T) hx
    exact Opens.mem_iSup.mpr ⟨⟨V,hle,hV,⟨⟨x,hxV⟩⟩⟩,hxV⟩
  choose y hy using fun i : I => @h (O i) i.2.1 i.2.2.1 (hne i)
  have compat : TopCat.Presheaf.IsCompatible T.presheaf O y := by
    intro i l
    have hmeet : Nonempty (O i ⊓ O l : T.Opens) := ⟨⟨genericPoint T,
      (genericPoint_spec T).mem_open_set_iff (O i).isOpen |>.mpr (by simpa using hne i),
      (genericPoint_spec T).mem_open_set_iff (O l).isOpen |>.mpr (by simpa using hne l)⟩⟩
    apply @ev_inj T _ K _ j (O i ⊓ O l) hmeet
    rw [ev_res,ev_res,hy,hy]
  obtain ⟨x,hx,_⟩ := T.sheaf.existsUnique_gluing' O U (fun i => homOfLE i.2.1) cov y compat
  obtain ⟨u⟩ := (inferInstance : Nonempty U)
  obtain ⟨i,_⟩ := Opens.mem_iSup.mp (cov u.property)
  exact ⟨x,by rw [← ev_res j (homOfLE (show O i ≤ U from i.2.1)) x]; exact (congrArg (ev j (O i)) (hx i)).trans (hy i)⟩

variable (g : Z ⟶ T) [IsDominant g] [IsFinite g]
local instance pre_ne (U : T.Opens) [Nonempty U] : Nonempty (g ⁻¹ᵁ U : Z.Opens) :=
  ⟨⟨genericPoint Z, by
    change g (genericPoint Z) ∈ U
    rw [SchemeFoundations.DivisorSpecs.generic_image g]
    exact (genericPoint_spec T).mem_open_set_iff U.isOpen |>.mpr (by simpa using ‹Nonempty U›)⟩⟩

variable (j : T.functionField ≅ CommRingCat.of K) (l : Z.functionField ⟶ CommRingCat.of L)
    (comm : ∀ (U : T.Opens) [Nonempty U] (x : Γ(T,U)),
      ev l (g ⁻¹ᵁ U) (g.app U x) = algebraMap K L (ev j.hom U x))
    (hn : isNormal T)
include comm hn in
lemma existsTrace (U : T.Opens) [Nonempty U] (x : Γ(Z,g ⁻¹ᵁ U)) :
    ∃ y, ev j.hom U y = Algebra.trace K L (ev l (g ⁻¹ᵁ U) x) := by
  apply lift_ev
  intro V hV ha hne
  let B := Γ(T,V)
  let C := Γ(Z,g ⁻¹ᵁ V)
  let : Algebra B K := (ev j.hom V).toAlgebra
  let : Algebra B L := ((algebraMap K L).comp (ev j.hom V)).toAlgebra
  have : IsScalarTower B K L := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra B C := (g.app V).hom.toAlgebra
  have : IsIntegrallyClosed B :=
    SchemeFoundations.NormalizationDominantFactorization.isIntegrallyClosed_sections hn V ha
  have : IsFractionRing B T.functionField := functionField_isFractionRing_of_isAffineOpen T V ha
  let e : T.functionField ≃ₐ[B] K := { j.commRingCatIsoToRingEquiv with commutes' := fun _ => rfl }
  have : IsFractionRing B K := IsFractionRing.of_algEquiv e
  let m : C →ₐ[B] L := { ev l (g ⁻¹ᵁ V) with commutes' := comm V }
  let i : g ⁻¹ᵁ V ⟶ g ⁻¹ᵁ U := homOfLE (g.preimage_mono hV)
  have hx : _root_.IsIntegral B (Z.presheaf.map i.op x) :=
    by
      have : Module.Finite B C := IsFinite.finite_app g V ha
      exact Algebra.IsIntegral.isIntegral _
  have hx' : _root_.IsIntegral B (ev l (g ⁻¹ᵁ U) x) := by
    rw [← ev_res l i x]
    exact hx.map m
  exact (isIntegrallyClosed_iff (R := B) K).mp inferInstance (Algebra.isIntegral_trace hx')
include comm hn in
lemma trace_map :
    ∃ p : (Scheme.Modules.pushforward g).obj (unit Z) ⟶ unit T,
      ∀ (U : T.Opens) [Nonempty U] (x : Γ(Z,g ⁻¹ᵁ U)),
        ev j.hom U (p.val.app (Opposite.op U) x) = Algebra.trace K L (ev l (g ⁻¹ᵁ U) x) := by
  classical
  have ex (U : T.Opens) (x : Γ(Z,g ⁻¹ᵁ U)) :
      ∃ y : Γ(T,U), ∀ [Nonempty U], ev j.hom U y = Algebra.trace K L (ev l (g ⁻¹ᵁ U) x) := by
    by_cases h : Nonempty U
    · obtain ⟨y,hy⟩ := existsTrace g j l comm hn U x
      exact ⟨y,fun [_] => hy⟩
    · exact ⟨0,by intro hu; exact (h hu).elim⟩
  choose t ht using ex
  have empty (U : T.Opens) (h : ¬ Nonempty U) : Subsingleton Γ(T,U) := by
    have e : U = ⊥ := eq_bot_iff.mpr fun x hx => (h ⟨⟨x,hx⟩⟩).elim
    rw [e]
    infer_instance
  let m (U : T.Opens) :
      ((Scheme.Modules.pushforward g).obj (unit Z)).val.obj (Opposite.op U) ⟶
        (unit T).val.obj (Opposite.op U) :=
    letI : Algebra Γ(T,U) Γ(Z,g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
    ModuleCat.ofHom (R := Γ(T,U)) (X := Γ(Z,g ⁻¹ᵁ U)) (Y := Γ(T,U)) {
      toFun := t U
      map_add' := fun x y => by
        change t U (x + y) = t U x + t U y
        by_cases h : Nonempty U
        · apply ev_inj j.hom U
          rw [map_add,ht,ht,ht,map_add,map_add]
        · exact (empty U h).elim _ _
      map_smul' := fun a x => by
        change Γ(T,U) at a
        change Γ(Z,g ⁻¹ᵁ U) at x
        change t U (g.app U a * x) = a * t U x
        by_cases h : Nonempty U
        · apply ev_inj j.hom U
          rw [map_mul,ht,ht,map_mul,comm,← Algebra.smul_def,map_smul,smul_eq_mul]
        · exact (empty U h).elim _ _ }
  refine ⟨⟨⟨fun U => m U.unop, ?_⟩⟩, fun U _ x => ht U x⟩
  intro U V i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let r := (Opens.map g.base).map i.unop
  change t V.unop (Z.presheaf.map r.op x) = T.presheaf.map i (t U.unop x)
  by_cases h : Nonempty V.unop
  · have : Nonempty U.unop := ⟨⟨h.some.val,i.unop.le h.some.property⟩⟩
    apply ev_inj j.hom V.unop
    rw [ht,ev_res]
    exact ((ev_res j.hom i.unop (t U.unop x)).trans (ht U.unop x)).symm
  · exact (empty V.unop h).elim _ _

abbrev pushed (g : Z ⟶ T) := (Scheme.Modules.pushforward g).obj (unit Z)
def appAt (U : T.Opens) (x : Γ(Z,g ⁻¹ᵁ U)) :
    (pushed g ⟶ pushed g) →+ Γ(Z,g ⁻¹ᵁ U) where
  toFun a := a.val.app (Opposite.op U) x
  map_zero' := rfl
  map_add' _ _ := rfl

include comm hn in
lemma factor [Algebra A L] (f : Z ⟶ Spec A)
    (hf : ∀ (V : Z.Opens) [Nonempty V] (a : A), ev l V (baseSection f V a) = algebraMap A L a)
    {ι : Type u} [Fintype ι] (a : A) (b c : ι → A)
    (ident : ∀ z : L, algebraMap A L a * z =
      ∑ i, Algebra.trace K L (z * algebraMap A L (b i)) • algebraMap A L (c i)) :
    ∃ (p : ι → (pushed g ⟶ unit T)) (q : ι → (unit T ⟶ pushed g)),
      (Scheme.Modules.pushforward g).map (baseMul f (unit Z) a) = ∑ i, p i ≫ q i := by
  obtain ⟨tr,htr⟩ := trace_map g j l comm hn
  let mul (x : A) := (Scheme.Modules.pushforward g).map (baseMul f (unit Z) x)
  let u : unit T ⟶ pushed g := SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom
  refine ⟨fun i => mul (b i) ≫ tr, fun i => u ≫ mul (c i), ?_⟩
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change Γ(Z,g ⁻¹ᵁ U.unop) at x
  change baseSection f (g ⁻¹ᵁ U.unop) a * x = appAt g U.unop x (∑ i, (mul (b i) ≫ tr) ≫ u ≫ mul (c i))
  by_cases h : Nonempty U.unop
  · apply ev_inj l _
    rw [map_sum,map_sum,map_mul,hf,ident]
    apply Finset.sum_congr rfl
    intro i _
    let V := g ⁻¹ᵁ U.unop
    change _ = ev l V (baseSection f V (c i) *
      g.app U.unop (tr.val.app U (baseSection f V (b i) * x)))
    rw [map_mul (ev l V),hf,comm,htr U.unop,map_mul (ev l V),hf,Algebra.smul_def,mul_comm (algebraMap A L (b i)),mul_comm]
  · have e : g ⁻¹ᵁ U.unop = ⊥ := eq_bot_iff.mpr fun z hz => (h ⟨⟨g z,hz⟩⟩).elim
    have : Subsingleton Γ(Z,g ⁻¹ᵁ U.unop) := by rw [e]; infer_instance
    exact Subsingleton.elim _ _
end
open Specs.SchemeFoundations.IntegralSchemeNormalization
open Specs.SchemeFoundations.NormalSchemes (isNormal)
open SURA09
open SchemeFoundations.DivisorSpecs (functionFieldPullback generic_image)
open private genericMem genericIso from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalSet
open private isIso_stalkMap_of_restrict from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization
open private exists_basicOpen_isIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationOnNormalLocus
open private blowup_isProper from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactoringThroughTargetPointBlowup
open Specs.SchemeFoundations.BlowupOfIdeal (blowup)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
local notation:max "𝕊" R:max => Spec (CommRingCat.of R)

lemma genericSquare [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    (f : Y ⟶ Spec A) (hm : IsModification f) (L : Type u) [Field L] [Algebra A L]
    [IsFractionRing A L] :
    ∃ p : 𝕊 L ⟶ Y, IsPullback p (𝟙 _) f (Spec.map (CommRingCat.ofHom (algebraMap A L))) := by
  have hn : isNormal (Spec A) := by
    intro x
    have := isIntegrallyClosed_of_isLocalization (Localization.AtPrime x.asIdeal)
      x.asIdeal.primeCompl x.asIdeal.primeCompl_le_nonZeroDivisors
    exact ⟨inferInstance, IsIntegrallyClosed.of_equiv
      (Spec.stalkIso A x).commRingCatIsoToRingEquiv.symm⟩
  obtain ⟨_,_,_,hb⟩ := hm
  obtain ⟨_,_⟩ := genericIso f hb
  obtain ⟨U,hu,hi⟩ := genericMem f hn
  let s := Spec.map (CommRingCat.ofHom (algebraMap A L))
  have : IsDominant s := fractionDominant
  have h : Set.range s ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (genericPoint (𝕊 L)),generic_image s]
    exact hu
  let v := IsOpenImmersion.lift U.ι s h
  have e : IsPullback (v ≫ inv (f ∣_ U)) (𝟙 _) (f ∣_ U) v := .of_vert_isIso ⟨by simp⟩
  have E := e.paste_horiz (isPullback_morphismRestrict f U).flip
  rw [show v ≫ U.ι = s from IsOpenImmersion.lift_fac _ _ _] at E
  exact ⟨_,E⟩

lemma dominant_of_generic [IsIntegral Z] [IsIntegral T] (g : Z ⟶ T)
    (h : g (genericPoint Z) = genericPoint T) : IsDominant g :=
  ⟨(show Dense {genericPoint T} from dense_iff_closure_eq.mpr (genericPoint_closure T)).mono
    (Set.singleton_subset_iff.mpr ⟨_,h⟩)⟩

lemma dom_cancel [IsIntegral Z] [IsIntegral T] [IsIntegral Y] (g : Z ⟶ T) (s : T ⟶ Y)
    [IsDominant (g ≫ s)] (U : Y.Opens) (h : genericPoint Y ∈ U) [IsIso (s ∣_ U)] :
    IsDominant g ∧ IsDominant s ∧ IsIso (s.stalkMap (genericPoint T)) := by
  have hd := IsDominant.of_comp g s
  have e : s (g (genericPoint Z)) = genericPoint Y := generic_image (g ≫ s)
  have e' := generic_image s
  have h₁ : s (g (genericPoint Z)) ∈ U := e.symm ▸ h
  have h₂ : s (genericPoint T) ∈ U := e'.symm ▸ h
  refine ⟨dominant_of_generic g ?_,hd,isIso_stalkMap_of_restrict s U _ h₂⟩
  let x : s ⁻¹ᵁ U := ⟨_,h₁⟩
  let y : s ⁻¹ᵁ U := ⟨_,h₂⟩
  exact congrArg Subtype.val ((s ∣_ U).injective (a₁ := x) (a₂ := y)
    (Subtype.ext (by simpa only [morphismRestrict_base_coe] using e.trans e'.symm)))

lemma normalized_model (k : Type u) [Field k] [IsAlgClosed k]
    (I : (Spec (surfaceSeriesBase k)).IdealSheafData)
    [IsIntegral (blowup _ I).left] [IsIntegral Z]
    (q : Spec (blowup _ I).left.functionField ⟶ (blowup _ I).left)
    (hq : q = genericPointMorphism _) (g : Z ⟶ q.normalization)
    [IsDominant (g ≫ q.fromNormalization ≫ (blowup _ I).hom)] :
    let B := blowup _ I
    ∃ _ : IsIntegral q.normalization, isNormal q.normalization ∧
      RegularModelHOne.Vanishes q.normalization ∧ IsDominant g ∧
      IsDominant (q.fromNormalization ≫ B.hom) ∧
      IsIso ((q.fromNormalization ≫ B.hom).stalkMap (genericPoint q.normalization)) := by
  subst q
  let S := Spec (surfaceSeriesBase k)
  let B := blowup S I
  have : IsDomain (MvPowerSeries (Fin 2) k) := NoZeroDivisors.to_isDomain _
  have hi : I ≠ ⊥ := by
    intro h
    subst I
    exact (SchemeFoundations.BlowupUniversalProperty.boundaryCases.1 S).false (genericPoint _)
  have hu : genericPoint S ∈ I.support.compl := by
    change genericPoint S ∉ (I.support : Set S)
    intro h
    apply hi
    apply Scheme.IdealSheafData.support_eq_top_iff.mp
    apply SetLike.ext'
    apply Set.eq_univ_of_univ_subset
    rw [← (genericPoint_spec S).def]
    exact closure_minimal (Set.singleton_subset_iff.mpr h) I.support.isClosed
  have := SchemeFoundations.NormalizationAffineComparison.integral_normalization B.left
  let v := fromNormalization B.left
  have : IsDominant ((g ≫ v) ≫ B.hom) := by rw [Category.assoc]; infer_instance
  have := SchemeFoundations.BlowupUniversalProperty.offCenter S I
  obtain ⟨d,db,ib⟩ := dom_cancel (g ≫ v) B.hom _ hu
  have := blowup_isProper S I
  have hd := ModelDimension.birational B.hom
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).le.trans (ModelDimension.powerSeries k))
    (generic_image B.hom) (ConcreteCategory.bijective_of_isIso _)
  have hfin := SurfaceModels.finite (SurfaceModels.overBase (.series k) B.hom hd).1
  obtain ⟨U,hU,hη,_⟩ := exists_isAffineOpen_mem_and_subset (X := B.left)
    (show genericPoint B.left ∈ (⊤ : B.left.Opens) from trivial)
  obtain ⟨a,ha,ea⟩ := exists_basicOpen_isIso hU hη
    (SchemeFoundations.NormalizationOnNormalLocus.genericPoint_mem_normalLocus B.left)
  obtain ⟨dg,dv,iv⟩ := dom_cancel g v _ ha
  refine ⟨inferInstance,SchemeFoundations.NormalizationAffineComparison.normal_normalization B.left,RegularModelHOne.vanishing k I hi hfin,dg, inferInstance,?_⟩
  change IsIso ((v ≫ B.hom).stalkMap (genericPoint (normalization B.left)))
  have : IsIso (B.hom.stalkMap (v (genericPoint (normalization B.left)))) := by rw [generic_image v]; exact ib
  rw [Scheme.Hom.stalkMap_comp]
  infer_instance
lemma field_section [IsIntegral Y] [IsIntegral T] (g : Y ⟶ T) [IsDominant g]
    (U : T.Opens) [Nonempty U] [Nonempty (g ⁻¹ᵁ U : Y.Opens)] :
    T.germToFunctionField U ≫ CommRingCat.ofHom (functionFieldPullback g) =
      g.app U ≫ Y.germToFunctionField (g ⁻¹ᵁ U) := by
  change T.germToFunctionField U ≫ (T.presheaf.stalkCongr
    (Inseparable.of_eq (generic_image g).symm)).hom ≫ g.stalkMap (genericPoint Y) = _
  simp only [TopCat.Presheaf.stalkCongr_hom, Scheme.germToFunctionField]
  rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes,g.germ_stalkMap]

local instance topNE (X : Scheme.{u}) [IsIntegral X] : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X,trivial⟩⟩
lemma field_base [IsIntegral Y] [IsDomain A] (f : Y ⟶ Spec A) [IsDominant f] :
    (Scheme.ΓSpecIso A).inv ≫ f.appTop ≫ Y.germToFunctionField ⊤ =
      CommRingCat.ofHom (algebraMap A (Spec A).functionField) ≫
        CommRingCat.ofHom (functionFieldPullback f) := by
  have : Nonempty (f ⁻¹ᵁ ⊤ : Y.Opens) := by rw [Scheme.Hom.preimage_top]; infer_instance
  have e := field_section f ⊤
  change _ = f.appTop ≫ Y.germToFunctionField ⊤ at e
  rw [← e, ← Category.assoc]
  rfl

lemma field_identification [IsIntegral Y] [IsDomain A] (f : Y ⟶ Spec A) [IsDominant f]
    [IsIso (f.stalkMap (genericPoint Y))] (L : Type u) [Field L] [Algebra A L]
    [IsFractionRing A L] :
    ∃ l : Y.functionField ≅ CommRingCat.of L,
      (Scheme.ΓSpecIso A).inv ≫ f.appTop ≫ Y.germToFunctionField ⊤ ≫ l.hom =
        CommRingCat.ofHom (algebraMap A L) := by
  let e := IsLocalization.algEquiv A⁰ (Spec A).functionField L
  let i := CommRingCat.ofHom (functionFieldPullback f)
  have : IsIso i := fieldIso f
  refine ⟨(asIso i).symm ≪≫ e.toRingEquiv.toCommRingCatIso, ?_⟩
  rw [← Category.assoc, ← Category.assoc,Category.assoc (Scheme.ΓSpecIso A).inv,
    field_base]
  simp only [Iso.trans_hom,Iso.symm_hom,asIso_inv,Category.assoc]
  rw [show CommRingCat.ofHom (functionFieldPullback f) = i from rfl,IsIso.hom_inv_id_assoc]
  ext x
  exact e.commutes x
section
variable {R K L : Type u} [CommRing R] [IsDomain R] [Field K] [Field L]
  [Algebra R A] [Algebra A L] [Algebra R K] [IsFractionRing R K] [Algebra K L]
  [Algebra R L] [IsScalarTower R A L] [IsScalarTower R K L]

omit [IsDomain R] in
lemma compatible [IsIntegral Z] [IsIntegral T] (g : Z ⟶ T) [IsDominant g]
    (f : Z ⟶ Spec A) (s : T ⟶ 𝕊 R)
    (w : f ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) = g ≫ s)
    (j : T.functionField ≅ CommRingCat.of K) (l : Z.functionField ≅ CommRingCat.of L)
    (hj : (Scheme.ΓSpecIso (.of R)).inv ≫ s.appTop ≫ T.germToFunctionField ⊤ ≫ j.hom =
      CommRingCat.ofHom (algebraMap R K))
    (hl : (Scheme.ΓSpecIso A).inv ≫ f.appTop ≫ Z.germToFunctionField ⊤ ≫ l.hom =
      CommRingCat.ofHom (algebraMap A L)) :
    CommRingCat.ofHom (functionFieldPullback g) ≫ l.hom =
      j.hom ≫ CommRingCat.ofHom (algebraMap K L) := by
  let b := CommRingCat.ofHom (algebraMap R A)
  let c := CommRingCat.ofHom (functionFieldPullback g)
  have : Nonempty (g ⁻¹ᵁ ⊤ : Z.Opens) := by rw [Scheme.Hom.preimage_top]; infer_instance
  have e : T.germToFunctionField ⊤ ≫ c = g.appTop ≫ Z.germToFunctionField ⊤ :=
    field_section g ⊤
  have t : CommRingCat.ofHom (algebraMap R K) ≫ j.inv ≫ c ≫ l.hom =
      CommRingCat.ofHom (algebraMap R K) ≫ CommRingCat.ofHom (algebraMap K L) := by
    rw [← hj,Category.assoc,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,
      ← Category.assoc (T.germToFunctionField ⊤),e,Category.assoc,
      ← Category.assoc s.appTop,← Scheme.Hom.comp_appTop,← w,Scheme.Hom.comp_appTop,
      Category.assoc,← Category.assoc (Scheme.ΓSpecIso _).inv,← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc,hl,hj]
    ext r
    exact (IsScalarTower.algebraMap_apply R A L r).symm.trans
      (IsScalarTower.algebraMap_apply R K L r)
  have he : j.inv ≫ c ≫ l.hom = CommRingCat.ofHom (algebraMap K L) := by
    apply CommRingCat.hom_ext
    exact IsFractionRing.ringHom_ext (A := R) fun r => congrArg
      (fun m : CommRingCat.of R ⟶ CommRingCat.of L => m r) t
  rw [← he,Iso.hom_inv_id_assoc]
end
open private structureQC from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PointBlowupColengthDescent

section
variable {R K L : Type u} [CommRing R] [IsDomain R] [Field K] [Field L]
  [Algebra R A] [Algebra A L] [Algebra R K] [IsFractionRing R K] [Algebra K L]
  [Algebra R L] [IsScalarTower R A L] [IsScalarTower R K L]
  [IsDomain A] [IsFractionRing A L] [FiniteDimensional K L]

attribute [local instance] pre_ne
lemma onModel [IsIntegral Z] [IsIntegral T] (g : Z ⟶ T) [IsDominant g] [IsFinite g]
    (f : Z ⟶ Spec A) [IsDominant f] [IsIso (f.stalkMap (genericPoint Z))]
    (s : T ⟶ 𝕊 R) [IsDominant s] [IsIso (s.stalkMap (genericPoint T))]
    (w : f ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) = g ≫ s)
    (hn : isNormal T) (hv : RegularModelHOne.Vanishes T)
    {ι : Type u} [Fintype ι] (a : A) (b c : ι → A)
    (ident : ∀ z : L, algebraMap A L a * z =
      ∑ i, Algebra.trace K L (z * algebraMap A L (b i)) • algebraMap A L (c i)) :
    (cohomology (X := Z) ⊤ 1).map (baseMul f (unit Z) a) = 0 := by
  obtain ⟨j,hj⟩ := field_identification s K
  obtain ⟨l,hl⟩ := field_identification f L
  have he := compatible g f s w j l hj hl
  have comm (U : T.Opens) [Nonempty U] (x : Γ(T,U)) :
      ev l.hom (g ⁻¹ᵁ U) (g.app U x) = algebraMap K L (ev j.hom U x) := by
    have eq := congrArg (fun m => m ≫ l.hom) (field_section g U)
    rw [Category.assoc,he,Category.assoc] at eq
    exact congrArg (fun m : Γ(T,U) ⟶ CommRingCat.of L => m x) eq.symm
  have hf (V : Z.Opens) [Nonempty V] (x : A) :
      ev l.hom V (baseSection f V x) = algebraMap A L x := by
    have e : baseSection f V = (Scheme.ΓSpecIso A).inv ≫ f.appTop ≫
        Z.presheaf.map (homOfLE le_top : V ⟶ ⊤).op := rfl
    rw [e,CommRingCat.comp_apply,CommRingCat.comp_apply,ev_res]
    exact congrArg (fun m : A ⟶ CommRingCat.of L => m x) hl
  obtain ⟨p,q,hpq⟩ := factor g j l.hom comm hn f hf a b c ident
  obtain ⟨P,hP⟩ := ZCoh.affineComparison g ⊤
  have := hP (unit Z) (structureQC Z) 1
  apply finite_vanish g (unit Z) P
  rw [hpq]
  exact sum_vanish hv _ p q

omit [IsDomain A] in
lemma descendModel [IsIntegral Y] [IsIntegral Z] (π : Z ⟶ Y) [IsProper π]
    [IsDominant π] [IsIso (π.stalkMap (genericPoint Z))] (hn : isNormal Y)
    (f : Y ⟶ Spec A) (a : A)
    (hz : (cohomology (X := Z) ⊤ 1).map (baseMul (π ≫ f) (unit Z) a) = 0) :
    ∀ x : (baseCohomology f ⊤ 1).obj (unit Y), a • x = 0 := by
  have := RegularModelHOne.structureIso π hn
  obtain ⟨P,E,_⟩ := SchemeFoundations.AcyclicPushforwardCohomology.leray π ⊤
  have := (Leray.exact_boundary π ⊤ P E (unit Z)).mono
  exact descend_scalar π f a P (asIso (Leray.structureMap π)) hz
end

lemma model_bound (k : Type u) [Field k] [IsAlgClosed k] :
    let R := MvPowerSeries (Fin 2) k
    ∀ [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
      [Algebra R A] [Module.Finite R A]
      (K L : Type u) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
      [Algebra A L] [IsFractionRing A L] [Algebra R L] [Algebra K L]
      [IsScalarTower R A L] [IsScalarTower R K L] [Algebra.IsSeparable K L]
      {ι : Type u} [Fintype ι] (a : A) (b c : ι → A),
      (∀ z : L, algebraMap A L a * z =
        ∑ i, Algebra.trace K L (z * algebraMap A L (b i)) • algebraMap A L (c i)) →
      ∀ (f : Y ⟶ Spec A), IsNormalModification f →
      ∀ x : (baseCohomology f ⊤ 1).obj (unit Y), a • x = 0 := by
  intro R _ _ _ _ _ K L _ _ _ _ _ _ _ _ _ _ _ ι _ a b c ident f hm
  have : IsDomain R := NoZeroDivisors.to_isDomain _
  have := IsIntegralClosure.isLocalization R K L A
  have : FiniteDimensional K L := .of_isLocalization R A R⁰
  let h := Spec.map (CommRingCat.ofHom (algebraMap R A))
  have : IsFinite h := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have hY := hm.1.2.1
  have hp := hm.1.2.2.1
  obtain ⟨df,if'⟩ := genericIso f hm.1.2.2.2
  obtain ⟨p,hp'⟩ := genericSquare f hm.1 L
  have sq : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap A L)))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) h
      (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
    (CommRingCat.isPushout_iff_isPushout.mpr
      (Algebra.isPushout_of_isLocalization R⁰ K A L)).op.flip.map Scheme.Spec
  have e := hp'.paste_vert sq
  rw [Category.id_comp] at e
  obtain ⟨I,hB,Z,hZ,g,π,_,hg,hπ,w,eg,ig⟩ := SURA09.finiteModels k K L Y (f ≫ h) p e
  let B := blowup (Spec (surfaceSeriesBase k)) I
  let q := extensionPoint B.left B.left.functionField
  have := dominant_of_generic π eg
  have dh : IsDominant h := by
    have : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap A L)) ≫ h) := by
      rw [sq.w]
      have : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
        pointDominant _ (genericPoint (𝕊 L)) (Subsingleton.elim _ _)
      have : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap R K))) := fractionDominant
      infer_instance
    exact IsDominant.of_comp (Spec.map (CommRingCat.ofHom (algebraMap A L))) h
  have : IsDominant (g ≫ q.fromNormalization ≫ B.hom) := by rw [← w]; infer_instance
  have eq : q = genericPointMorphism B.left := by
    change Spec.map (𝟙 B.left.functionField) ≫ _ = _
    simp
  obtain ⟨hT,hn,hv,dg,ds,is⟩ := normalized_model k I q eq g
  have hst : IsIso ((π ≫ f).stalkMap (genericPoint Z)) := by
    have : IsIso (f.stalkMap (π (genericPoint Z))) := by rw [eg]; exact if'
    rw [Scheme.Hom.stalkMap_comp]
    infer_instance
  apply descendModel π hm.2
  exact onModel g (π ≫ f) (q.fromNormalization ≫ B.hom) (by rw [Category.assoc]; exact w)
    hn hv a b c ident

/-- A single trace discriminant works on every normal modification.
The full H¹ then agrees with its fixed-element torsion. -/
theorem uniformBound : Specs.GeoVolumeTwo.TraceBound.uniformBound.{u} := by
  intro k _ _ R A _ _ _ _ _ _ _ _ hinj hd K L _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨hdom,hreg,_,_,_,_⟩ := CommutativeAlgebraNotes.CompleteRegularPowerSeries.overField k 2
  have : IsIntegrallyClosed R := (AdvCommAlg.Normality.isNormal_iff_isIntegrallyClosed R).mp
    (AdvCommAlg.Normality.isNormal_of_regular_at_every_prime R
      (fun p => AdvCommAlg.CohenMacaulay.regularLocal_localization_atPrime R p.asIdeal))
  obtain ⟨d,hn,s,b,c,he⟩ := trace_identity (R := R) (A := A) (K := K) (L := L)
  have ha : algebraMap R A d ≠ 0 := (map_ne_zero_iff _ hinj).mpr hn
  let j := (algebraMap R A).comp MvPowerSeries.C
  have hc : ringChar (ResidueField A) = ringChar A := by
    have := charP_of_injective_ringHom j.injective (ringChar k)
    have := charP_of_injective_ringHom ((residue A).comp j).injective (ringChar k)
    exact (ringChar.eq _ (ringChar k)).trans (ringChar.eq A (ringChar k)).symm
  obtain ⟨N,hN⟩ := SURA06.uniformBound A hd hc _ ha
  refine ⟨d,hn,N,?_⟩
  intro Y f hm M
  have kill := model_bound k K L (algebraMap R A d) b c
    (fun z => by rw [← IsScalarTower.algebraMap_apply R A L]; exact he z) f hm
  refine ⟨kill,?_⟩
  have e : CurveBound.torsion f (algebraMap R A d) = ⊤ :=
    top_unique fun x _ => (Submodule.mem_torsionBy_iff _ _).mpr (kill x)
  have bound := hN f hm
  rw [e,Module.length_top] at bound
  exact bound
end GeoVolumeTwo.TraceBound
