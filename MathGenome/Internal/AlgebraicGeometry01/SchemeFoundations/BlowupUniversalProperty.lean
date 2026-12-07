import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.BlowupUniversalProperty
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupOfIdeal
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.RingTheory.Flat.Basic
import Batteries.Tactic.OpenPrivate
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial TensorProduct
open Specs.SchemeFoundations.BlowupUniversalProperty
open Specs.SchemeFoundations.BlowupOfIdeal
open Specs.SchemeFoundations.RelativeProj (QCGradedAlgebra Gluing SectionMap)
open SchemeFoundations.BlowupOfIdeal (imageIdealSections chart_imageIdeal)
open scoped TensorProduct

universe u

namespace SchemeFoundations.BlowupUniversalProperty

noncomputable section

variable {X Y : Scheme.{u}}

private lemma top_le_preimage_range {S T : Scheme.{u}} (j : S ⟶ T) [IsOpenImmersion j] :
    (⊤ : S.Opens) ≤ j ⁻¹ᵁ j.opensRange :=
  (j.preimage_opensRange).ge

private def chartSectionsIso {R : CommRingCat.{u}} (j : Spec R ⟶ Y)
    [IsOpenImmersion j] : Γ(Y, j.opensRange) ≅ R := by
  haveI : IsIso (j.appLE j.opensRange ⊤ (top_le_preimage_range j)) := by
    letI := j.isIso_app j.opensRange le_rfl
    haveI : IsIso (homOfLE (top_le_preimage_range j)) :=
      homOfLE_isIso_of_eq _ j.preimage_opensRange.symm
    unfold Scheme.Hom.appLE
    infer_instance
  exact asIso (j.appLE j.opensRange ⊤ (top_le_preimage_range j)) ≪≫ Scheme.ΓSpecIso R

set_option backward.isDefEq.respectTransparency false in
private lemma chartSectionsIso_comp {A : CommRingCat.{u}} {p : Y ⟶ X}
    (U : X.affineOpens) (j : Spec A ⟶ Y) [IsOpenImmersion j]
    (r : Γ(X, U.1) ⟶ A) (w : j ≫ p = Spec.map r ≫ U.2.fromSpec)
    (hv : j.opensRange ≤ p ⁻¹ᵁ U.1) :
    p.appLE U.1 j.opensRange hv ≫ (chartSectionsIso j).hom = r := by
  change (p.appLE U.1 j.opensRange hv ≫
    j.appLE j.opensRange ⊤ (top_le_preimage_range j)) ≫ (Scheme.ΓSpecIso A).hom = r
  rw [Scheme.Hom.appLE_comp_appLE]
  have eq : ∀ (h : (⊤ : (Spec A).Opens) ≤ (j ≫ p) ⁻¹ᵁ U.1),
      (j ≫ p).appLE U.1 ⊤ h ≫ (Scheme.ΓSpecIso A).hom = r := by
    rw [w]
    intro h
    have hmap :
        (Spec Γ(X, U.1)).presheaf.map (eqToHom U.2.fromSpec_preimage_self).op ≫
          (Spec.map r).appLE (U.2.fromSpec ⁻¹ᵁ U.1) ⊤ h = (Spec.map r).appTop :=
      ((Spec.map r).map_appLE h (eqToHom U.2.fromSpec_preimage_self).op).trans
        (Spec.map r).app_eq_appLE.symm
    rw [Scheme.Hom.comp_appLE, U.2.fromSpec_app_self, Category.assoc,
      Category.assoc, ← Category.assoc ((Spec Γ(X, U.1)).presheaf.map _) _ _, hmap]
    simp
  exact eq _

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
theorem exceptionalCartier : ExceptionalCartierStatement.{u} := by
  intro X I x
  obtain ⟨M, G, e, he, charts, cover⟩ := SchemeFoundations.BlowupOfIdeal.charts X I
  obtain ⟨U, a, y, hy⟩ := cover x
  let A := chartAlgebra (I.ideal U) a.val
  let j : Spec (CommRingCat.of A) ⟶ (blowup X I).left :=
    chartImmersion M U a (e U a) ≫ G.ι.app U
  let p := (blowup X I).hom
  have hj := (charts U a).1
  change IsOpenImmersion j at hj
  letI := hj
  have w : j ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) A)) ≫ U.2.fromSpec :=
    (charts U a).2
  let V : (blowup X I).left.affineOpens := ⟨j.opensRange, isAffineOpen_opensRange j⟩
  have hv : V.1 ≤ p ⁻¹ᵁ U.1 := by
    rintro z ⟨v, rfl⟩
    have h := congrArg (fun k : Spec (CommRingCat.of A) ⟶ X => k v) w
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
    change p (j v) ∈ U.1
    change p (j v) = _ at h
    rw [h]
    exact U.2.range_fromSpec.le (Set.mem_range_self _)
  let E := (chartSectionsIso j).commRingCatIsoToRingEquiv
  have hc := chartSectionsIso_comp U j _ w hv
  have hce : E.toRingHom.comp (p.appLE U.1 V.1 hv).hom = algebraMap Γ(X, U.1) A :=
    congrArg CommRingCat.Hom.hom hc
  obtain ⟨hp, hr⟩ := chart_imageIdeal (I.ideal U) a
  change (I.ideal U).map (algebraMap Γ(X, U.1) A) =
    Ideal.span {algebraMap Γ(X, U.1) A a.val} at hp
  change algebraMap Γ(X, U.1) A a.val ∈ nonZeroDivisors A at hr
  refine ⟨V, ⟨y, hy⟩, E.symm (algebraMap Γ(X, U.1) A a.val), ?_, ?_⟩
  · apply mem_nonZeroDivisors_of_injective E.injective
    simpa using hr
  · apply (E.idealComapOrderIso.symm.injective)
    change Ideal.map E.toRingHom _ = Ideal.map E.toRingHom _
    rw [imageIdealSections I p U V hv, Ideal.map_map, hce, hp, Ideal.map_span]
    rw [Set.image_singleton]
    exact congrArg (fun a => Ideal.span {a}) (E.apply_symm_apply _).symm


open private structureMap_kernel from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedSubschemes

private theorem imageIdeal_pow (I : X.IdealSheafData) (f : Y ⟶ X) (n : ℕ) :
    imageIdeal (I ^ n) f = imageIdeal I f ^ n := by
  let P := {p : X.affineOpens × Y.affineOpens // p.2.1 ≤ f ⁻¹ᵁ p.1.1}
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun p : P => p.1.2) ?_ ?_
  · apply top_unique
    intro y _
    obtain ⟨U, hU, hyU, _⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
        (show f y ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨V, hV, hyV, h⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
        (show y ∈ f ⁻¹ᵁ U from hyU)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨(⟨U, hU⟩, ⟨V, hV⟩), h⟩, hyV⟩
  · rintro ⟨⟨U, V⟩, h⟩
    rw [imageIdealSections (I ^ n) f U V h]
    change (I.ideal U ^ n).map (f.appLE U.1 V.1 h).hom = (imageIdeal I f).ideal V ^ n
    rw [Ideal.map_pow, imageIdealSections I f U V h]

private theorem powerSections_pull (I : X.IdealSheafData) (f : Y ⟶ X)
    (U : X.Opens) (n : ℕ) {b : Γ(X, U)} (hb : b ∈ powerSections I U n) :
    f.app U b ∈ powerSections (imageIdeal I f) (f ⁻¹ᵁ U) n := by
  let J := I ^ n
  let i := (J.comap f).subschemeι
  let k := (J.comapIso f).hom ≫ pullback.snd f J.subschemeι
  have w : i ≫ f = k ≫ J.subschemeι := by
    simp [i, k]
  have E (K : X.IdealSheafData) (O : X.Opens) :
      RingHom.ker (K.subschemeι.app O).hom =
        Specs.SchemeFoundations.ClosedSubschemes.idealSections K O := by
    rw [structureMap_kernel, Scheme.IdealSheafData.ker_subschemeι]
  have E' (K : Y.IdealSheafData) (O : Y.Opens) :
      RingHom.ker (K.subschemeι.app O).hom =
        Specs.SchemeFoundations.ClosedSubschemes.idealSections K O := by
    rw [structureMap_kernel, Scheme.IdealSheafData.ker_subschemeι]
  have hb' : J.subschemeι.app U b = 0 := by
    change b ∈ RingHom.ker (J.subschemeι.app U).hom
    rw [E]
    exact hb
  change f.app U b ∈ Specs.SchemeFoundations.ClosedSubschemes.idealSections
    ((imageIdeal I f) ^ n) (f ⁻¹ᵁ U)
  rw [← imageIdeal_pow I f n, ← E']
  change i.app (f ⁻¹ᵁ U) (f.app U b) = 0
  change (i ≫ f).app U b = 0
  rw [w]
  change k.app _ (J.subschemeι.app U b) = 0
  rw [hb', map_zero]

variable {I : X.IdealSheafData} {f : Y ⟶ X}
variable (M : ReesModel I) (N : ReesModel (imageIdeal I f))

/-- Coefficientwise pullback, before bundling its compatibility with the grading. -/
private def reesApp (U : X.Opens) :
    M.algebra.ring U →+* N.algebra.ring (f ⁻¹ᵁ U) :=
  let V := f ⁻¹ᵁ U
  let E := AlgEquiv.ofInjective (N.polynomial V) (N.injective V)
  E.symm.toRingEquiv.toRingHom.comp <|
    ((Polynomial.mapRingHom (f.app U).hom).comp (M.polynomial U).toRingHom).codRestrict
      (N.polynomial V).range fun b => by
        change (M.polynomial U b).map (f.app U).hom ∈ Set.range (N.polynomial V)
        apply (N.mem_range V _).mpr
        intro n
        rw [Polynomial.coeff_map]
        exact powerSections_pull I f U n ((M.mem_range U _).mp (Set.mem_range_self b) n)

private theorem polynomial_reesApp (U : X.Opens) (b : M.algebra.ring U) :
    N.polynomial (f ⁻¹ᵁ U) (reesApp M N U b) =
      (M.polynomial U b).map (f.app U).hom := by
  exact congrArg Subtype.val ((AlgEquiv.ofInjective (N.polynomial (f ⁻¹ᵁ U))
    (N.injective (f ⁻¹ᵁ U))).apply_symm_apply _)

private def reesSectionMap : SectionMap f M.algebra N.algebra where
  app U :=
    { __ := reesApp M N U
      map_mem := fun {n b} hb => by
        let c := (M.term U n).symm ⟨b, hb⟩
        let d : powerSections (imageIdeal I f) (f ⁻¹ᵁ U) n :=
          ⟨f.app U c.val, powerSections_pull I f U n c.property⟩
        have hb' : (M.term U n c : M.algebra.ring U) = b :=
          congrArg Subtype.val ((M.term U n).apply_symm_apply ⟨b, hb⟩)
        have hd : reesApp M N U b = N.term (f ⁻¹ᵁ U) n d := by
          apply N.injective
          rw [polynomial_reesApp, ← hb', M.polynomial_term, N.polynomial_term, map_monomial]
        rw [hd]
        exact (N.term (f ⁻¹ᵁ U) n d).property }
  scalar U r := by
    apply N.injective
    change N.polynomial _ (reesApp M N U (algebraMap _ _ r)) =
      N.polynomial _ (algebraMap _ _ (f.app U r))
    rw [polynomial_reesApp]
    rw [(M.polynomial U).commutes, (N.polynomial _).commutes]
    exact Polynomial.map_C (f := (f.app U).hom) (a := r)
  naturality {U V} h := by
    ext b
    apply N.injective
    change N.polynomial _ (N.algebra.res _ (reesApp M N U b)) =
      N.polynomial _ (reesApp M N V (M.algebra.res h b))
    rw [N.naturality, polynomial_reesApp, polynomial_reesApp, M.naturality,
      Polynomial.map_map, Polynomial.map_map]
    exact congrArg (fun k : Γ(X, U) ⟶ Γ(Y, f ⁻¹ᵁ V) =>
      (M.polynomial U b).map k.hom) (f.naturality (homOfLE h).op).symm

private lemma polynomial_onPair (U : X.affineOpens) (V : Y.affineOpens)
    (h : V.1 ≤ f ⁻¹ᵁ U.1) (b : M.algebra.ring U.1) :
    N.polynomial V.1 ((reesSectionMap M N).onPair h b) =
      (M.polynomial U.1 b).map (f.appLE U.1 V.1 h).hom := by
  change N.polynomial V.1 (N.algebra.res h (reesApp M N U.1 b)) = _
  rw [N.naturality, polynomial_reesApp, Polynomial.map_map]
  rfl

private def affineTermEquiv {X : Scheme.{u}} {I : X.IdealSheafData} (M : ReesModel I)
    (U : X.affineOpens) (n : ℕ) :
    (I.ideal U ^ n : Ideal Γ(X, U.1)) ≃ₗ[Γ(X, U.1)] M.algebra.grading U.1 n :=
  (LinearEquiv.ofEq _ _ (powerSections_affine I U n).symm).trans (M.term U.1 n)

private lemma polynomial_affineTermEquiv {X : Scheme.{u}} {I : X.IdealSheafData}
    (M : ReesModel I) (U : X.affineOpens) (n : ℕ)
    (b : (I.ideal U ^ n : Ideal Γ(X, U.1))) :
    M.polynomial U.1 (affineTermEquiv M U n b : M.algebra.ring U.1) =
      Polynomial.monomial n b.val := M.polynomial_term U.1 n _

/-- Flat extension identifies the tensor of an ideal with its image in the new ring. -/
private theorem flatIdealTensor {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (J : Ideal R) :
    ∃ e : S ⊗[R] J ≃ₗ[S] J.map (algebraMap R S),
      ∀ (s : S) (a : J), (e (s ⊗ₜ[R] a) : S) = s * algebraMap R S a.val := by
  let l : J →ₗ[R] S := (Algebra.linearMap R S).comp J.subtype
  let t := l.liftBaseChange S
  have h : t = (AlgebraTensorModule.rid R S S).toLinearMap.comp (J.subtype.baseChange S) := by
    apply AlgebraTensorModule.ext
    intro s a
    change s * algebraMap R S a.val = a.val • s
    rw [Algebra.smul_def, mul_comm]
  have hinj : Function.Injective t := by
    rw [h]
    exact (AlgebraTensorModule.rid R S S).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap J.subtype J.subtype_injective)
  have hrange : LinearMap.range t = J.map (algebraMap R S) := by
    rw [LinearMap.range_liftBaseChange]
    change Submodule.span S (Set.range l) = Submodule.span S (algebraMap R S '' (J : Set R))
    congr 1
    ext b
    exact ⟨fun ⟨a, h⟩ => ⟨a.val, a.property, h⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩
  exact ⟨(LinearEquiv.ofInjective t hinj).trans (LinearEquiv.ofEq _ _ hrange), fun _ _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem reesSectionMap_affineTensor [Flat f] :
    (reesSectionMap M N).IsAffineTensor := by
  intro U V h n
  let R := Γ(X, U.1)
  let S := Γ(Y, V.1)
  let φ := (f.appLE U.1 V.1 h).hom
  letI : Algebra R S := φ.toAlgebra
  letI : Module.Flat R S := f.flat_appLE U.2 V.2 h
  obtain ⟨e, he⟩ := flatIdealTensor (S := S) (I.ideal U ^ n)
  have hJ : (I.ideal U ^ n).map (algebraMap R S) = (imageIdeal I f).ideal V ^ n := by
    change (I.ideal U ^ n).map φ = _
    rw [Ideal.map_pow, imageIdealSections I f U V h]
  let l := affineTermEquiv M U n
  let m := affineTermEquiv N V n
  refine ⟨(l.symm.baseChange R S _ _).trans
    (e.trans ((LinearEquiv.ofEq _ _ hJ).trans m)), ?_⟩
  intro s b
  obtain ⟨b, rfl⟩ := l.surjective b
  apply N.injective
  have hs : N.polynomial V.1 (N.algebra.scalar.app (op V.1) s) = Polynomial.C s :=
    (N.polynomial V.1).commutes s
  have ht : (l.symm.baseChange R S _ _) (s ⊗ₜ[R] l b) = s ⊗ₜ[R] b := by
    rw [LinearEquiv.baseChange_tmul, LinearEquiv.symm_apply_apply]
  change N.polynomial V.1
      (m ((LinearEquiv.ofEq _ _ hJ) (e ((l.symm.baseChange R S _ _) (s ⊗ₜ[R] l b)))) :
        N.algebra.ring V.1) = _
  rw [ht]
  dsimp only [l, m]
  rw [polynomial_affineTermEquiv, map_mul, hs, polynomial_onPair, polynomial_affineTermEquiv,
    map_monomial, Polynomial.C_mul_monomial, LinearEquiv.coe_ofEq_apply]
  exact congrArg (Polynomial.monomial n) (he s b)

set_option backward.isDefEq.respectTransparency false in
theorem flatBaseChange : FlatBaseChangeStatement.{u} := by
  intro X Y I f hf
  obtain ⟨M, hm⟩ := SchemeFoundations.BlowupOfIdeal.blowupModel X I
  obtain ⟨N, hn⟩ := SchemeFoundations.BlowupOfIdeal.blowupModel Y (imageIdeal I f)
  obtain ⟨G⟩ := hm ▸ SchemeFoundations.RelativeProj.gluing X M.algebra
  obtain ⟨H⟩ := hn ▸ SchemeFoundations.RelativeProj.gluing Y N.algebra
  refine ⟨M, N, reesSectionMap M N, G, H, polynomial_reesApp M N,
    reesSectionMap_affineTensor M N, ?_⟩
  revert G H
  rw [hm, hn]
  intro G H
  exact SchemeFoundations.RelativeProj.baseChange f M.algebra N.algebra
    (reesSectionMap M N) (reesSectionMap_affineTensor M N) G H

open private irrelevant_le_generatorSpan polynomial_affineTerm chartImmersion_open
  range_chartImmersion chartImmersion_base from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupOfIdeal

private lemma generator_factor {I : X.IdealSheafData} (M : ReesModel I)
    (U : X.affineOpens) (a b : I.ideal U) (r : Γ(X, U.1))
    (h : b.val = r * a.val) :
    (M.generator U b : M.algebra.ring U.1) =
      M.algebra.scalar.app (op U.1) r * M.generator U a := by
  apply M.injective
  have hr : M.polynomial U.1 (M.algebra.scalar.app (op U.1) r) = Polynomial.C r :=
    (M.polynomial U.1).commutes r
  rw [map_mul, hr, polynomial_affineTerm, polynomial_affineTerm, Polynomial.C_mul_monomial, h]

private lemma principalChart_scalar_bijective {R : Type u} [CommRing R] {J : Ideal R} {a : R}
    (ha : a ∈ nonZeroDivisors R) (hJ : J = Ideal.span {a}) :
    Function.Bijective (algebraMap R (chartAlgebra J a)) := by
  let L := Localization.Away a
  let C := chartAlgebra J a
  have hC : C ≤ ⊥ := by
    apply Algebra.adjoin_le
    rintro _ ⟨b, rfl⟩
    have hb : b.val ∈ Ideal.span {a} := hJ ▸ b.property
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hb
    apply Algebra.mem_bot.mpr
    refine ⟨r, ?_⟩
    let s : Submonoid.powers a := ⟨a, Submonoid.mem_powers a⟩
    apply (IsLocalization.map_units L s).mul_left_cancel
    have hs := IsLocalization.mk'_spec L b.val s
    change IsLocalization.mk' L b.val s * algebraMap R L a = algebraMap R L b.val at hs
    rw [mul_comm _ (IsLocalization.mk' L b.val s), hs, ← map_mul, mul_comm a r, hr]
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hloc : Function.Injective (algebraMap R L) :=
      IsLocalization.injective L (Submonoid.powers_le.mpr ha)
    exact hloc (congrArg Subtype.val hxy)
  · intro c
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp (hC c.property)
    exact ⟨r, Subtype.ext hr⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem chartBase_isIso_of_principal {I : X.IdealSheafData} (M : ReesModel I)
    (U : X.affineOpens) (a : I.ideal U) (ha : a.val ∈ nonZeroDivisors Γ(X, U.1))
    (hI : I.ideal U = Ideal.span {a.val}) : IsIso (M.algebra.chartBase U) := by
  obtain ⟨e, _⟩ := SchemeFoundations.BlowupOfIdeal.chartRing M U a
  let j := chartImmersion M U a e
  haveI : IsOpenImmersion j := chartImmersion_open M U a e
  have hcov := Proj.iSup_basicOpen_eq_top (M.algebra.grading U.1)
    (fun b : I.ideal U => (M.generator U b : M.algebra.ring U.1))
    (irrelevant_le_generatorSpan M U)
  have htop : Proj.basicOpen (M.algebra.grading U.1) (M.generator U a : M.algebra.ring U.1) = ⊤ := by
    apply top_unique
    rw [← hcov]
    apply iSup_le
    intro b
    have hb : b.val ∈ Ideal.span {a.val} := hI ▸ b.property
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hb
    rw [generator_factor M U a b r hr.symm, Proj.basicOpen_mul]
    exact inf_le_right
  haveI : IsIso j := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top j
    apply TopologicalSpace.Opens.ext
    rw [Scheme.Hom.coe_opensRange, range_chartImmersion M U a e, htop]
  have hc := principalChart_scalar_bijective ha hI
  let m : Γ(X, U.1) ⟶ CommRingCat.of (chartAlgebra (I.ideal U) a.val) :=
    CommRingCat.ofHom (algebraMap _ _)
  haveI : IsIso m := (ConcreteCategory.isIso_iff_bijective m).mpr hc
  have w : j ≫ M.algebra.chartBase U = Spec.map m ≫ U.2.isoSpec.inv :=
    chartImmersion_base M U a e
  haveI : IsIso (j ≫ M.algebra.chartBase U) := w ▸ inferInstance
  exact IsIso.of_isIso_comp_left j _

set_option backward.isDefEq.respectTransparency false in
private theorem blowup_isIso_of_cartier (I : X.IdealSheafData)
    (hI : SchemeFoundations.DivisorSpecs.IsEffectiveCartier I) : IsIso (blowup X I).hom := by
  obtain ⟨M, hm⟩ := SchemeFoundations.BlowupOfIdeal.blowupModel X I
  obtain ⟨G⟩ := hm ▸ SchemeFoundations.RelativeProj.gluing X M.algebra
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _) fun x => ?_
  obtain ⟨U, hx, a, ha, hU⟩ := hI x
  let b : I.ideal U := ⟨a, hU.symm ▸ Ideal.subset_span (Set.mem_singleton a)⟩
  haveI : IsIso (M.algebra.chartBase U) := chartBase_isIso_of_principal M U b ha hU
  refine ⟨U.1, hx, ?_⟩
  let p := (blowup X I).hom
  let e := (G.isPullback U).isoPullback ≪≫
    (isPullback_morphismRestrict p U.1).isoPullback.symm
  have w : e.hom ≫ (p ∣_ U.1) = M.algebra.chartBase U := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      IsPullback.isoPullback_inv_fst]
    exact (G.isPullback U).isoPullback_hom_fst
  haveI : IsIso (e.hom ≫ (p ∣_ U.1)) := w ▸ inferInstance
  exact IsIso.of_isIso_comp_left e.hom _

private lemma unit_isEffectiveCartier (X : Scheme.{u}) :
    SchemeFoundations.DivisorSpecs.IsEffectiveCartier (⊤ : X.IdealSheafData) := by
  intro x
  obtain ⟨U, hU, hx, _⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  exact ⟨⟨U, hU⟩, hx, 1, one_mem _, (Ideal.span_singleton_eq_top.mpr isUnit_one).symm⟩

theorem boundaryCases : BoundaryCasesStatement.{u} := by
  refine ⟨?_, fun X => blowup_isIso_of_cartier _ (unit_isEffectiveCartier X),
    fun X _ I => ⟨fun x => isEmptyElim ((blowup X I).hom x)⟩⟩
  intro X
  refine ⟨fun x => ?_⟩
  have h := exceptionalCartier X ⊥ x
  obtain ⟨U, hx, a, ha, hU⟩ := h
  change ((⊥ : X.IdealSheafData).comap (blowup X ⊥).hom).ideal U = _ at hU
  rw [Scheme.IdealSheafData.comap_bot] at hU
  rw [Scheme.IdealSheafData.ideal_bot] at hU
  have ha0 : a = 0 := by
    apply Ideal.mem_bot.mp
    rw [show (⊥ : Ideal Γ((blowup X ⊥).left, U.1)) = Ideal.span {a} from hU]
    exact Ideal.subset_span (Set.mem_singleton a)
  have hz : (1 : Γ((blowup X ⊥).left, U.1)) = 0 :=
    (mem_nonZeroDivisors_iff_left.mp ha) 1 (by simp [ha0])
  let p := U.2.isoSpec.hom ⟨x, hx⟩
  exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (hz.symm ▸ p.asIdeal.zero_mem))

set_option backward.isDefEq.respectTransparency false in
theorem offCenter : OffCenterStatement.{u} := by
  intro X I
  let U : X.Opens := I.support.compl
  let f := U.ι
  let p := (blowup X I).hom
  have hI : imageIdeal I f = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff (I.comap f)).mp
    rw [Scheme.IdealSheafData.support_comap]
    ext x
    exact ⟨fun hx => x.property hx, False.elim⟩
  obtain ⟨M, N, a, G, H, hpoly, hten, g, ⟨hg, hp⟩, _⟩ := flatBaseChange I f
  haveI : IsIso (blowup U (imageIdeal I f)).hom := hI.symm ▸ boundaryCases.2.1 U
  let e := hp.isoPullback ≪≫ (isPullback_morphismRestrict p U).flip.isoPullback.symm
  have w : e.hom ≫ (p ∣_ U) = (blowup U (imageIdeal I f)).hom := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      IsPullback.isoPullback_inv_snd]
    exact hp.isoPullback_hom_snd
  haveI : IsIso (e.hom ≫ (p ∣_ U)) := w ▸ inferInstance
  exact IsIso.of_isIso_comp_left e.hom _

open private AffinePair comparisonCover comparisonCoverPreorder comparisonCoverDirected comparison_naturality
  pair_scalar map_structureMap affineTopMap from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProj

private lemma generator_onPair (U : X.affineOpens) (V : Y.affineOpens)
    (h : V.1 ≤ f ⁻¹ᵁ U.1) (a : I.ideal U) :
    (reesSectionMap M N).onPair h (M.generator U a : M.algebra.ring U.1) =
      N.generator V ⟨f.appLE U.1 V.1 h a.val, by
        rw [imageIdealSections I f U V h]
        exact Ideal.mem_map_of_mem _ a.property⟩ := by
  apply N.injective
  rw [polynomial_onPair, polynomial_affineTerm, polynomial_affineTerm, map_monomial]

private lemma span_idealMap_eq_top {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (I : Ideal R) :
    Submodule.span S (Set.range (Algebra.idealMap S I)) = ⊤ := by
  let J := I.map (algebraMap R S)
  apply Submodule.map_injective_of_injective J.subtype_injective
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
  change Submodule.span S (J.subtype '' Set.range (Algebra.idealMap S I)) =
    Submodule.span S (algebraMap R S '' (I : Set R))
  congr 1
  ext s
  constructor
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨r.val, r.property, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨Algebra.idealMap S I ⟨r, hr⟩, Set.mem_range_self _, rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem reesMap_irrelevant (U : X.affineOpens) (V : Y.affineOpens)
    (h : V.1 ≤ f ⁻¹ᵁ U.1) :
    HomogeneousIdeal.irrelevant (N.algebra.grading V.1) ≤
      (HomogeneousIdeal.irrelevant (M.algebra.grading U.1)).map ((reesSectionMap M N).onPair h) := by
  let t := (reesSectionMap M N).onPair h
  let K := ((HomogeneousIdeal.irrelevant (M.algebra.grading U.1)).map t).toIdeal
  change (HomogeneousIdeal.irrelevant (N.algebra.grading V.1)).toIdeal ≤ K
  apply (irrelevant_le_generatorSpan N V).trans
  apply Ideal.span_le.mpr
  rintro _ ⟨b, rfl⟩
  let R := Γ(X, U.1)
  let S := Γ(Y, V.1)
  let φ := (f.appLE U.1 V.1 h).hom
  letI : Algebra R S := φ.toAlgebra
  let J := (imageIdeal I f).ideal V
  have hJ : J = (I.ideal U).map (algebraMap R S) := imageIdealSections I f U V h
  let E := LinearEquiv.ofEq _ _ hJ.symm
  let L : J →ₗ[S] N.algebra.ring V.1 :=
    (N.algebra.grading V.1 1).subtype.comp
      ((affineTermEquiv N V 1).toLinearMap.comp (LinearEquiv.ofEq _ _ (pow_one _).symm).toLinearMap)
  let D := L.comp E.toLinearMap
  let P := (K.restrictScalars S).comap D
  have hL (b : J) : L b = N.generator V b := rfl
  have hp : ⊤ ≤ P := by
    rw [← span_idealMap_eq_top (S := S) (I.ideal U)]
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    change L (E (Algebra.idealMap S (I.ideal U) r)) ∈ K
    rw [hL]
    have hg := generator_onPair M N U V h r
    have hr : (M.generator U r : M.algebra.ring U.1) ∈
        (HomogeneousIdeal.irrelevant (M.algebra.grading U.1)).toIdeal :=
      HomogeneousIdeal.mem_irrelevant_of_mem (M.algebra.grading U.1) Nat.zero_lt_one
        (M.generator U r).property
    have hm : t (M.generator U r : M.algebra.ring U.1) ∈ K := Ideal.mem_map_of_mem _ hr
    exact hg ▸ hm
  have hmem : L (E (E.symm b)) ∈ K := hp (show E.symm b ∈ ⊤ from trivial)
  rw [E.apply_symm_apply, hL] at hmem
  exact hmem

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- Even without flatness, the map of Rees algebras induces a morphism of blowups. -/
private theorem exists_blowupComparison (M : ReesModel I) (N : ReesModel (imageIdeal I f))
    (G : Gluing M.algebra (blowup X I)) (H : Gluing N.algebra (blowup Y (imageIdeal I f))) :
    ∃ g : (blowup Y (imageIdeal I f)).left ⟶ (blowup X I).left,
      g ≫ (blowup X I).hom = (blowup Y (imageIdeal I f)).hom ≫ f := by
  let a := reesSectionMap M N
  let k (p : AffinePair f) := reesMap_irrelevant M N p.val.1 p.val.2 p.property
  let maps (p : AffinePair f) := Proj.map (a.onPair p.property) (k p) ≫ G.ι.app p.val.1
  have compat : ∀ {p q : (comparisonCover H f).I₀} (i : p ⟶ q),
      (comparisonCover H f).trans i ≫ maps q = maps p :=
    fun {_ _} i => comparison_naturality a G H k i.le
  let g := (comparisonCover H f).glueMorphismsOfLocallyDirected maps compat
  refine ⟨g, (comparisonCover H f).hom_ext _ _ fun p => ?_⟩
  have hg : H.ι.app p.val.2 ≫ g = maps p :=
    (comparisonCover H f).map_glueMorphismsOfLocallyDirected maps compat p
  letI : Algebra Γ(X, p.val.1.1) Γ(Y, p.val.2.1) :=
    (f.appLE p.val.1.1 p.val.2.1 p.property).hom.toAlgebra
  have hs := map_structureMap (v := a.onPair p.property) (k p) (pair_scalar a p)
  have ha : Specs.SchemeFoundations.ProjAffineBaseChange.ringBaseMap
      (R := Γ(X, p.val.1.1)) (S := Γ(Y, p.val.2.1)) =
      Spec.map (f.appLE p.val.1.1 p.val.2.1 p.property) := rfl
  have hbase : Proj.map (a.onPair p.property) (k p) ≫ M.algebra.chartBase p.val.1 =
      N.algebra.chartBase p.val.2 ≫ f.resLE p.val.1.1 p.val.2.1 p.property := by
    unfold QCGradedAlgebra.chartBase
    rw [← Category.assoc, hs, ha, Category.assoc, affineTopMap]
    simp only [Category.assoc]
  change H.ι.app p.val.2 ≫ g ≫ (blowup X I).hom =
    H.ι.app p.val.2 ≫ (blowup Y (imageIdeal I f)).hom ≫ f
  rw [← Category.assoc, hg, ← Category.assoc, ← (H.isPullback p.val.2).w]
  change (Proj.map (a.onPair p.property) (k p) ≫ G.ι.app p.val.1) ≫
    (blowup X I).hom = (N.algebra.chartBase p.val.2 ≫ p.val.2.1.ι) ≫ f
  rw [Category.assoc, ← (G.isPullback p.val.1).w, ← Category.assoc, hbase]
  simp only [Category.assoc, Scheme.Hom.resLE_comp_ι]

set_option backward.isDefEq.respectTransparency false in
private theorem blowup_isSeparated (I : X.IdealSheafData) : IsSeparated (blowup X I).hom := by
  obtain ⟨M, hm⟩ := SchemeFoundations.BlowupOfIdeal.blowupModel X I
  obtain ⟨G⟩ := hm ▸ SchemeFoundations.RelativeProj.gluing X M.algebra
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsSeparated) fun x => ?_
  obtain ⟨U, hU, hx, _⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  let V : X.affineOpens := ⟨U, hU⟩
  let p := (blowup X I).hom
  let e := (G.isPullback V).isoPullback ≪≫
    (isPullback_morphismRestrict p U).isoPullback.symm
  have w : e.hom ≫ (p ∣_ U) = M.algebra.chartBase V := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      IsPullback.isoPullback_inv_fst]
    exact (G.isPullback V).isoPullback_hom_fst
  refine ⟨U, hx, ?_⟩
  haveI : IsSeparated (M.algebra.chartBase V) := by
    unfold Specs.SchemeFoundations.RelativeProj.QCGradedAlgebra.chartBase
      Specs.SchemeFoundations.ProjAffineBaseChange.structureMap
    infer_instance
  exact (MorphismProperty.cancel_left_of_respectsIso @IsSeparated e.hom _).mp
    (w.symm ▸ inferInstanceAs (IsSeparated (M.algebra.chartBase V)))

set_option backward.isDefEq.respectTransparency false in
/-- The complement of an effective Cartier divisor is schematically dense. -/
private theorem complement_ker_eq_bot (J : Y.IdealSheafData)
    (hJ : SchemeFoundations.DivisorSpecs.IsEffectiveCartier J) :
    (Scheme.Opens.ι (J.support.compl : Y.Opens)).ker = ⊥ := by
  classical
  choose U hx a ha he using hJ
  let V : Y.Opens := J.support.compl
  change V.ι.ker = ⊥
  apply le_antisymm _ bot_le
  refine Scheme.IdealSheafData.le_of_iSup_eq_top U ?_ fun y => ?_
  · exact top_unique fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hx y⟩
  have hB : Y.basicOpen (a y) ≤ J.support.compl := by
    intro z hz hZ
    have h := (J.mem_support_iff_of_mem (Y.basicOpen_le (a y) hz)).mp hZ
    rw [he y, Y.zeroLocus_span, Y.zeroLocus_singleton] at h
    exact h hz
  have hk := Scheme.Hom.le_ker_comp (Y.homOfLE (show Y.basicOpen (a y) ≤ V from hB)) V.ι
  rw [Scheme.homOfLE_ι] at hk
  intro b hb
  have hz := (Y.basicOpen (a y)).ι.ideal_ker_le (U y) (hk (U y) hb)
  have hpre : (Y.basicOpen (a y)).ι ⁻¹ᵁ (U y).1 = ⊤ :=
    top_unique fun x _ => Y.basicOpen_le (a y) x.2
  have hr : Y.presheaf.map (homOfLE (Y.basicOpen_le (a y))).op b = 0 := by
    let W := Y.basicOpen (a y)
    have hw : W.ι.appLE (U y).1 ⊤ hpre.ge ≫ W.topIso.hom =
        Y.presheaf.map (homOfLE (Y.basicOpen_le (a y))).op := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_hom, ← Functor.map_comp]
      rfl
    rw [← hw]
    change W.topIso.hom ((W.toScheme.presheaf.map (homOfLE hpre.ge).op)
      (W.ι.app (U y).1 b)) = 0
    rw [show W.ι.app (U y).1 b = 0 from hz, map_zero, map_zero]
  letI := (U y).2.isLocalization_basicOpen (a y)
  have hInj := IsLocalization.injective (Γ(Y, Y.basicOpen (a y)))
    (Submonoid.powers_le.mpr (ha y))
  exact Ideal.mem_bot.mpr (hInj (hr.trans (map_zero _).symm))

private theorem eq_of_comp_eq_on_dense_open {B : Scheme.{u}} (p : B ⟶ X) [IsSeparated p]
    {l r : Y ⟶ B} (w : l ≫ p = r ≫ p) {U : Y.Opens}
    (hU : U.ι.ker = ⊥) (h : U.ι ≫ l = U.ι ≫ r) : l = r := by
  let k := pullback.lift l r w
  let d := pullback.diagonal p
  let j := pullback.fst k d
  have hdiag : U.ι ≫ k = (U.ι ≫ l) ≫ d := by
    apply pullback.hom_ext <;> simp [k, d, h]
  let v := pullback.lift U.ι (U.ι ≫ l) hdiag
  have hj : j.ker = ⊥ := by
    refine le_antisymm ?_ bot_le
    have hv := Scheme.Hom.le_ker_comp v j
    simpa [v, j, hU] using hv
  haveI : IsIso j := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hj
  have he := pullback.condition (f := k) (g := d)
  have hl := congrArg (fun q => q ≫ pullback.fst p p) he
  have hr := congrArg (fun q => q ≫ pullback.snd p p) he
  simp only [Category.assoc, k, d, pullback.lift_fst, pullback.lift_snd,
    pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id] at hl hr
  exact (cancel_epi j).mp (hl.trans hr.symm)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
private theorem lift_unique (I : X.IdealSheafData) (f : Y ⟶ X)
    (hf : SchemeFoundations.DivisorSpecs.IsEffectiveCartier (imageIdeal I f))
    (l r : Y ⟶ (blowup X I).left) (hl : l ≫ (blowup X I).hom = f)
    (hr : r ≫ (blowup X I).hom = f) : l = r := by
  let p := (blowup X I).hom
  let U : X.Opens := I.support.compl
  let V : Y.Opens := f ⁻¹ᵁ U
  have hV : ((imageIdeal I f).support.compl : Y.Opens) = V := by
    change (I.comap f).support.compl = _
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  have hd : V.ι.ker = ⊥ := by
    rw [← hV]
    exact complement_ker_eq_bot (imageIdeal I f) hf
  haveI : IsSeparated p := blowup_isSeparated I
  refine eq_of_comp_eq_on_dense_open p (l := l) (r := r) (U := V) (hl.trans hr.symm) hd ?_
  have le_l : V ≤ l ⁻¹ᵁ (p ⁻¹ᵁ U) := by rw [← Scheme.Hom.comp_preimage, hl]
  have le_r : V ≤ r ⁻¹ᵁ (p ⁻¹ᵁ U) := by rw [← Scheme.Hom.comp_preimage, hr]
  let W : (blowup X I).left.Opens := p ⁻¹ᵁ U
  let l' : V.toScheme ⟶ W.toScheme := l.resLE W V le_l
  let r' : V.toScheme ⟶ W.toScheme := r.resLE W V le_r
  have wl : l' ≫ (p ⁻¹ᵁ U).ι = V.ι ≫ l := Scheme.Hom.resLE_comp_ι _ _
  have wr : r' ≫ (p ⁻¹ᵁ U).ι = V.ι ≫ r := Scheme.Hom.resLE_comp_ι _ _
  haveI : IsIso (p ∣_ U) := offCenter X I
  have eq : l' = r' := by
    apply (cancel_mono (p ∣_ U)).mp
    apply (cancel_mono U.ι).mp
    calc
      (l' ≫ p ∣_ U) ≫ U.ι = (l' ≫ (p ⁻¹ᵁ U).ι) ≫ p := by simp
      _ = V.ι ≫ f := by rw [wl, Category.assoc, hl]
      _ = (r' ≫ (p ⁻¹ᵁ U).ι) ≫ p := by rw [wr, Category.assoc, hr]
      _ = (r' ≫ p ∣_ U) ≫ U.ι := by simp
  rw [← wl, ← wr, eq]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
theorem universalProperty : UniversalPropertyStatement.{u} := by
  intro X Y I f hf
  let J := imageIdeal I f
  let p := (blowup X I).hom
  let q := (blowup Y J).hom
  obtain ⟨M, hm⟩ := SchemeFoundations.BlowupOfIdeal.blowupModel X I
  obtain ⟨N, hn⟩ := SchemeFoundations.BlowupOfIdeal.blowupModel Y J
  obtain ⟨G⟩ := hm ▸ SchemeFoundations.RelativeProj.gluing X M.algebra
  obtain ⟨H⟩ := hn ▸ SchemeFoundations.RelativeProj.gluing Y N.algebra
  obtain ⟨g, hg⟩ := exists_blowupComparison (f := f) M N G H
  haveI : IsIso q := blowup_isIso_of_cartier J hf
  have hw : (inv q ≫ g) ≫ p = f := by
    rw [Category.assoc, hg, IsIso.inv_hom_id_assoc]
  exact ⟨inv q ≫ g, hw, fun l hl => lift_unique I f hf l (inv q ≫ g) hl hw⟩

end

end SchemeFoundations.BlowupUniversalProperty
