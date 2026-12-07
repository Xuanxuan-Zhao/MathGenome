import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ConormalAmbientCharts
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Topology.Sheaves.Sheafify

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.ConormalDifferentialSequence
open Specs.SchemeFoundations.ConormalAmbientCharts

namespace SchemeFoundations.ConormalAmbientCharts

universe u

noncomputable section

open scoped AlgebraicGeometry in
private theorem away_kernel_of_affine_closed_embedding
    {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    (U : Y.affineOpens) (t : Γ(Y, U.1)) :
    letI := U.2.isLocalization_basicOpen t
    (RingHom.ker (i.app U.1).hom).map (algebraMap Γ(Y, U.1) Γ(Y, Y.basicOpen t)) =
      RingHom.ker (i.app (Y.basicOpen t)).hom := by
  let := U.2.isLocalization_basicOpen t
  have hV : IsAffineOpen (i ⁻¹ᵁ U.1) := U.2.preimage i
  let := hV.isLocalization_basicOpen (i.app U.1 t)
  rw [IsAffineOpen.app_basicOpen_eq_away_map i U.2 hV t, CommRingCat.hom_comp]
  rw [RingHom.ker_comp_of_injective _ (ConcreteCategory.bijective_of_isIso _).1]
  exact (IsLocalization.ker_map (S := Γ(Y, Y.basicOpen t)) Γ(X, X.basicOpen (i.app U.1 t))
    (i.app U.1).hom (Submonoid.map_powers _ _)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Before sheafification, the cokernel defining the conormal presheaf has the
sectionwise cotangent module as its value, with the quotient map on ideal elements. -/
theorem cotangentPresheaf_sections {Z P : Scheme.{u}} (i : Z ⟶ P) (U : P.Opens) :
    let J := RingHom.ker (i.app U).hom
    letI : Module Γ(P, U) ((cotangentPresheaf i).obj (op U)) :=
      ((cotangentPresheaf i).obj (op U)).isModule
    ∃ e : (cotangentPresheaf i).obj (op U) ≃ₗ[Γ(P, U)] J.Cotangent,
      ∀ r : J, e ((cokernel.π (squareInclusion i)).app (op U)
        ⟨r.1, by
          change r.1 ∈ RingHom.ker (i.app U).hom ^ 1
          simpa only [pow_one] using r.2⟩) = J.toCotangent r := by
  let R := Γ(P, U)
  let J := RingHom.ker (i.app U).hom
  let a := squareInclusion i
  let F := PresheafOfModules.evaluation P.ringCatSheaf.obj (op U)
  let : Module R (F.obj (kernelPower i 1).toPresheafOfModules) :=
    (F.obj (kernelPower i 1).toPresheafOfModules).isModule
  let : Module (P.ringCatSheaf.obj.obj (op U)) J.Cotangent := inferInstanceAs (Module R J.Cotangent)
  let e₀ : ↑(F.obj (kernelPower i 1).toPresheafOfModules) ≃ₗ[R] J :=
    LinearEquiv.ofEq _ _ (pow_one J)
  let g : F.obj (kernelPower i 1).toPresheafOfModules ⟶ ModuleCat.of R J.Cotangent :=
    ModuleCat.ofHom (J.toCotangent ∘ₗ e₀.toLinearMap)
  have hex : Function.Exact (F.map a).hom g.hom := by
    intro x
    change J.toCotangent (e₀ x) = 0 ↔ ∃ y : (J ^ 2 : Ideal R), (F.map a) y = x
    rw [Ideal.toCotangent_eq_zero]
    constructor
    · intro hx
      exact ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.2
  have hsurj : Function.Surjective g.hom := J.toCotangent_surjective.comp e₀.surjective
  let h := ModuleCat.isColimitCokernelCofork (F.map a) g hex hsurj
  let e₁ := PreservesCokernel.iso F a
  let e₂ := IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (F.map a)) h
  refine ⟨(e₁ ≪≫ e₂).toLinearEquiv, fun r ↦ ?_⟩
  change ((F.map (cokernel.π a) ≫ e₁.hom ≫ e₂.hom) _) = _
  rw [PreservesCokernel.π_iso_hom_assoc]
  have he : cokernel.π (F.map a) ≫ e₂.hom = g :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel (F.map a)) h
      WalkingParallelPair.one
  rw [he]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The sectionwise cotangent comparisons commute with restriction. -/
theorem cotangentPresheaf_restriction {Z P : Scheme.{u}} (i : Z ⟶ P) {U V : P.Opens}
    (j : V ⟶ U) :
    let A := Γ(P, U)
    let B := Γ(P, V)
    let J := RingHom.ker (i.app U).hom
    let I := RingHom.ker (i.app V).hom
    let φ := (P.presheaf.map j.op).hom
    letI : Algebra A B := φ.toAlgebra
    let h : J ≤ I.comap φ := fun a ha ↦ by
      have hh := (kernelPower i 1).map j.op (by
        change a ∈ J ^ 1
        rwa [pow_one])
      change φ a ∈ I ^ 1 at hh
      change φ a ∈ I
      simpa only [pow_one] using hh
    letI : Module A ((cotangentPresheaf i).obj (op U)) :=
      ((cotangentPresheaf i).obj (op U)).isModule
    letI : Module B ((cotangentPresheaf i).obj (op V)) :=
      ((cotangentPresheaf i).obj (op V)).isModule
    ∃ (eU : (cotangentPresheaf i).obj (op U) ≃ₗ[A] J.Cotangent)
      (eV : (cotangentPresheaf i).obj (op V) ≃ₗ[B] I.Cotangent),
      (∀ r : J, eU ((cokernel.π (squareInclusion i)).app (op U)
        ⟨r.1, by change r.1 ∈ J ^ 1; simpa only [pow_one] using r.2⟩) = J.toCotangent r) ∧
      (∀ r : I, eV ((cokernel.π (squareInclusion i)).app (op V)
        ⟨r.1, by change r.1 ∈ I ^ 1; simpa only [pow_one] using r.2⟩) = I.toCotangent r) ∧
      ∀ x, eV ((cotangentPresheaf i).map j.op x) =
        J.mapCotangent I (Algebra.ofId A B) h (eU x) := by
  dsimp only
  obtain ⟨eU, heU⟩ := cotangentPresheaf_sections i U
  obtain ⟨eV, heV⟩ := cotangentPresheaf_sections i V
  refine ⟨eU, eV, heU, heV, fun x ↦ ?_⟩
  let J := RingHom.ker (i.app U).hom
  let I := RingHom.ker (i.app V).hom
  let φ := (P.presheaf.map j.op).hom
  let : Algebra Γ(P, U) Γ(P, V) := φ.toAlgebra
  obtain ⟨r, hr⟩ := J.toCotangent_surjective (eU x)
  let r' : (kernelPower i 1).toPresheafOfModules.obj (op U) :=
    ⟨r.1, by change r.1 ∈ J ^ 1; simpa only [pow_one] using r.2⟩
  have hx : x = (cokernel.π (squareInclusion i)).app (op U) r' :=
    eU.injective (hr.symm.trans (heU r).symm)
  rw [hx]
  let a := (kernelPower i 1).toPresheafOfModules.map j.op r'
  let s : I := ⟨a.1, by
    have ha := a.2
    change a.1 ∈ I ^ 1 at ha
    simpa only [pow_one] using ha⟩
  have he : (cotangentPresheaf i).map j.op ((cokernel.π (squareInclusion i)).app (op U) r') =
      (cokernel.π (squareInclusion i)).app (op V) a :=
    congrArg (fun g ↦ g r') ((cokernel.π (squareInclusion i)).naturality j.op).symm
  rw [he]
  change eV ((cokernel.π (squareInclusion i)).app (op V) ⟨s.1, _⟩) = _
  rw [heV, heU, Ideal.mapCotangent_toCotangent]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The map on conormal modules induced by a localization is a module localization. -/
theorem cotangent_isLocalizedModule {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (M : Submonoid R) [IsLocalization M A] (J : Ideal R) :
    IsLocalizedModule M (J.mapCotangent (J.map (algebraMap R A)) (Algebra.ofId R A)
      (Ideal.le_comap_map (f := algebraMap R A))) := by
  let I := J.map (algebraMap R A)
  refine ⟨?_, ?_, ?_⟩
  · intro s
    have h := (IsLocalization.map_units A s).map (Module.toModuleEnd R I.Cotangent)
    convert h using 1
    ext x
    exact (algebraMap_smul A (s : R) x).symm
  · intro y
    obtain ⟨y, rfl⟩ := I.toCotangent_surjective y
    obtain ⟨⟨x, s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff M A).mp y.2
    refine ⟨⟨J.toCotangent x, s⟩, ?_⟩
    change (s : R) • I.toCotangent y = J.mapCotangent I (Algebra.ofId R A) _ (J.toCotangent x)
    rw [← algebraMap_smul A, ← map_smul, Ideal.mapCotangent_toCotangent]
    apply congrArg I.toCotangent
    apply Subtype.ext
    change algebraMap R A s * y.1 = _
    rwa [mul_comm]
  · intro x₁ x₂ h
    obtain ⟨x₁, rfl⟩ := J.toCotangent_surjective x₁
    obtain ⟨x₂, rfl⟩ := J.toCotangent_surjective x₂
    change J.mapCotangent I (Algebra.ofId R A) _ (J.toCotangent x₁) =
      J.mapCotangent I (Algebra.ofId R A) _ (J.toCotangent x₂) at h
    rw [Ideal.mapCotangent_toCotangent, Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq] at h
    change algebraMap R A (x₁ : R) - algebraMap R A (x₂ : R) ∈ I ^ 2 at h
    rw [← map_sub, show I ^ 2 = (J ^ 2).map (algebraMap R A) from (Ideal.map_pow _ _ _).symm] at h
    obtain ⟨s, hs, hs'⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M A _ _).mp h
    refine ⟨⟨s, hs⟩, ?_⟩
    change s • J.toCotangent x₁ = s • J.toCotangent x₂
    rw [← map_smul, ← map_smul, Ideal.toCotangent_eq]
    change s * x₁.1 - s * x₂.1 ∈ J ^ 2
    rwa [← mul_sub]

set_option backward.isDefEq.respectTransparency false in
/-- The sectionwise conormal presheaf restricts by module localization on
principal opens of an ambient affine open. -/
theorem cotangentPresheaf_basicOpen_isLocalizedModule {Z P : Scheme.{u}}
    (i : Z ⟶ P) [IsClosedImmersion i] (U : P.affineOpens) (t : Γ(P, U.1)) :
    let j : P.basicOpen t ⟶ U.1 := homOfLE (P.basicOpen_le t)
    let F := cotangentPresheaf i
    IsLocalizedModule (Submonoid.powers t) (F.map j.op).hom := by
  dsimp only
  let A := Γ(P, U.1)
  let V := P.basicOpen t
  let B := Γ(P, V)
  let j : V ⟶ U.1 := homOfLE (P.basicOpen_le t)
  let F := cotangentPresheaf i
  let φ := (P.presheaf.map j.op).hom
  let : Algebra A B := φ.toAlgebra
  let : IsLocalization.Away t B := U.2.isLocalization_basicOpen t
  let J := RingHom.ker (i.app U.1).hom
  let I := RingHom.ker (i.app V).hom
  have he : J.map (algebraMap A B) = I := away_kernel_of_affine_closed_embedding i U t
  obtain ⟨eU, eV, _, _, h⟩ := cotangentPresheaf_restriction i j
  have hJI : J ≤ I.comap φ := by
    rw [← he]
    exact Ideal.le_comap_map
  let : Module A (F.obj (op U.1)) := (F.obj (op U.1)).isModule
  let : Module B (F.obj (op V)) := (F.obj (op V)).isModule
  let : Module A (F.obj (op V)) := Module.compHom _ (algebraMap A B)
  let : IsScalarTower A B (F.obj (op V)) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let f : F.obj (op U.1) →ₗ[A] F.obj (op V) := (F.map j.op).hom
  let g : J.Cotangent →ₗ[A] I.Cotangent := J.mapCotangent I (Algebra.ofId A B) hJI
  have hloc : IsLocalizedModule (Submonoid.powers t) g := by
    change IsLocalizedModule (Submonoid.powers t) (J.mapCotangent I (Algebra.ofId A B) hJI)
    revert hJI
    rw [← he]
    intro _
    exact cotangent_isLocalizedModule (Submonoid.powers t) J
  have hc : (eV.restrictScalars A).toLinearMap ∘ₗ f = g ∘ₗ eU.toLinearMap :=
    LinearMap.ext h
  apply (IsLocalizedModule.comp_iff_of_bijective_left (Submonoid.powers t)
    (eV.restrictScalars A).toLinearMap eV.bijective).mp
  rw [hc]
  exact (IsLocalizedModule.comp_iff_of_bijective_right (Submonoid.powers t)
    eU.toLinearMap eU.bijective).mpr hloc

set_option backward.isDefEq.respectTransparency false in
/-- If a presheaf agrees with a sheaf on a basis via a presheaf morphism, its
sheafification unit is an isomorphism on the same basis. -/
theorem sheafification_unit_iso_on_basis {X : TopCat.{u}} {B : Set (Opens X)}
    (hB : Opens.IsBasis B) {F : X.Presheaf Ab.{u}} {G : X.Sheaf Ab.{u}}
    (g : F ⟶ G.obj) (hg : ∀ U ∈ B, IsIso (g.app (op U))) :
    ∀ U ∈ B, IsIso ((CategoryTheory.toSheafify (Opens.grothendieckTopology X) F).app (op U)) := by
  let J := Opens.grothendieckTopology X
  let adj := CategoryTheory.sheafificationAdjunction J Ab.{u}
  let a := (adj.homEquiv F G).symm g
  have he : g = CategoryTheory.toSheafify J F ≫ a.hom := by
    change g = adj.unit.app F ≫ (sheafToPresheaf J Ab).map a
    exact ((adj.homEquiv F G).apply_symm_apply g).symm.trans (adj.homEquiv_unit F G a)
  have hstalk (x : X) : IsIso ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map g) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨TopCat.Presheaf.stalkFunctor_map_injective_of_isBasis hB
      (fun U hU ↦ by
        let := hg U hU
        exact (ConcreteCategory.bijective_of_isIso (g.app (op U))).1) x, ?_⟩
    intro t
    obtain ⟨U, hx, hU, s, rfl⟩ := TopCat.Presheaf.exists_mem_germ_eq_of_isBasis hB G.obj x t
    let := hg U hU
    obtain ⟨r, rfl⟩ := (ConcreteCategory.bijective_of_isIso (g.app (op U))).2 s
    exact ⟨F.germ U x hx r, TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx g r⟩
  have ha : IsIso a := by
    apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso a).mpr
    intro x
    let K := TopCat.Presheaf.stalkFunctor Ab.{u} x
    let := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x Ab.{u} F
    have h : IsIso (K.map (CategoryTheory.toSheafify J F) ≫ K.map a.hom) := by
      rw [← Functor.map_comp, ← he]
      exact hstalk x
    exact IsIso.of_isIso_comp_left (K.map (CategoryTheory.toSheafify J F)) (K.map a.hom)
  intro U hU
  let := ha
  let : IsIso (a.hom.app (op U)) :=
    (NatTrans.isIso_iff_isIso_app ((sheafToPresheaf J Ab).map a)).mp inferInstance (op U)
  have hi := hg U hU
  rw [he, NatTrans.comp_app] at hi
  exact IsIso.of_isIso_comp_right ((CategoryTheory.toSheafify J F).app (op U)) (a.hom.app (op U))

section PrincipalBasis

variable {R : CommRingCat.{u}}
  (F : (Spec R).Opensᵒᵖ ⥤ ModuleCat R) (M : ModuleCat R)
  (n : ∀ W : (Spec R).Opens, M ⟶ F.obj (op W))
  (hn : ∀ {V W : (Spec R).Opens} (j : V ⟶ W), n W ≫ F.map j.op = n V)
  (hF : ∀ t : R, IsLocalizedModule (Submonoid.powers t) (n (PrimeSpectrum.basicOpen t)).hom)

set_option backward.isDefEq.respectTransparency false in
private def principalComparison :
    (inducedFunctor (PrimeSpectrum.basicOpen (R := R))).op ⋙ F ⟶
      (inducedFunctor (PrimeSpectrum.basicOpen (R := R))).op ⋙
        (modulesSpecToSheaf.obj (tilde M)).obj where
  app t := by
    let t' : R := t.unop
    letI := hF t'
    exact (IsLocalizedModule.linearEquiv (Submonoid.powers t')
      (n (PrimeSpectrum.basicOpen t')).hom
      (tilde.toOpen M (PrimeSpectrum.basicOpen t')).hom).toModuleIso.hom
  naturality {s t} j := by
    let s' : R := s.unop
    let t' : R := t.unop
    let := hF s'
    let := hF t'
    let g : PrimeSpectrum.basicOpen t' ⟶ PrimeSpectrum.basicOpen s' := j.unop.hom
    let E (r : R) := IsLocalizedModule.linearEquiv (Submonoid.powers r)
      (n (PrimeSpectrum.basicOpen r)).hom
      (tilde.toOpen M (PrimeSpectrum.basicOpen r)).hom
    change F.map g.op ≫ (E t').toModuleIso.hom =
      (E s').toModuleIso.hom ≫ (modulesSpecToSheaf.obj (tilde M)).obj.map g.op
    apply ModuleCat.hom_ext
    apply IsLocalizedModule.ext (Submonoid.powers s') (n (PrimeSpectrum.basicOpen s')).hom
    · intro v
      obtain ⟨k, hk⟩ := v.2
      change s' ^ k = v.1 at hk
      rw [← hk, map_pow]
      exact ((tilde M).isUnit_algebraMap_end_of_le_basicOpen s' (leOfHom g)).pow k
    · ext m
      have hv := congrArg (fun f : M ⟶ F.obj (op (PrimeSpectrum.basicOpen t')) ↦ f m) (hn g)
      change F.map g.op (n (PrimeSpectrum.basicOpen s') m) =
        n (PrimeSpectrum.basicOpen t') m at hv
      have hw := congrArg
        (fun f : M ⟶ (modulesSpecToSheaf.obj (tilde M)).obj.obj (op (PrimeSpectrum.basicOpen t')) ↦
          f m) (tilde.toOpen_res M _ _ g)
      change (modulesSpecToSheaf.obj (tilde M)).obj.map g.op
          (tilde.toOpen M (PrimeSpectrum.basicOpen s') m) =
        tilde.toOpen M (PrimeSpectrum.basicOpen t') m at hw
      change E t' (F.map g.op (n (PrimeSpectrum.basicOpen s') m)) =
        (modulesSpecToSheaf.obj (tilde M)).obj.map g.op
          (E s' (n (PrimeSpectrum.basicOpen s') m))
      rw [hv, IsLocalizedModule.linearEquiv_apply, IsLocalizedModule.linearEquiv_apply, hw]

set_option backward.isDefEq.respectTransparency false in
private theorem principalComparison_isIso (t : R) :
    IsIso ((principalComparison F M n hn hF).app (op t)) := by
  let := hF t
  change IsIso ((IsLocalizedModule.linearEquiv (Submonoid.powers t)
    (n (PrimeSpectrum.basicOpen t)).hom (tilde.toOpen M (PrimeSpectrum.basicOpen t)).hom).toModuleIso.hom)
  infer_instance

end PrincipalBasis

section Chart

variable {P : Scheme.{u}} (U : P.affineOpens)

private abbrev Chart := Spec Γ(P, U.1)

private abbrev chartFunctor : (Chart U).Opens ⥤ P.Opens :=
  (IsAffineOpen.fromSpec (U := U.1) U.2).opensFunctor

private theorem chart_le (W : (Chart U).Opens) : (chartFunctor U).obj W ≤ U.1 :=
  ((IsAffineOpen.fromSpec (U := U.1) U.2).image_le_opensRange W).trans U.2.opensRange_fromSpec.le

private abbrev chartRes (W : (Chart U).Opens) :
    Γ(P, U.1) ⟶ Γ(P, (chartFunctor U).obj W) :=
  P.presheaf.map (homOfLE (chart_le U W)).op

private abbrev sectionsOver (F : P.PresheafOfModules) {V : P.Opens} (h : V ≤ U.1) :
    ModuleCat Γ(P, U.1) :=
  (ModuleCat.restrictScalars (P.presheaf.map (homOfLE h).op).hom).obj (F.obj (op V))

set_option backward.isDefEq.respectTransparency false in
/-- Sections on the chart, with scalars restricted to the ambient affine section ring. -/
private def chartPresheaf (F : P.PresheafOfModules) :
    (Chart U).Opensᵒᵖ ⥤ ModuleCat Γ(P, U.1) where
  obj W := sectionsOver U F (chart_le U W.unop)
  map {V W} j := ModuleCat.ofHom
    (X := sectionsOver U F (chart_le U V.unop))
    (Y := sectionsOver U F (chart_le U W.unop))
    { toFun := F.map ((chartFunctor U).op.map j)
      map_add' := map_add _
      map_smul' := fun r x ↦ by
        let x' : F.obj ((chartFunctor U).op.obj V) := x
        change F.restrictₛₗ ((chartFunctor U).op.map j) (chartRes U V.unop r • x') =
          chartRes U W.unop r • F.restrictₛₗ ((chartFunctor U).op.map j) x'
        rw [(F.restrictₛₗ _).map_smulₛₗ]
        congr 1
        change (chartRes U V.unop ≫ P.presheaf.map ((chartFunctor U).op.map j)) r =
          chartRes U W.unop r
        rw [← Functor.map_comp]
        rfl }
  map_id W := by
    ext x
    change F.presheaf.map ((chartFunctor U).op.map (𝟙 W)) x = x
    have h : (chartFunctor U).op.map (𝟙 W) = 𝟙 _ := (chartFunctor U).op.map_id W
    rw [h, F.presheaf.map_id]
    rfl
  map_comp j k := by
    ext x
    change F.map ((chartFunctor U).op.map (j ≫ k)) x =
      F.map ((chartFunctor U).op.map k) (F.map ((chartFunctor U).op.map j) x)
    rw [Functor.map_comp, PresheafOfModules.map_comp_apply]

private abbrev chartNumerator (F : P.PresheafOfModules) (W : (Chart U).Opens) :
    F.obj (op U.1) ⟶ (chartPresheaf U F).obj (op W) :=
  F.map (homOfLE (chart_le U W)).op

set_option backward.isDefEq.respectTransparency false in
private theorem chartNumerator_naturality (F : P.PresheafOfModules) {V W : (Chart U).Opens}
    (j : V ⟶ W) :
    chartNumerator U F W ≫ (chartPresheaf U F).map j.op = chartNumerator U F V := by
  ext x
  exact (F.map_comp_apply (homOfLE (chart_le U W)).op ((chartFunctor U).op.map j.op) x).symm

set_option backward.isDefEq.respectTransparency false in
private theorem chartNumerator_isLocalizedModule {Z : Scheme.{u}} (i : Z ⟶ P)
    [IsClosedImmersion i] (t : Γ(P, U.1)) :
    IsLocalizedModule (Submonoid.powers t)
      (chartNumerator U (cotangentPresheaf i) (PrimeSpectrum.basicOpen t)).hom := by
  have e : (chartFunctor U).obj (PrimeSpectrum.basicOpen t) = P.basicOpen t :=
    U.2.fromSpec_image_basicOpen t
  generalize chart_le U (PrimeSpectrum.basicOpen t) = h
  change IsLocalizedModule (Submonoid.powers t)
    ((cotangentPresheaf i).map (homOfLE h).op).hom
  generalize (chartFunctor U).obj (PrimeSpectrum.basicOpen t) = V at e h ⊢
  subst V
  exact cotangentPresheaf_basicOpen_isLocalizedModule i U t

set_option backward.isDefEq.respectTransparency false in
private theorem cotangentUnit_basicOpen_bijective {Z : Scheme.{u}} (i : Z ⟶ P)
    [IsClosedImmersion i] (t : Γ(P, U.1)) :
    Function.Bijective ((cotangentUnit i).app
      (op ((chartFunctor U).obj (PrimeSpectrum.basicOpen t)))) := by
  let R := Γ(P, U.1)
  let A := Ab.{u}
  let F := cotangentPresheaf i
  let G := chartFunctor U
  let K := Opens.grothendieckTopology (Chart U : TopCat)
  let J := Opens.grothendieckTopology (P : TopCat)
  let T := (sheafCompose K (forget₂ (ModuleCat R) A)).obj
    (modulesSpecToSheaf.obj (tilde (F.obj (op U.1))))
  let b := principalComparison (chartPresheaf U F) (F.obj (op U.1))
    (chartNumerator U F) (chartNumerator_naturality U F) (chartNumerator_isLocalizedModule U i)
  let c : (inducedFunctor (PrimeSpectrum.basicOpen (R := R))).op ⋙ (G.op ⋙ F.presheaf) ⟶
      (inducedFunctor (PrimeSpectrum.basicOpen (R := R))).op ⋙ T.obj :=
    Functor.whiskerRight b (forget₂ (ModuleCat R) A)
  let a := TopCat.Sheaf.restrictHomEquivHom (G.op ⋙ F.presheaf) T
    (PrimeSpectrum.isBasis_basic_opens (R := R)) c
  have ha : ∀ W ∈ Set.range (PrimeSpectrum.basicOpen (R := R)), IsIso (a.app (op W)) := by
    rintro W ⟨s, rfl⟩
    change IsIso ((TopCat.Sheaf.restrictHomEquivHom _ T _ c).app (op (PrimeSpectrum.basicOpen s)))
    rw [TopCat.Sheaf.extend_hom_app]
    change IsIso ((forget₂ (ModuleCat R) A).map (b.app (op s)))
    let : IsIso (b.app (op s)) := principalComparison_isIso _ _ _ _ _ s
    infer_instance
  let W := PrimeSpectrum.basicOpen t
  let E := (G.pushforwardContinuousSheafificationCompatibility A K J).app F.presheaf
  let : IsIso ((CategoryTheory.toSheafify K (G.op ⋙ F.presheaf)).app (op W)) :=
    sheafification_unit_iso_on_basis PrimeSpectrum.isBasis_basic_opens a ha W ⟨t, rfl⟩
  have he : IsIso (E.hom.hom.app (op W)) := by infer_instance
  have hcomp := congrArg
    (fun k : G.op ⋙ F.presheaf ⟶ (G.sheafPushforwardContinuous A K J).obj
      ((presheafToSheaf J A).obj F.presheaf) |>.obj ↦ k.app (op W))
    (G.toSheafify_pullbackSheafificationCompatibility A K J F.presheaf)
  change (CategoryTheory.toSheafify K (G.op ⋙ F.presheaf)).app (op W) ≫
      E.hom.hom.app (op W) =
    (CategoryTheory.toSheafify J F.presheaf).app (op (G.obj W)) at hcomp
  have hIso : IsIso ((CategoryTheory.toSheafify J F.presheaf).app (op (G.obj W))) := by
    rw [← hcomp]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso ((CategoryTheory.toSheafify J F.presheaf).app
    (op (G.obj W)))

set_option backward.isDefEq.respectTransparency false in
private theorem chartRes_appIso (W : (Chart U).Opens) :
    chartRes U W ≫ (U.2.fromSpec.appIso W).hom =
      (Scheme.ΓSpecIso Γ(P, U.1)).inv ≫ (Chart U).presheaf.map W.leTop.op := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  change U.2.fromSpec.app U.1 ≫ (Chart U).presheaf.map (homOfLE _).op = _
  rw [U.2.fromSpec_app_self, Category.assoc, ← (Chart U).presheaf.map_comp]
  rfl

private abbrev chartCotangent {Z : Scheme.{u}} (i : Z ⟶ P) : (Chart U).Modules :=
  (ambientCotangent i).restrict U.2.fromSpec

set_option backward.isDefEq.respectTransparency false in
private def chartUnit {Z : Scheme.{u}} (i : Z ⟶ P) :
    chartPresheaf U (cotangentPresheaf i) ⟶ (modulesSpecToSheaf.obj (chartCotangent U i)).obj where
  app W := ModuleCat.ofHom
    (X := (chartPresheaf U (cotangentPresheaf i)).obj W)
    (Y := (modulesSpecToSheaf.obj (chartCotangent U i)).obj.obj W)
    { toFun := (cotangentUnit i).app ((chartFunctor U).op.obj W)
      map_add' := map_add _
      map_smul' := fun r x ↦ by
        let f := U.2.fromSpec
        let x' : (cotangentPresheaf i).obj ((chartFunctor U).op.obj W) := x
        have hr := congrArg (fun k : Γ(P, U.1) ⟶ Γ(P, (chartFunctor U).obj W.unop) ↦ k r)
          (show ((Scheme.ΓSpecIso Γ(P, U.1)).inv ≫
              (Chart U).presheaf.map W.unop.leTop.op) ≫ (f.appIso W.unop).inv =
            chartRes U W.unop from by
              rw [← chartRes_appIso U W.unop, Category.assoc, Iso.hom_inv_id, Category.comp_id])
        change (f.appIso W.unop).inv
              ((Chart U).presheaf.map W.unop.leTop.op ((Scheme.ΓSpecIso Γ(P, U.1)).inv r)) =
            chartRes U W.unop r at hr
        change (cotangentUnit i).app ((chartFunctor U).op.obj W) (chartRes U W.unop r • x') =
          (f.appIso W.unop).inv
              ((Chart U).presheaf.map W.unop.leTop.op ((Scheme.ΓSpecIso Γ(P, U.1)).inv r)) •
            ((cotangentUnit i).app ((chartFunctor U).op.obj W) x' :
              (ambientCotangent i).val.obj ((chartFunctor U).op.obj W))
        rw [hr]
        exact ((cotangentUnit i).app ((chartFunctor U).op.obj W)).hom.map_smul _ _ }
  naturality {_ _} j := by
    ext x
    exact (PresheafOfModules.naturality_apply (cotangentUnit i) ((chartFunctor U).op.map j) x)

set_option backward.isDefEq.respectTransparency false in
private def chartComparison {Z : Scheme.{u}} (i : Z ⟶ P) :
    tilde ((cotangentPresheaf i).obj (op U.1)) ⟶ chartCotangent U i :=
  tilde.map (chartNumerator U (cotangentPresheaf i) ⊤ ≫ (chartUnit U i).app (op ⊤)) ≫
    (chartCotangent U i).fromTildeΓ

set_option backward.isDefEq.respectTransparency false in
private theorem chartComparison_numerator {Z : Scheme.{u}} (i : Z ⟶ P) (W : (Chart U).Opens) :
    tilde.toOpen ((cotangentPresheaf i).obj (op U.1)) W ≫
      (modulesSpecToSheaf.map (chartComparison U i)).hom.app (op W) =
    chartNumerator U (cotangentPresheaf i) W ≫ (chartUnit U i).app (op W) := by
  let g := chartNumerator U (cotangentPresheaf i) ⊤ ≫ (chartUnit U i).app (op ⊤)
  let N := chartCotangent U i
  change tilde.toOpen _ W ≫ (modulesSpecToSheaf.map (tilde.map g ≫ N.fromTildeΓ)).hom.app (op W) = _
  rw [CategoryTheory.Functor.map_comp]
  change tilde.toOpen _ W ≫
      ((modulesSpecToSheaf.map (tilde.map g)).hom.app (op W) ≫
        (modulesSpecToSheaf.map N.fromTildeΓ).hom.app (op W)) = _
  rw [tilde.toOpen_map_app_assoc, Scheme.Modules.toOpen_fromTildeΓ_app]
  dsimp only [g]
  rw [Category.assoc, ← (chartUnit U i).naturality (homOfLE (le_top : W ≤ ⊤)).op,
    ← Category.assoc, chartNumerator_naturality]

set_option backward.isDefEq.respectTransparency false in
private theorem chartComparison_isIso {Z : Scheme.{u}} (i : Z ⟶ P)
    [IsClosedImmersion i] : IsIso (chartComparison U i) := by
  rw [← isIso_iff_of_reflects_iso _ (modulesSpecToSheaf (R := Γ(P, U.1)))]
  apply TopCat.Sheaf.isIso_iff_isIso_basis PrimeSpectrum.isBasis_basic_opens
  intro t
  let W := PrimeSpectrum.basicOpen t
  let f := (tilde.toOpen ((cotangentPresheaf i).obj (op U.1)) W).hom
  let g := ((modulesSpecToSheaf.map (chartComparison U i)).hom.app (op W)).hom
  let n := (chartNumerator U (cotangentPresheaf i) W).hom
  let η := ((chartUnit U i).app (op W)).hom
  have hη : Function.Bijective η := cotangentUnit_basicOpen_bijective U i t
  have hloc : IsLocalizedModule (Submonoid.powers t) (η ∘ₗ n) :=
    (IsLocalizedModule.comp_iff_of_bijective_left (Submonoid.powers t) η hη).mpr
      (chartNumerator_isLocalizedModule U i t)
  have hcomp : g ∘ₗ f = η ∘ₗ n :=
    congrArg ModuleCat.Hom.hom (chartComparison_numerator U i W)
  let : IsLocalizedModule (Submonoid.powers t) (g ∘ₗ f) := hcomp ▸ hloc
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective g
  rw [← IsLocalizedModule.linearEquiv_of_isLocalizedModule_comp (Submonoid.powers t) f g]
  exact (IsLocalizedModule.linearEquiv (Submonoid.powers t) f (g ∘ₗ f)).bijective

end Chart

private def cotangentSectionsEquiv {Z P : Scheme.{u}} (i : Z ⟶ P) (U : P.Opens) :
    letI : Module Γ(P, U) ((cotangentPresheaf i).obj (op U)) :=
      ((cotangentPresheaf i).obj (op U)).isModule
    (cotangentPresheaf i).obj (op U) ≃ₗ[Γ(P, U)] (RingHom.ker (i.app U).hom).Cotangent :=
  (cotangentPresheaf_sections i U).choose

set_option backward.isDefEq.respectTransparency false in
/-- On each affine chart, the ambient cotangent sheaf is associated to the
cotangent module of the kernel of the chart's quotient map. -/
def cotangentChartIso : CotangentChartIsoType.{u} := by
  intro Z P i _ U
  letI := chartComparison_isIso U i
  exact (tilde.functor Γ(P, U.1)).mapIso (cotangentSectionsEquiv i U.1).symm.toModuleIso ≪≫
    asIso (chartComparison U i)

set_option backward.isDefEq.respectTransparency false in
/-- On global sections the comparison is induced by the actual cokernel projection
and the sheafification unit. -/
theorem cotangentChartIso_quotient : CotangentChartIsoQuotient cotangentChartIso.{u} := by
  intro Z P i _ U r
  let J := RingHom.ker (i.app U.1).hom
  let F := cotangentPresheaf i
  let V : (Chart U).Opens := ⊤
  let e := (cotangentSectionsEquiv i U.1).symm.toModuleIso.hom
  have he : e (J.toCotangent r) = quotientSection i U.1 r := by
    let e₀ := cotangentSectionsEquiv i U.1
    change e₀.symm (J.toCotangent r) = quotientSection i U.1 r
    have hq : e₀ (quotientSection i U.1 r) = J.toCotangent r :=
      (cotangentPresheaf_sections i U.1).choose_spec r
    rw [← hq, e₀.symm_apply_apply]
  have h : tilde.toOpen (cotangentModule i U.1) V ≫
      (modulesSpecToSheaf.map ((cotangentChartIso i U).hom)).hom.app (op V) =
      e ≫ chartNumerator U F V ≫ (chartUnit U i).app (op V) := by
    change tilde.toOpen _ V ≫ (modulesSpecToSheaf.map
      (tilde.map e ≫ chartComparison U i)).hom.app (op V) = _
    rw [CategoryTheory.Functor.map_comp]
    change tilde.toOpen _ V ≫
        ((modulesSpecToSheaf.map (tilde.map e)).hom.app (op V) ≫
          (modulesSpecToSheaf.map (chartComparison U i)).hom.app (op V)) = _
    rw [tilde.toOpen_map_app_assoc]
    exact congrArg (e ≫ ·) (chartComparison_numerator U i V)
  have hs := congrArg (fun k : cotangentModule i U.1 ⟶
      (modulesSpecToSheaf.obj (chartCotangent U i)).obj.obj (op V) ↦ k (J.toCotangent r)) h
  change (cotangentChartIso i U).hom.app V (tilde.toOpen (cotangentModule i U.1) V (J.toCotangent r)) =
      (cotangentUnit i).app ((chartFunctor U).op.obj (op V))
        (F.map (homOfLE (chart_le U V)).op (e (J.toCotangent r))) at hs
  change (ambientCotangent i).val.map (eqToHom (chartImageTop U).symm).op
      ((cotangentChartIso i U).hom.app V (tilde.toOpen (cotangentModule i U.1) V (J.toCotangent r))) = _
  rw [hs, he]
  let a := (homOfLE (chart_le U V)).op
  let b := (eqToHom (chartImageTop U).symm).op
  let x := quotientSection i U.1 r
  have hId : a ≫ b = 𝟙 (op U.1) := Subsingleton.elim _ _
  have hx : F.map b (F.map a x) = x := by
    apply (F.map_comp_apply a b x).symm.trans
    change F.presheaf.map (a ≫ b) x = x
    rw [hId, F.presheaf.map_id]
    rfl
  exact (PresheafOfModules.naturality_apply (cotangentUnit i) b (F.map a x)).symm.trans
    (congrArg (fun y : F.obj (op U.1) ↦ (cotangentUnit i).app (op U.1) y) hx)

theorem cotangent_chart : Specs.SchemeFoundations.ConormalAmbientCharts.cotangent_chart.{u} :=
  ⟨cotangentChartIso, cotangentChartIso_quotient⟩

end

end SchemeFoundations.ConormalAmbientCharts
