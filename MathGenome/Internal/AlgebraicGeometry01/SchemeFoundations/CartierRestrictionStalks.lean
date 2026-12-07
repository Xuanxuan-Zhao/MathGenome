import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierRestrictionStalks
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.Localization.BaseChange

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

universe u

namespace SchemeFoundations.CartierRestrictionStalks

open CartierRestrictionStalkSpecs ChowCycleSpecs
open Specs.SchemeFoundations.AffineModuleOperations (sectionsOn qcInclusion)

noncomputable section

set_option linter.style.haveILetI false

variable {X Y : Scheme.{u}}

open private SchemeFoundations.ChowCycleGroups.restrictStalkLinearMap from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private SchemeFoundations.LineBundles.stalkMap from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private SchemeFoundations.AffineModuleOperations.chartSectionsIso
  SchemeFoundations.AffineModuleOperations.chartTildeIso
  SchemeFoundations.AffineModuleOperations.pullbackRestrictComparison from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations
open private SchemeFoundations.CoherentModules.coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

set_option backward.isDefEq.respectTransparency false in
private lemma chart_germ_stalkMap (U : X.affineOpens) (p : PrimeSpectrum Γ(X, U.1))
    (hp : U.2.fromSpec p ∈ U.1) (a : Γ(X, U.1)) :
    U.2.fromSpec.stalkMap p (X.presheaf.germ U.1 _ hp a) =
      StructureSheaf.toStalk Γ(X, U.1) p a := by
  rw [Scheme.Hom.germ_stalkMap_apply, U.2.fromSpec_app_self, ConcreteCategory.comp_apply]
  rw [← TopCat.Presheaf.germ_res_apply (i := eqToHom U.2.fromSpec_preimage_self.symm)]
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma chart_germ_sections (F : X.Modules) (U : X.affineOpens)
    (p : PrimeSpectrum Γ(X, U.1)) (hp : U.2.fromSpec p ∈ U.1)
    (s : Γ(F.restrict U.2.fromSpec, ⊤)) :
    (Scheme.Modules.restrictStalkNatIso U.2.fromSpec p).inv.app F
      (F.presheaf.germ U.1 _ hp ((SchemeFoundations.AffineModuleOperations.chartSectionsIso U.2).hom.app F s)) =
      (F.restrict U.2.fromSpec).presheaf.germ ⊤ p trivial s := by
  let f := U.2.fromSpec
  let e := (Scheme.Modules.restrictStalkNatIso f p).app F
  let h : f ''ᵁ ⊤ = U.1 := f.image_top_eq_opensRange.trans U.2.opensRange_fromSpec
  let d : U.1 ⟶ f ''ᵁ ⊤ := eqToHom h.symm
  apply (ConcreteCategory.bijective_of_isIso e.hom).injective
  change e.hom (e.inv _) = e.hom _
  have h₁ (a : ModuleStalk F (f p)) : e.hom (e.inv a) = a :=
    ConcreteCategory.congr_hom e.inv_hom_id a
  rw [h₁]
  exact (F.presheaf.germ_res_apply d (f p) hp ((F.restrictAppIso f ⊤).hom s)).trans
    (ConcreteCategory.congr_hom
      (Scheme.Modules.germ_restrictStalkNatIso_hom_app f p F (show p ∈ ⊤ from trivial)) s).symm

set_option backward.isDefEq.respectTransparency false in
private lemma tilde_germ_top (R : CommRingCat.{u}) (N : ModuleCat.{u} R)
    (p : PrimeSpectrum R) (s : N) :
    (tilde N).presheaf.germ ⊤ p trivial ((tilde.isoTop N).hom s) = tilde.toStalk N p s := by
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private lemma affineStalkModule_of_chart (F : X.Modules) (U : X.affineOpens)
    [(F.restrict U.2.fromSpec).IsQuasicoherent] (x : U.1) :
    letI := X.presheaf.algebra_section_stalk x
    letI := Module.compHom (ModuleStalk F x.1) (algebraMap Γ(X, U.1) (X.presheaf.stalk x.1))
    IsLocalizedModule (U.2.primeIdealOf x).asIdeal.primeCompl (affineStalkGerm F U.1 x) := by
  let f := U.2.fromSpec
  let p := U.2.primeIdealOf x
  have hp : f p = x.1 := U.2.fromSpec_primeIdealOf x
  have hx : f p ∈ U.1 := hp ▸ x.2
  have hex : (⟨f p, hx⟩ : U.1) = x := Subtype.ext hp
  suffices h : ∀ (q : PrimeSpectrum Γ(X, U.1)) (hq : f q ∈ U.1),
      letI := X.presheaf.algebra_section_stalk ⟨f q, hq⟩
      letI := Module.compHom (ModuleStalk F (f q))
        (algebraMap Γ(X, U.1) (X.presheaf.stalk (f q)))
      IsLocalizedModule q.asIdeal.primeCompl (affineStalkGerm F U.1 ⟨f q, hq⟩) by
    let L (y : U.1) : Prop :=
      letI := X.presheaf.algebra_section_stalk y
      letI := Module.compHom (ModuleStalk F y.1)
        (algebraMap Γ(X, U.1) (X.presheaf.stalk y.1))
      IsLocalizedModule p.asIdeal.primeCompl (affineStalkGerm F U.1 y)
    exact (congrArg L hex).mp (h p hx)
  intro q hq
  let R := Γ(X, U.1)
  let B := X.presheaf.stalk (f q)
  let M := ModuleStalk F (f q)
  let G := F.restrict f
  let N := (moduleSpecΓFunctor (R := R)).obj G
  let L := ModuleStalk (tilde N) q
  letI : Algebra R B := X.presheaf.algebra_section_stalk ⟨f q, hq⟩
  letI : Module R M := Module.compHom M (algebraMap R B)
  letI : Module R L := inferInstanceAs (Module R ((tilde N).presheaf.stalk q))
  letI : G.IsQuasicoherent := inferInstanceAs (F.restrict U.2.fromSpec).IsQuasicoherent
  let e := asIso G.fromTildeΓ
  let l₁ := SchemeFoundations.ChowCycleGroups.restrictStalkLinearMap f F q
  let l₂ := SchemeFoundations.LineBundles.stalkMap e.inv q
  let k : M →ₗ[R] L :=
    { toFun := fun s => l₂ (l₁ s)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun a b => by
        change l₂ (l₁ ((X.presheaf.germ U.1 _ hq a : B) • b)) = a • l₂ (l₁ b)
        rw [l₁.map_smulₛₗ, l₂.map_smul, chart_germ_stalkMap U q hq a]
        rfl }
  have hk : Function.Bijective k :=
    (ConcreteCategory.bijective_of_isIso
      ((Scheme.Modules.toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} q).map e.inv)).comp
      (ConcreteCategory.bijective_of_isIso ((Scheme.Modules.restrictStalkNatIso f q).inv.app F))
  let c := (SchemeFoundations.AffineModuleOperations.chartSectionsIso U.2).app F
  have hcomp : k ∘ₗ affineStalkGerm F U.1 ⟨f q, hq⟩ =
      (tilde.toStalk N q).hom ∘ₗ c.inv.hom := by
    ext s
    change l₂ (l₁ (F.presheaf.germ U.1 _ hq s)) = tilde.toStalk N q (c.inv s)
    have he : c.hom (c.inv s) = s := ConcreteCategory.congr_hom c.inv_hom_id s
    conv_lhs => rw [← he]
    rw [show l₁ (F.presheaf.germ U.1 _ hq (c.hom (c.inv s))) =
      G.presheaf.germ ⊤ q trivial (c.inv s) from chart_germ_sections F U q hq _]
    rw [← tilde_germ_top]
    apply (ConcreteCategory.bijective_of_isIso
      ((Scheme.Modules.toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} q).map e.hom)).injective
    change (TopCat.Presheaf.stalkFunctor Ab.{u} q).map e.hom.mapPresheaf
      ((TopCat.Presheaf.stalkFunctor Ab.{u} q).map e.inv.mapPresheaf _) =
      (TopCat.Presheaf.stalkFunctor Ab.{u} q).map e.hom.mapPresheaf _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    change (TopCat.Presheaf.stalkFunctor Ab.{u} q).map ((Scheme.Modules.toPresheaf _).map
      (e.inv ≫ e.hom)) _ = _
    let S := Scheme.Modules.toPresheaf (Spec R) ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} q
    have hId : S.map (e.inv ≫ e.hom) = 𝟙 (S.obj G) :=
      (congrArg (fun a => S.map a) e.inv_hom_id).trans (S.map_id G)
    change S.map (e.inv ≫ e.hom) _ = _
    rw [hId, ConcreteCategory.id_apply]
    have ht := ConcreteCategory.congr_hom (Scheme.Modules.toOpen_fromTildeΓ_app G ⊤) (c.inv s)
    simp only [ConcreteCategory.comp_apply, homOfLE_refl, op_id] at ht
    have hi := (modulesSpecToSheaf.obj G).obj.map_id (op (⊤ : (Spec R).Opens))
    have htop (t : N) : ((modulesSpecToSheaf.obj G).obj.map (𝟙 (op (⊤ : (Spec R).Opens)))) t = t :=
      ConcreteCategory.congr_hom hi t
    exact (congrArg (G.presheaf.germ ⊤ q trivial) (ht.trans (htop (c.inv s))).symm).trans
      (TopCat.Presheaf.stalkFunctor_map_germ_apply (⊤ : (Spec R).Opens) (q : Spec R)
        trivial e.hom.mapPresheaf ((tilde.isoTop N).hom (c.inv s))).symm
  apply (IsLocalizedModule.comp_iff_of_bijective_left _ k hk).mp
  rw [hcomp]
  exact IsLocalizedModule.of_linearEquiv_right _ _ c.symm.toLinearEquiv

theorem affineStalkModule : AffineStalkModule.{u} := by
  intro X F _ U x
  exact affineStalkModule_of_chart F U x

set_option backward.isDefEq.respectTransparency false in
private def affineStalkBaseChange (F : X.Modules) (U : X.affineOpens)
    [(F.restrict U.2.fromSpec).IsQuasicoherent] (x : U.1) :
    letI := X.presheaf.algebra_section_stalk x
    (X.presheaf.stalk x.1) ⊗[Γ(X, U.1)] (sectionsOn X U.1).obj F ≃ₗ[X.presheaf.stalk x.1] ModuleStalk F x.1 := by
  letI := X.presheaf.algebra_section_stalk x
  letI := Module.compHom (ModuleStalk F x.1) (algebraMap Γ(X, U.1) (X.presheaf.stalk x.1))
  haveI : IsScalarTower Γ(X, U.1) (X.presheaf.stalk x.1) (ModuleStalk F x.1) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI := U.2.isLocalization_stalk x
  haveI := affineStalkModule_of_chart F U x
  exact (IsLocalizedModule.isBaseChange (U.2.primeIdealOf x).asIdeal.primeCompl
    (X.presheaf.stalk x.1) (affineStalkGerm F U.1 x)).equiv

theorem coherentStalkFinite : CoherentStalkFinite.{u} := by
  intro X _ F hF x
  haveI := SchemeFoundations.CoherentModules.coherent_isQuasicoherent hF
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let U' : X.affineOpens := ⟨U, hU⟩
  letI := X.presheaf.algebra_section_stalk (⟨x, hx⟩ : U)
  haveI := ((SchemeFoundations.CoherentModules.coherent_iff_finite_affine_sections X F).mp hF U hU).2
  exact Module.Finite.of_surjective (affineStalkBaseChange F U' ⟨x, hx⟩).toLinearMap
    (affineStalkBaseChange F U' ⟨x, hx⟩).surjective


set_option backward.isDefEq.respectTransparency false in
private def chartPullbackTildeIso (f : X ⟶ Y) (F : Y.Modules) [hF : F.IsQuasicoherent]
    (U : Y.affineOpens) (V : X.affineOpens) (hVU : V.1 ≤ f ⁻¹ᵁ U.1) :
    ((Scheme.Modules.pullback f).obj F).restrict V.2.fromSpec ≅
      tilde ((ModuleCat.extendScalars (f.appLE U.1 V.1 hVU).hom).obj ((sectionsOn Y U.1).obj F)) := by
  let φ := f.appLE U.1 V.1 hVU
  let g := Spec.map φ
  have hw : V.2.fromSpec ≫ f = g ≫ U.2.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec f U.2 V.2 hVU).symm
  let Q : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory := ⟨F, hF⟩
  let e := Classical.choose SchemeFoundations.AffineModuleOperations.affine_adjoint_formulas
  exact (SchemeFoundations.AffineModuleOperations.pullbackRestrictComparison hw).app F ≪≫
    (Scheme.Modules.pullback g).mapIso ((SchemeFoundations.AffineModuleOperations.chartTildeIso U.2).app Q).symm ≪≫ (e _ _ φ).app _

set_option backward.isDefEq.respectTransparency false in
theorem coherentPullback : CoherentPullback.{u} := by
  intro X Y _ _ f F hF
  haveI := SchemeFoundations.CoherentModules.coherent_isQuasicoherent hF
  let J := {UV : Y.affineOpens × X.affineOpens // UV.2.1 ≤ f ⁻¹ᵁ UV.1.1}
  apply (SchemeFoundations.CoherentModules.coherent_iff_finite_affine_cover X _).mpr
  refine ⟨J, fun j => j.val.2.1, ?_, fun j => j.val.2.2, ?_⟩
  · apply eq_top_iff.mpr
    intro x hx
    obtain ⟨_, ⟨U, hU, rfl⟩, hy, _⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ f ⁻¹ᵁ U from hy)
        (f ⁻¹ᵁ U).isOpen
    exact Opens.mem_iSup.mpr ⟨⟨(⟨U, hU⟩, ⟨V, hV⟩), hVU⟩, hxV⟩
  · intro j
    let U := j.val.1
    let V := j.val.2
    let φ := f.appLE U.1 V.1 j.property
    let N := (sectionsOn Y U.1).obj F
    haveI : Module.Finite Γ(Y, U.1) N :=
      ((SchemeFoundations.CoherentModules.coherent_iff_finite_affine_sections Y F).mp hF U.1 U.2).2
    letI := φ.hom.toAlgebra
    exact ⟨(ModuleCat.extendScalars φ.hom).obj N, by
      change Module.Finite Γ(X, V.1) (Γ(X, V.1) ⊗[Γ(Y, U.1)] N)
      infer_instance, ⟨(chartPullbackTildeIso f F U V j.property).symm⟩⟩

set_option backward.isDefEq.respectTransparency false in
theorem pullbackStalkTensor : PullbackStalkTensor.{u} := by
  intro X Y f F _ x
  obtain ⟨_, ⟨U, hU, rfl⟩, hy, _⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hx, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ f ⁻¹ᵁ U from hy)
      (f ⁻¹ᵁ U).isOpen
  let U' : Y.affineOpens := ⟨U, hU⟩
  let V' : X.affineOpens := ⟨V, hV⟩
  let G := (Scheme.Modules.pullback f).obj F
  let φ := f.appLE U V hVU
  let R := Γ(Y, U)
  let A := Γ(X, V)
  let P := Y.presheaf.stalk (f x)
  let S := X.presheaf.stalk x
  let N := (sectionsOn Y U).obj F
  letI : Algebra R A := φ.hom.toAlgebra
  letI : Algebra R P := Y.presheaf.algebra_section_stalk ⟨f x, hy⟩
  letI : Algebra A S := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  letI : Algebra P S := (f.stalkMap x).hom.toAlgebra
  letI : Algebra R S := ((algebraMap A S).comp (algebraMap R A)).toAlgebra
  haveI : IsScalarTower R A S := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R P S := IsScalarTower.of_algebraMap_eq' (by
    ext a
    change X.presheaf.germ V x hx (f.appLE U V hVU a) =
      f.stalkMap x (Y.presheaf.germ U (f x) hy a)
    rw [f.germ_stalkMap_apply]
    exact X.presheaf.germ_res_apply (homOfLE hVU) x hx (f.app U a))
  let e := chartPullbackTildeIso f F U' V' hVU
  letI : (G.restrict V'.2.fromSpec).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec A).ringCatSheaf).prop_of_iso e.symm
      (inferInstanceAs (tilde ((ModuleCat.extendScalars φ.hom).obj N)).IsQuasicoherent)
  let c := ((SchemeFoundations.AffineModuleOperations.chartSectionsIso hV).symm.app G ≪≫
    (moduleSpecΓFunctor (R := A)).mapIso e ≪≫
      (tilde.isoTop _).symm).toLinearEquiv
  let eX := affineStalkBaseChange G V' ⟨x, hx⟩
  let eY := affineStalkBaseChange F U' ⟨f x, hy⟩
  exact ⟨eX.symm ≪≫ₗ TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) c ≪≫ₗ
    TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S N ≪≫ₗ
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R P S S N).symm ≪≫ₗ TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) eY⟩


open Specs.SchemeFoundations.ClosedSubschemes (idealStalk pushedStructure)

set_option backward.isDefEq.respectTransparency false in
private lemma chartIdealStalk_eq_of_le (I : X.IdealSheafData)
    (U V : X.affineOpens) (h : V ≤ U) (x : V.1) :
    chartIdealStalk I U ⟨x.1, h x.2⟩ = chartIdealStalk I V x := by
  unfold chartIdealStalk
  rw [← I.map_ideal h, Ideal.map_map, ← CommRingCat.hom_comp]
  exact congrArg (fun a : Γ(X, U.1) ⟶ X.presheaf.stalk x.1 => (I.ideal U).map a.hom)
    (X.presheaf.germ_res (homOfLE (show V.1 ≤ U.1 from h)) x.1 x.2).symm

set_option backward.isDefEq.respectTransparency false in
theorem idealStalk_eq_chart (I : X.IdealSheafData) (U : X.affineOpens) (x : U.1) :
    idealStalk I x.1 = chartIdealStalk I U x := by
  let J : {V : X.affineOpens // x.1 ∈ V.1} → Ideal (X.presheaf.stalk x.1) :=
    fun W => chartIdealStalk I W.1 ⟨x.1, W.2⟩
  change iSup J = J ⟨U, x.2⟩
  apply le_antisymm
  · apply iSup_le
    intro W
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hle⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x.1 ∈ (U.1 ⊓ W.1.1) from ⟨x.2, W.2⟩) (U.1 ⊓ W.1.1).isOpen
    let V' : X.affineOpens := ⟨V, hV⟩
    exact ((chartIdealStalk_eq_of_le I W.1 V' (hle.trans inf_le_right) ⟨x.1, hxV⟩).trans
      (chartIdealStalk_eq_of_le I U V' (hle.trans inf_le_left) ⟨x.1, hxV⟩).symm).le
  · exact le_iSup J ⟨U, x.2⟩

set_option backward.isDefEq.respectTransparency false in
theorem closedImmersionStalkKer : ClosedImmersionStalkKer.{u} := by
  intro X I z U hz
  let i := I.subschemeι
  let x := i z
  obtain ⟨e, he⟩ := SchemeFoundations.ClosedSubschemes.structure_stalk_quotient i x
  let β := TopCat.Presheaf.stalkPushforward CommRingCat.{u} i.base I.subscheme.presheaf z
  haveI : IsIso β := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    _ i.isClosedEmbedding.isInducing I.subscheme.presheaf z
  have h : (i.stalkMap z).hom =
      β.hom.comp (e.hom.hom.comp (Ideal.Quotient.mk (idealStalk i.ker x))) := by
    change (i.stalkMap z).hom =
      ((CommRingCat.ofHom (Ideal.Quotient.mk (idealStalk i.ker x)) ≫ e.hom) ≫ β).hom
    rw [he]
    rfl
  have heβ := (ConcreteCategory.bijective_of_isIso β).injective.comp
    (ConcreteCategory.bijective_of_isIso e.hom).injective
  have hJ : idealStalk i.ker x = chartIdealStalk I U ⟨x, hz⟩ :=
    (congrArg (fun J : X.IdealSheafData => idealStalk J x) I.ker_subschemeι).trans
      (idealStalk_eq_chart I U ⟨x, hz⟩)
  rw [h, ← hJ]
  ext a
  change β (e.hom (Ideal.Quotient.mk _ a)) = 0 ↔ _
  rw [← map_zero (β.hom.comp e.hom.hom)]
  exact (heβ.eq_iff).trans Ideal.Quotient.eq_zero_iff_mem

set_option backward.isDefEq.respectTransparency false in
theorem reducedClosureIdealOnChart : ReducedClosureIdealOnChart.{u} := by
  intro X U y
  let f := U.2.fromSpec
  let p := U.2.primeIdealOf y
  have hp : f p = y.1 := U.2.fromSpec_primeIdealOf y
  change PrimeSpectrum.vanishingIdeal (f ⁻¹' closure ({y.1} : Set X)) = p.asIdeal
  have hs : f ⁻¹' ({y.1} : Set X) = ({p} : Set (Spec Γ(X, U.1))) := by
    ext q
    exact ⟨fun h => Set.mem_singleton_iff.mpr (f.isOpenEmbedding.injective (h.trans hp.symm)),
      fun h => (congrArg f (Set.mem_singleton_iff.mp h)).trans hp⟩
  have hpre : f ⁻¹' closure ({y.1} : Set X) = closure ({p} : Set (Spec Γ(X, U.1))) :=
    (f.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage f.continuous _).trans
      (congrArg closure hs)
  rw [hpre, PrimeSpectrum.vanishingIdeal_closure, PrimeSpectrum.vanishingIdeal_singleton]

set_option backward.isDefEq.respectTransparency false in
private lemma chartIdealStalk_eq_top (I : X.IdealSheafData) (U : X.affineOpens) (x : U.1)
    (hx : x.1 ∉ Set.range I.subschemeι) : chartIdealStalk I U x = ⊤ := by
  rw [I.range_subschemeι] at hx
  have h : x.1 ∉ X.zeroLocus (U := U.1) (I.ideal U) :=
    fun h => hx ((I.mem_support_iff_of_mem x.2).mpr h)
  rw [X.mem_zeroLocus_iff] at h
  push Not at h
  obtain ⟨a, ha, hax⟩ := h
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha) ((X.mem_basicOpen' a x).mp hax)

set_option backward.isDefEq.respectTransparency false in
private lemma pushforwardStalkSubsingleton (i : Y ⟶ X) [IsClosedImmersion i] (F : Y.Modules)
    (x : X) (hx : x ∉ Set.range i) :
    Subsingleton (ModuleStalk ((Scheme.Modules.pushforward i).obj F) x) := by
  let G := (Scheme.Modules.pushforward i).obj F
  let U : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hU : i ⁻¹ᵁ U = ⊥ := by ext z; simp [U]
  rw [subsingleton_iff_forall_eq 0]
  intro m
  obtain ⟨V, hVU, hxV, a, rfl⟩ := G.presheaf.exists_le_germ_eq m (show x ∈ U from hx)
  have hV : i ⁻¹ᵁ V = ⊥ := bot_unique
    (((Opens.map i.base).monotone hVU).trans hU.le)
  have hzero : Subsingleton Γ(F, i ⁻¹ᵁ V) := by
    rw [hV]
    exact AddCommGrpCat.isZero_iff_subsingleton.1
      ((isZero_zero AddCommGrpCat).of_iso
        ((TopCat.Sheaf.isTerminalOfEmpty (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf Ab Y)).uniqueUpToIso
          (Limits.HasZeroObject.zeroIsTerminal (C := AddCommGrpCat))))
  have ha : a = 0 := hzero.elim _ _
  rw [ha]
  exact map_zero (ConcreteCategory.hom (G.presheaf.germ V x hxV))

set_option backward.isDefEq.respectTransparency false in
private def pushforwardStalkEquiv (i : Y ⟶ X) [IsClosedImmersion i] (F : Y.Modules) (z : Y) :
    letI := (i.stalkMap z).hom.toAlgebra
    letI := Module.compHom (ModuleStalk F z) (i.stalkMap z).hom
    ModuleStalk ((Scheme.Modules.pushforward i).obj F) (i z) ≃ₗ[X.presheaf.stalk (i z)] ModuleStalk F z := by
  letI := Module.compHom (ModuleStalk F z) (i.stalkMap z).hom
  let G := (Scheme.Modules.pushforward i).obj F
  let β : ModuleStalk G (i z) ⟶ ModuleStalk F z :=
    TopCat.Presheaf.stalkPushforward Ab.{u} i.base F.presheaf z
  haveI : IsIso β := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    _ i.isClosedEmbedding.isInducing F.presheaf z
  refine LinearEquiv.ofBijective
    { toFun := β
      map_add' := map_add (ConcreteCategory.hom β)
      map_smul' := ?_ } (ConcreteCategory.bijective_of_isIso β)
  intro r m
  obtain ⟨U, hU, a, rfl⟩ := X.presheaf.exists_germ_eq r
  obtain ⟨V, hVU, hV, s, rfl⟩ := G.presheaf.exists_le_germ_eq m hU
  let b := X.presheaf.map (homOfLE hVU).op a
  have hb : X.presheaf.germ V (i z) hV b = X.presheaf.germ U (i z) hU a :=
    X.presheaf.germ_res_apply (homOfLE hVU) _ hV a
  change β ((X.presheaf.germ U (i z) hU a : X.presheaf.stalk (i z)) •
    (G.presheaf.germ V (i z) hV s : ModuleStalk G (i z))) =
      (i.stalkMap z).hom (X.presheaf.germ U (i z) hU a) • β (G.presheaf.germ V (i z) hV s)
  have hg (c : Γ(G, V)) : β (G.presheaf.germ V (i z) hV c) =
      F.presheaf.germ (i ⁻¹ᵁ V) z hV c := ConcreteCategory.congr_hom
        (TopCat.Presheaf.stalkPushforward_germ Ab.{u} i.base F.presheaf V z hV) c
  have hgG : G.presheaf.germ V (i z) hV (b • s) =
      (X.presheaf.germ V (i z) hV b : X.presheaf.stalk (i z)) •
        (G.presheaf.germ V (i z) hV s : ModuleStalk G (i z)) :=
    PresheafOfModules.germ_smul (R := X.presheaf) G.val _ V hV b s
  rw [← hb, ← hgG, hg, hg]
  rw [i.germ_stalkMap_apply]
  exact PresheafOfModules.germ_smul (R := Y.presheaf) F.val z (i ⁻¹ᵁ V) hV (i.app V b) s

set_option backward.isDefEq.respectTransparency false in
private def unitStalkEquiv (z : Y) :
    ModuleStalk (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) z ≃ₗ[Y.presheaf.stalk z]
      Y.presheaf.stalk z := by
  let F : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let H := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} Ab.{u}
  let D := (OpenNhds.inclusion z).op ⋙ Y.presheaf
  let e : H.obj (Y.presheaf.stalk z) ≅ ModuleStalk F z := preservesColimitIso H D
  let k : ModuleStalk F z →+ Y.presheaf.stalk z := ConcreteCategory.hom e.inv
  have hg (U : Y.Opens) (hz : z ∈ U) (a : Γ(Y, U)) :
      k (F.presheaf.germ U z hz a) = Y.presheaf.germ U z hz a := by
    exact ConcreteCategory.congr_hom (ι_preservesColimitIso_inv H D (op ⟨U, hz⟩)) a
  let l : ModuleStalk F z →ₗ[Y.presheaf.stalk z] Y.presheaf.stalk z :=
    { toFun := k
      map_add' := map_add k
      map_smul' := by
        intro r m
        obtain ⟨U, hU, a, rfl⟩ := Y.presheaf.exists_germ_eq r
        obtain ⟨V, hVU, hV, s, rfl⟩ := F.presheaf.exists_le_germ_eq m hU
        let b : Γ(Y, V) := Y.presheaf.map (homOfLE hVU).op a
        have hb : Y.presheaf.germ V z hV b = Y.presheaf.germ U z hU a :=
          Y.presheaf.germ_res_apply (homOfLE hVU) _ hV a
        change k ((Y.presheaf.germ U z hU a : Y.presheaf.stalk z) •
          (F.presheaf.germ V z hV s : ModuleStalk F z)) =
          (Y.presheaf.germ U z hU a : Y.presheaf.stalk z) * k (F.presheaf.germ V z hV s)
        let bs : Γ(Y, V) := b * (show Γ(Y, V) from s)
        have hgF : F.presheaf.germ V z hV bs =
            (Y.presheaf.germ V z hV b : Y.presheaf.stalk z) •
              (F.presheaf.germ V z hV s : ModuleStalk F z) :=
          PresheafOfModules.germ_smul (R := Y.presheaf) F.val z V hV b s
        rw [← hb, ← hgF, hg, hg]
        exact map_mul (Y.presheaf.germ V z hV).hom b (s : Γ(Y, V)) }
  exact LinearEquiv.ofBijective l (ConcreteCategory.bijective_of_isIso e.inv)

private def quotientStalkAlgEquiv (I : X.IdealSheafData) (z : I.subscheme)
    (U : X.affineOpens) (hz : I.subschemeι z ∈ U.1) :
    letI := (I.subschemeι.stalkMap z).hom.toAlgebra
    ((X.presheaf.stalk (I.subschemeι z)) ⧸ chartIdealStalk I U ⟨I.subschemeι z, hz⟩)
      ≃ₐ[X.presheaf.stalk (I.subschemeι z)] (I.subscheme.presheaf.stalk z) := by
  let i := I.subschemeι
  let f := (i.stalkMap z).hom
  letI := f.toAlgebra
  let e := (Ideal.quotEquivOfEq (closedImmersionStalkKer I z U hz).symm).trans
    (f.quotientKerEquivOfSurjective (i.stalkMap_surjective z))
  exact AlgEquiv.ofRingEquiv (f := e) fun a =>
    RingHom.quotientKerEquivOfSurjective_apply_mk (i.stalkMap_surjective z) a

set_option backward.isDefEq.respectTransparency false in
/-- The pushed structure sheaf stalk is the ambient local ring modulo the germ ideal. -/
def closedSubschemeStalkEquiv (I : X.IdealSheafData) (U : X.affineOpens) (x : U.1) :
    ModuleStalk (closedModule I.subschemeι) x.1 ≃ₗ[X.presheaf.stalk x.1]
      ((X.presheaf.stalk x.1) ⧸ chartIdealStalk I U x) := by
  classical
  let i := I.subschemeι
  by_cases hx : x.1 ∈ Set.range i
  · let z := Classical.choose hx
    have hz := Classical.choose_spec hx
    have hzU : i z ∈ U.1 := hz ▸ x.2
    have hzx : (⟨i z, hzU⟩ : U.1) = x := Subtype.ext hz
    rw [← hzx]
    let R := X.presheaf.stalk (i z)
    let S := I.subscheme.presheaf.stalk z
    let F : I.subscheme.Modules := SheafOfModules.unit I.subscheme.ringCatSheaf
    letI : Algebra R S := (i.stalkMap z).hom.toAlgebra
    letI : Module R (ModuleStalk F z) := Module.compHom (ModuleStalk F z) (algebraMap R S)
    haveI : IsScalarTower R S (ModuleStalk F z) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    exact pushforwardStalkEquiv i F z ≪≫ₗ (unitStalkEquiv z).restrictScalars R ≪≫ₗ
      (quotientStalkAlgEquiv I z U hzU).toLinearEquiv.symm
  · haveI := pushforwardStalkSubsingleton i (SheafOfModules.unit I.subscheme.ringCatSheaf) x.1 hx
    haveI : Subsingleton ((X.presheaf.stalk x.1) ⧸ chartIdealStalk I U x) :=
      Ideal.Quotient.subsingleton_iff.mpr (chartIdealStalk_eq_top I U x hx)
    exact LinearEquiv.ofSubsingleton _ _

theorem closedSubschemeStalkLength : ClosedSubschemeStalkLength.{u} := by
  intro X I U x
  exact ⟨(closedSubschemeStalkEquiv I U x).length_eq,
    pushforwardStalkSubsingleton I.subschemeι _ x.1⟩

set_option backward.isDefEq.respectTransparency false in
theorem closedPullbackStalkQuotient : ClosedPullbackStalkQuotient.{u} := by
  intro X I F _ U t ht x
  let i := I.val.subschemeι
  let G := (Scheme.Modules.pullback i).obj F
  have hmul : chartIdealStalk I.val U x • (⊤ : Submodule (X.presheaf.stalk x.1) (ModuleStalk F x.1)) =
      LinearMap.range (germMul F U x t) := by
    rw [show chartIdealStalk I.val U x = Ideal.span {X.presheaf.germ U.1 x.1 x.2 t} by
      simp only [chartIdealStalk, ht, Ideal.map_span, Set.image_singleton]]
    rw [Submodule.ideal_span_singleton_smul, LinearMap.range_eq_map]
    rfl
  refine ⟨?_, pushforwardStalkSubsingleton i G x.1⟩
  by_cases hx : x.1 ∈ Set.range i
  · obtain ⟨z, hz⟩ := hx
    have hzU : i z ∈ U.1 := hz ▸ x.2
    have hzx : (⟨i z, hzU⟩ : U.1) = x := Subtype.ext hz
    subst x
    let R := X.presheaf.stalk (i z)
    let S := I.val.subscheme.presheaf.stalk z
    let M := ModuleStalk F (i z)
    let J := chartIdealStalk I.val U ⟨i z, hzU⟩
    letI : Algebra R S := (i.stalkMap z).hom.toAlgebra
    letI : Module R (ModuleStalk G z) := Module.compHom (ModuleStalk G z) (algebraMap R S)
    haveI : IsScalarTower R S (ModuleStalk G z) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    obtain ⟨e⟩ := pullbackStalkTensor i F z
    let q := quotientStalkAlgEquiv I.val z U hzU
    exact ⟨pushforwardStalkEquiv i G z ≪≫ₗ e.restrictScalars R ≪≫ₗ
      TensorProduct.congr q.toLinearEquiv.symm (LinearEquiv.refl R M) ≪≫ₗ
      TensorProduct.quotTensorEquivQuotSMul M J ≪≫ₗ Submodule.quotEquivOfEq _ _ hmul⟩
  · haveI := pushforwardStalkSubsingleton i G x.1 hx
    haveI : Subsingleton ((ModuleStalk F x.1) ⧸ LinearMap.range (germMul F U x t)) := by
      rw [Submodule.Quotient.subsingleton_iff, ← hmul, chartIdealStalk_eq_top I.val U x hx,
        Submodule.top_smul]
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

end

end SchemeFoundations.CartierRestrictionStalks
