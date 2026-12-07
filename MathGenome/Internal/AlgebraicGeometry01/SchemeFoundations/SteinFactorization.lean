import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SteinFactorization
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperGeometricConnectedness
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeSpectrum
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperCohomologyFiniteness
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperGeometricConnectedness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.SteinFactorization
open Specs.SchemeFoundations.AssociatedAffineSheaves (structureMap)
open Specs.SchemeFoundations.QuasiCoherentAffineTest
open Specs.SchemeFoundations.RelativeSpectrum
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.SteinFactorization

noncomputable section

open private coherent_of_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private higherDirectImageRestrictIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperCohomologyFiniteness

open private fromAlgebraMap liftToChart_fromAlgebraMap chartOfAlgebra
  sectionEquiv_toSpecΓ liftToChart_ι sectionEquiv sectionEquiv_specMap
  sectionEquiv_chartOfAlgebra liftToChart toAlgebraMap toAlgebraMap_fromAlgebraMap
  toAlgebraMap_injective toAlgebraMap_comp
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeSpectrum

set_option linter.style.haveILetI false

set_option backward.isDefEq.respectTransparency false in
private theorem unitQuasicoherent (X : Scheme.{u}) :
    (SheafOfModules.unit X.ringCatSheaf : X.Modules).IsQuasicoherent := by
  apply (SchemeFoundations.QuasiCoherentAffineTest.module_affine_test X _).2.mpr
  intro U hU
  let e := tildeSelf (R := Γ(X, U)) ≪≫ (Scheme.Modules.restrictUnitIso hU.fromSpec).symm
  exact isIso_fromTildeΓ_iff.mpr ⟨_, ⟨e⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem directImageQuasicoherent {X S : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] : IsQCAlgebra (directImageAlgebra f) := by
  let F : X.Modules := SheafOfModules.unit X.ringCatSheaf
  change ((Scheme.Modules.pushforward f).obj F).IsQuasicoherent
  apply (SchemeFoundations.QuasiCoherentAffineTest.module_affine_test S _).2.mpr
  intro U hU
  let g := f ∣_ U ≫ hU.isoSpec.hom
  let F' := F.restrict (f ⁻¹ᵁ U).ι
  letI : IsProper g := inferInstanceAs (IsProper (f ∣_ U ≫ hU.isoSpec.hom))
  letI : CompactSpace (f ⁻¹ᵁ U).toScheme := QuasiCompact.compactSpace_of_compactSpace g
  letI : F.IsQuasicoherent := unitQuasicoherent X
  obtain ⟨e⟩ := SchemeFoundations.SeparatedCohomologyLocalization.associatedHigherDirectImage
    g F' inferInstance 0
  let r := (higherDirectImageRestrictIso f hU 0).app F
  let R := Scheme.Modules.restrictFunctor hU.fromSpec
  let d := (Scheme.Modules.pushforward f).rightDerivedZeroIsoSelf.app F
  exact isIso_fromTildeΓ_iff.mpr ⟨_, ⟨e ≪≫ r.symm ≪≫ R.mapIso d⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem finiteSections {X S : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] [IsLocallyNoetherian S] (U : S.Opens) (hU : IsAffineOpen U) :
    (f.app U).hom.Finite := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let F : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have h := SchemeFoundations.ProperCohomologyFiniteness.coherentHigherDirectImage f F
    (SchemeFoundations.CoherentModules.coherent_structure_sheaf X) 0
  have e := (Scheme.Modules.pushforward f).rightDerivedZeroIsoSelf.app F
  have h' := coherent_of_iso e h
  exact ((SchemeFoundations.CoherentModules.coherent_iff_finite_affine_sections S _).mp h'
    U hU).2

set_option backward.isDefEq.respectTransparency false in
private theorem canonicalCharts {X S : Scheme.{u}} (f : X ⟶ S) {P : Over S}
    (G : Gluing (directImageAlgebra f) P) (U : S.affineOpens) :
    (f ⁻¹ᵁ U.1).ι ≫ (fromAlgebraMap G (𝟙 (directImageAlgebra f))).left =
      (f ⁻¹ᵁ U.1).toSpecΓ ≫ G.ι.app U := by
  refine (liftToChart_ι G (fromAlgebraMap G (𝟙 (directImageAlgebra f))) U).symm.trans ?_
  refine congrArg (fun k => k ≫ G.ι.app U)
    ((liftToChart_fromAlgebraMap G (𝟙 (directImageAlgebra f)) U).trans ?_)
  apply (sectionEquiv (f ⁻¹ᵁ U.1) Γ(X, f ⁻¹ᵁ U.1)).injective
  rw [sectionEquiv_toSpecΓ]
  exact Equiv.apply_symm_apply _ _

set_option backward.isDefEq.respectTransparency false in
private def chartIso {S : Scheme.{u}} {B : AlgebraSheaf S} {P : Over S}
    (G : Gluing B P) (U : S.affineOpens) :
    (chartDiagram B).obj U ≅ (P.hom ⁻¹ᵁ U.1).toScheme :=
  (G.isPullback U).isoIsPullback _ _ (isPullback_morphismRestrict P.hom U.1)

@[reassoc (attr := simp)]
private theorem chartIso_hom_ι {S : Scheme.{u}} {B : AlgebraSheaf S} {P : Over S}
    (G : Gluing B P) (U : S.affineOpens) :
    (chartIso G U).hom ≫ (P.hom ⁻¹ᵁ U.1).ι = G.ι.app U :=
  (G.isPullback U).isoIsPullback_hom_snd _ _ (isPullback_morphismRestrict P.hom U.1)

set_option backward.isDefEq.respectTransparency false in
private theorem chartAffine {X S : Scheme.{u}} {f : X ⟶ S} {P : Over S}
    (G : Gluing (directImageAlgebra f) P) (U : S.affineOpens) :
    IsAffineOpen (P.hom ⁻¹ᵁ U.1) := by
  change IsAffine (P.hom ⁻¹ᵁ U.1).toScheme
  letI : IsAffine ((chartDiagram (directImageAlgebra f)).obj U) :=
    inferInstanceAs (IsAffine (Spec Γ(X, f ⁻¹ᵁ U.1)))
  exact .of_isIso (chartIso G U).inv

set_option backward.isDefEq.respectTransparency false in
private theorem finiteProjection {X S : Scheme.{u}} {f : X ⟶ S} [IsProper f]
    [IsLocallyNoetherian S] {P : Over S} (G : Gluing (directImageAlgebra f) P) :
    IsFinite P.hom := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsFinite) _
    (iSup_affineOpens_eq_top S)]
  intro U
  let e := chartIso G U
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsFinite e.hom,
    ← MorphismProperty.cancel_right_of_respectsIso @IsFinite _ U.2.isoSpec.hom]
  have h := (G.isPullback U).isoIsPullback_hom_fst _ _
    (isPullback_morphismRestrict P.hom U.1)
  change e.hom ≫ P.hom ∣_ U.1 = _ at h
  have hmap : (e.hom ≫ P.hom ∣_ U.1) ≫ U.2.isoSpec.hom = Spec.map (f.app U.1) := by
    refine (congrArg (fun j => j ≫ U.2.isoSpec.hom) h).trans ?_
    change (Spec.map (f.app U.1) ≫ U.2.isoSpec.inv) ≫ U.2.isoSpec.hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact hmap.symm ▸ (IsFinite.SpecMap_iff (f.app U.1)).mpr (finiteSections f U.1 U.2)

set_option backward.isDefEq.respectTransparency false in
private theorem chartAppIso {X S : Scheme.{u}} {f : X ⟶ S} {P : Over S}
    (G : Gluing (directImageAlgebra f) P) (p : Over.mk f ⟶ P)
    (U : S.affineOpens)
    (hchart : (f ⁻¹ᵁ U.1).ι ≫ p.left = (f ⁻¹ᵁ U.1).toSpecΓ ≫ G.ι.app U) :
    IsIso (p.left.app (P.hom ⁻¹ᵁ U.1)) := by
  let V := P.hom ⁻¹ᵁ U.1
  let W := f ⁻¹ᵁ U.1
  have hWV : W = p.left ⁻¹ᵁ V := by
    change f ⁻¹ᵁ U.1 = p.left ⁻¹ᵁ P.hom ⁻¹ᵁ U.1
    rw [← Scheme.Hom.comp_preimage]
    exact congrArg (fun k : X ⟶ S => k ⁻¹ᵁ U.1) (Over.w p).symm
  let d := p.left.resLE V W hWV.le
  have hd : d = W.toSpecΓ ≫ (chartIso G U).hom := by
    rw [← cancel_mono V.ι]
    rw [Scheme.Hom.resLE_comp_ι, Category.assoc, chartIso_hom_ι]
    exact hchart
  have htop : IsIso d.appTop := by
    rw [hd, Scheme.Hom.comp_appTop]
    haveI : IsIso W.toSpecΓ.appTop := by
      rw [Scheme.Opens.toSpecΓ_appTop]
      infer_instance
    infer_instance
  have hadd := Scheme.Hom.resLE_app_top p.left hWV.le
  change d.appTop = _ at hadd
  haveI : IsIso (V.topIso.hom ≫ p.left.appLE V W hWV.le ≫ W.topIso.inv) := hadd ▸ htop
  haveI : IsIso (p.left.appLE V W hWV.le ≫ W.topIso.inv) :=
    IsIso.of_isIso_comp_left V.topIso.hom _
  have hi : IsIso (p.left.appLE V W hWV.le) :=
    IsIso.of_isIso_comp_right _ W.topIso.inv
  have hcomp : p.left.app V ≫ X.presheaf.map (eqToHom hWV).op =
      p.left.appLE V W hWV.le := rfl
  haveI : IsIso (p.left.app V ≫ X.presheaf.map (eqToHom hWV).op) := hcomp.symm ▸ hi
  exact IsIso.of_isIso_comp_right _ (X.presheaf.map (eqToHom hWV).op)

set_option backward.isDefEq.respectTransparency false in
/-- The unit on a principal open is the localization of the unit on its affine chart. -/
private theorem isIsoOnPrincipalOpen {X Y : Scheme.{u}} (p : X ⟶ Y)
    [QuasiCompact p] [QuasiSeparated p] {V : Y.Opens} (hV : IsAffineOpen V)
    [IsIso (p.app V)] (r : Γ(Y, V)) : IsIso (p.app (Y.basicOpen r)) := by
  let W := X.basicOpen (p.app V r)
  let e := Scheme.preimage_basicOpen p r
  letI := hV.isLocalization_basicOpen r
  letI := isLocalization_basicOpen_of_qcqs (p.isCompact_preimage hV.isCompact)
    (p.isQuasiSeparated_preimage hV.isQuasiSeparated) (p.app V r)
  haveI : IsLocalization ((Submonoid.powers r).map (p.app V).hom) Γ(X, W) := by
    simpa only [Submonoid.map_powers] using
      (inferInstance : IsLocalization.Away (p.app V r) Γ(X, W))
  have h := CommRingCat.isPushout_of_isLocalization (p.app V).hom
    (p.appLE (Y.basicOpen r) W e.ge).hom (by
      change CommRingCat.Hom.hom
        (Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op ≫ p.appLE _ _ _) =
        CommRingCat.Hom.hom (p.app V ≫ X.presheaf.map (homOfLE (X.basicOpen_le _)).op)
      rw [p.map_appLE, Scheme.Hom.appLE]) (Submonoid.powers r)
  have hi : IsIso (p.appLE (Y.basicOpen r) W e.ge) :=
    h.isIso_inr_of_isIso (show IsIso (CommRingCat.ofHom (p.app V).hom) from ‹IsIso (p.app V)›)
  have hEq : p.app (Y.basicOpen r) ≫ X.presheaf.map (eqToHom e.symm).op =
      p.appLE (Y.basicOpen r) W e.ge := rfl
  haveI : IsIso (p.app (Y.basicOpen r) ≫ X.presheaf.map (eqToHom e.symm).op) := hEq.symm ▸ hi
  exact IsIso.of_isIso_comp_right _ (X.presheaf.map (eqToHom e.symm).op)

set_option backward.isDefEq.respectTransparency false in
private theorem unitIsoOfCharts {X S : Scheme.{u}} {f : X ⟶ S} {P : Over S}
    (G : Gluing (directImageAlgebra f) P) (p : Over.mk f ⟶ P)
    [QuasiCompact p.left] [QuasiSeparated p.left]
    (hp : ∀ U : S.affineOpens,
      (f ⁻¹ᵁ U.1).ι ≫ p.left = (f ⁻¹ᵁ U.1).toSpecΓ ≫ G.ι.app U) :
    IsIso (structureMap p.left) := by
  let B (i : Σ U : S.affineOpens, Γ(P.left, P.hom ⁻¹ᵁ U.1)) : P.left.Opens :=
    P.left.basicOpen i.2
  apply TopCat.Sheaf.isIso_iff_isIso_basis (B := B)
  · apply Opens.isBasis_iff_nbhd.mpr
    intro V x hx
    obtain ⟨U, hU, hmem, _⟩ :=
      Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
        (show P.hom x ∈ (⊤ : S.Opens) from trivial)
    obtain ⟨r, hle, hr⟩ := (chartAffine G ⟨U, hU⟩).exists_basicOpen_le
      ⟨x, hx⟩ (show x ∈ P.hom ⁻¹ᵁ U from hmem)
    exact ⟨_, ⟨⟨⟨U, hU⟩, r⟩, rfl⟩, hr, hle⟩
  · intro ⟨U, r⟩
    change IsIso (p.left.app (P.left.basicOpen r))
    letI := chartAppIso G p U (hp U)
    exact isIsoOnPrincipalOpen p.left (chartAffine G U) r

private theorem existsFiniteCanonical {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    [IsLocallyNoetherian S] :
    ∃ (P : Over S) (p : Over.mk f ⟶ P),
      IsCanonical f p ∧ IsFinite P.hom ∧ IsProper p.left ∧ IsIso (structureMap p.left) := by
  let h := directImageQuasicoherent f
  obtain ⟨G⟩ := SchemeFoundations.RelativeSpectrum.relativeSpectrum_gluing S
    ⟨directImageAlgebra f, h⟩
  let p := fromAlgebraMap G (𝟙 (directImageAlgebra f))
  haveI := finiteProjection G
  haveI : IsProper (p.left ≫ (relativeSpectrum S ⟨directImageAlgebra f, h⟩).hom) :=
    (Over.w p).symm ▸ (show IsProper (Over.mk f).hom from ‹IsProper f›)
  haveI := IsProper.of_comp p.left (relativeSpectrum S ⟨directImageAlgebra f, h⟩).hom
  refine ⟨_, p, ⟨h, Iso.refl _, G, fun U => ?_⟩,
    inferInstance, inferInstance, unitIsoOfCharts G p (canonicalCharts f G)⟩
  exact (canonicalCharts f G U).trans
    (congrArg (fun k => (f ⁻¹ᵁ U.1).toSpecΓ ≫ k) (Category.comp_id (G.ι.app U)).symm)
set_option backward.isDefEq.respectTransparency false in
private theorem isIsoTestAlgebraMap {X S : Scheme.{u}} {f : X ⟶ S} {P : Over S}
    (p : Over.mk f ⟶ P) [IsIso (structureMap p.left)] :
    IsIso (testAlgebraMap p) := by
  let F := Under.forget S.sheaf ⋙ TopCat.Sheaf.forget CommRingCat S.toTopCat
  haveI : IsIso (F.map (testAlgebraMap p)) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro U
    let V := P.hom ⁻¹ᵁ U.unop
    have hx : f ⁻¹ᵁ U.unop = p.left ⁻¹ᵁ V := by
      change f ⁻¹ᵁ U.unop = p.left ⁻¹ᵁ P.hom ⁻¹ᵁ U.unop
      rw [← Scheme.Hom.comp_preimage, Over.w p]
      rfl
    change IsIso (p.left.appLE V (f ⁻¹ᵁ U.unop) hx.le)
    have hh := (TopCat.Sheaf.forget CommRingCat P.left.toTopCat).map_isIso (structureMap p.left)
    letI : IsIso (p.left.app V) := (NatTrans.isIso_iff_isIso_app _).mp hh (op V)
    change IsIso (p.left.app V ≫ (Over.mk f).left.presheaf.map (eqToHom hx).op)
    infer_instance
  exact isIso_of_reflects_iso _ F

set_option backward.isDefEq.respectTransparency false in
private theorem fromAlgebraMapIso {S : Scheme.{u}} {B : AlgebraSheaf S} {P Q : Over S}
    (G : Gluing B P) [IsAffineHom Q.hom] (a : B ⟶ testAlgebra Q) [IsIso a] :
    IsIso (fromAlgebraMap G a) := by
  let q := fromAlgebraMap G a
  let forgetAlg := Under.forget S.sheaf ⋙ TopCat.Sheaf.forget CommRingCat S.toTopCat
  have h := forgetAlg.map_isIso a
  suffices IsIso q.left by
    haveI : IsIso ((Over.forget S).map q) := this
    exact isIso_of_reflects_iso q (Over.forget S)
  apply IsZariskiLocalAtTarget.of_iSup_eq_top
    (P := MorphismProperty.isomorphisms Scheme)
    (fun U : S.affineOpens => P.hom ⁻¹ᵁ U.1)
    (IsOpenCover.comap (iSup_affineOpens_eq_top S) P.hom.base.hom)
  intro U
  let W := P.hom ⁻¹ᵁ U.1
  let V := Q.hom ⁻¹ᵁ U.1
  let e : (chartDiagram B).obj U ≅ W.toScheme := chartIso G U
  have he : e.hom ≫ W.ι = G.ι.app U := chartIso_hom_ι G U
  have hV : IsAffineOpen V := U.2.preimage Q.hom
  let j := liftToChart G q U
  have hj : j = V.toSpecΓ ≫ Spec.map (a.right.hom.app (op U.1)) := by
    apply (sectionEquiv V _).injective
    rw [sectionEquiv_specMap, sectionEquiv_toSpecΓ, Category.comp_id]
    have h' := liftToChart_fromAlgebraMap G a U
    change j = chartOfAlgebra a U at h'
    rw [h']
    exact sectionEquiv_chartOfAlgebra a U
  haveI : IsIso j := by
    rw [hj]
    letI : IsIso V.toSpecΓ := inferInstanceAs (IsIso hV.isoSpec.hom)
    letI : IsIso (a.right.hom.app (op U.1)) := (NatTrans.isIso_iff_isIso_app _).mp h _
    infer_instance
  have hv : V = q.left ⁻¹ᵁ W := by
    change Q.hom ⁻¹ᵁ U.1 = q.left ⁻¹ᵁ P.hom ⁻¹ᵁ U.1
    rw [← Scheme.Hom.comp_preimage, Over.w q]
  have hr : q.left ∣_ W = (Q.left.isoOfEq hv).inv ≫ j ≫ e.hom := by
    rw [← cancel_mono W.ι, morphismRestrict_ι, Category.assoc, Category.assoc, he]
    rw [show j ≫ G.ι.app U = V.ι ≫ q.left from liftToChart_ι G q U,
      Scheme.isoOfEq_inv_ι_assoc]
  change IsIso (q.left ∣_ W)
  rw [hr]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem canonicalOfUnit {X S : Scheme.{u}} {f : X ⟶ S} {P : Over S}
    (p : Over.mk f ⟶ P) [IsAffineHom P.hom] [IsIso (structureMap p.left)]
    (h : IsQCAlgebra (directImageAlgebra f))
    (glues : relativeSpectrum_gluing.{u}) : IsCanonical f p := by
  obtain ⟨G⟩ := glues S ⟨directImageAlgebra f, h⟩
  letI := isIsoTestAlgebraMap p
  let q := fromAlgebraMap G (inv (testAlgebraMap p))
  haveI : IsIso q := fromAlgebraMapIso G _
  have hpq : p ≫ q = fromAlgebraMap G (𝟙 (directImageAlgebra f)) := by
    apply toAlgebraMap_injective G
    rw [toAlgebraMap_comp, toAlgebraMap_fromAlgebraMap]
    rw [toAlgebraMap_fromAlgebraMap, IsIso.inv_hom_id]
  refine ⟨h, (asIso q).symm, G, fun U => ?_⟩
  have eq := canonicalCharts f G U
  rw [← hpq] at eq
  have hq : (asIso q).inv.left ≫ q.left = 𝟙 _ :=
    congrArg Over.Hom.left (asIso q).inv_hom_id
  apply (cancel_mono q.left).mp
  have heq : ((f ⁻¹ᵁ U.1).ι ≫ p.left) ≫ q.left =
      (f ⁻¹ᵁ U.1).toSpecΓ ≫ G.ι.app U := by
    simpa only [Over.comp_left, Category.assoc] using eq
  refine heq.trans ?_
  change _ = (((f ⁻¹ᵁ U.1).toSpecΓ ≫ G.ι.app U) ≫ (asIso q).inv.left) ≫ q.left
  rw [Category.assoc, hq]
  exact (Category.comp_id _).symm

section FlatBaseChange

open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange
open AdvancedHomologicalAlgebra.CechToCohomology (homologyπ_mapHomologyIso)
open HomologicalComplex

set_option backward.isDefEq.respectTransparency false in
/-- The cochain comparison in degree zero induces the actual map on sections. -/
private theorem degreeZeroSections {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) {X : SchemeOverRing A} {Y : SchemeOverRing B}
    (a : Y.left ⟶ X.left) (h : a ≫ X.hom = Y.hom ≫ Spec.map (CommRingCat.ofHom φ))
    {F : X.left.Modules} {G : Y.left.Modules}
    (α : F ⟶ (Scheme.Modules.pushforward a).obj G)
    (m : (cohomology X 0).obj F ⟶
      (ModuleCat.restrictScalars.{u} φ).obj ((cohomology Y 0).obj G))
    (hm : IsCohomologyMap φ a h α 0 m) :
    (sectionsFunctor X).toRightDerivedZero.app F ≫ m =
      (sectionsFunctor X).map α ≫ (pushforwardSectionsIso φ a h).hom.app G ≫
        (ModuleCat.restrictScalars.{u} φ).map ((sectionsFunctor Y).toRightDerivedZero.app G) := by
  let I := injectiveResolution F
  let J := injectiveResolution G
  obtain ⟨l, hl⟩ := (hm I J).1
  let E := sectionsFunctor X
  let H := sectionsFunctor Y
  let R := ModuleCat.restrictScalars.{u} φ
  let K := (E.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let L := (H.mapHomologicalComplex (.up ℕ)).obj J.cocomplex
  let L' := (R.mapHomologicalComplex (.up ℕ)).obj L
  let v := sectionsComplexPullback φ a h l
  let s := pushforwardSectionsIso φ a h
  let c := E.map α ≫ s.hom.app G
  have hz : K.homologyπ 0 = (CochainComplex.isoHomologyπ₀ K).hom := rfl
  have hR : L'.homologyπ 0 ≫ (restrictCohomologyIso φ L 0).inv =
      ((L.sc 0).mapCyclesIso R).hom ≫ R.map (L.homologyπ 0) :=
    homologyπ_mapHomologyIso (L.sc 0) R
  have hc : I.toRightDerivedZero' E ≫ cyclesMap v 0 ≫ ((L.sc 0).mapCyclesIso R).hom =
      c ≫ R.map (J.toRightDerivedZero' H) := by
    apply (cancel_mono (R.map (L.iCycles 0))).mp
    simp only [Category.assoc, show L.iCycles 0 = (L.sc 0).iCycles from rfl,
      ShortComplex.mapCyclesIso_hom_iCycles, ← show L'.iCycles 0 = ((L.sc 0).map R).iCycles from rfl,
      ← Functor.map_comp]
    rw [cyclesMap_i, InjectiveResolution.toRightDerivedZero'_comp_iCycles_assoc]
    rw [show J.toRightDerivedZero' H ≫ (L.sc 0).iCycles = H.map (J.ι.f 0) from
      J.toRightDerivedZero'_comp_iCycles H]
    change E.map (I.ι.f 0) ≫
      E.map (l.f 0) ≫ s.hom.app (J.cocomplex.X 0) =
        (E.map α ≫ s.hom.app G) ≫ R.map (H.map (J.ι.f 0))
    rw [← E.map_comp_assoc, hl, E.map_comp, Category.assoc, Category.assoc]
    exact congrArg (fun t => E.map α ≫ t) (s.hom.naturality (J.ι.f 0))
  rw [(hm I J).2 l hl, I.toRightDerivedZero_eq E, J.toRightDerivedZero_eq H]
  change (I.toRightDerivedZero' E ≫ (CochainComplex.isoHomologyπ₀ K).hom ≫
      (I.isoRightDerivedObj E 0).inv) ≫ (I.isoRightDerivedObj E 0).hom ≫
      homologyMap v 0 ≫ (restrictCohomologyIso φ L 0).inv ≫ R.map (J.isoRightDerivedObj H 0).inv =
    E.map α ≫ s.hom.app G ≫
      R.map (J.toRightDerivedZero' H ≫ (CochainComplex.isoHomologyπ₀ L).hom ≫ (J.isoRightDerivedObj H 0).inv)
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp, ← hz]
  rw [homologyπ_naturality_assoc, reassoc_of% hR]
  have hzL : L.homologyπ 0 = (CochainComplex.isoHomologyπ₀ L).hom := rfl
  simpa only [c, Category.assoc, ← hzL] using
    congrArg (fun t => t ≫ R.map (L.homologyπ 0) ≫ R.map (J.isoRightDerivedObj H 0).inv) hc

open scoped TensorProduct ChangeOfRings

private abbrev structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackStructureIso {X Y : Scheme.{u}} (a : X ⟶ Y) :
    IsIso (SheafOfModules.pullbackObjUnitToUnit a.toRingCatSheafHom) := by
  haveI : PreservesLimit (Functor.empty.{0} Y.Opens) (Opens.map a.base) := by
    apply preservesTerminal_of_iso
    let e := (terminalIsTerminal : IsTerminal (⊤_ Y.Opens)).uniqueUpToIso isTerminalTop
    exact (Opens.map a.base).mapIso e ≪≫
      (isTerminalTop : IsTerminal (⊤ : X.Opens)).uniqueUpToIso terminalIsTerminal
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private def affineStructureSections {A : Type u} [CommRing A] (X : SchemeOverRing A) :
    ModuleCat.of A A ⟶ (sectionsFunctor X).obj (structureModule X.left) := by
  let M := (sectionsFunctor X).obj (structureModule X.left)
  exact ModuleCat.ofHom (R := A) (X := A) (Y := M)
    { toFun := groundRingHom X
      map_add' := map_add _
      map_smul' := fun r s => by
        change groundRingHom X (r * s) = groundRingHom X r * groundRingHom X s
        exact map_mul _ _ _ }

set_option backward.isDefEq.respectTransparency false in
private theorem flatPreservesTopIso {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (X : SchemeOverRing A)
    (H : CohomologyBaseChange φ X (structureModule X.left))
    (hX : Function.Bijective (groundRingHom X)) :
    Function.Bijective (groundRingHom ((changeBase φ).obj X)) := by
  let F := structureModule X.left
  let Y := (changeBase φ).obj X
  let a := fibreProjection φ X
  let G := structureModule Y.left
  let N := fibreSheaf φ X F
  let P := Scheme.Modules.pushforward a
  let E := ModuleCat.extendScalars.{u,u,u} φ
  let R := ModuleCat.restrictScalars.{u} φ
  let adj := ModuleCat.extendRestrictScalarsAdj φ
  let v : N ⟶ G := SheafOfModules.pullbackObjUnitToUnit a.toRingCatSheafHom
  haveI : IsIso v := pullbackStructureIso a
  let α : F ⟶ P.obj N := fibreCoefficientMap φ X F
  have ha : α ≫ P.map v = SheafOfModules.unitToPushforwardObjUnit a.toRingCatSheafHom := by
    exact ((Scheme.Modules.pullbackPushforwardAdjunction a).homEquiv_unit F G v).symm.trans
      (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _)
  obtain ⟨e, he⟩ := H 0
  let e' := E.mapIso ((cohomologyZero X).symm.app F) ≪≫ e ≪≫
    (cohomologyZero Y).app N ≪≫ (sectionsFunctor Y).mapIso (asIso v)
  let s := pushforwardSectionsIso φ a (fibreProjection_over φ X)
  have he' : adj.homEquiv _ _ e'.hom =
      (sectionsFunctor X).map (α ≫ P.map v) ≫ s.hom.app G := by
    dsimp only [e', Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
    rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right, R.map_comp]
    have hn := degreeZeroSections φ a (fibreProjection_over φ X) α
      (adj.homEquiv _ _ e.hom) he
    change (cohomologyZero X).inv.app F ≫ adj.homEquiv _ _ e.hom =
      (sectionsFunctor X).map α ≫ s.hom.app N ≫ R.map ((cohomologyZero Y).inv.app N) at hn
    rw [← Category.assoc]
    change ((cohomologyZero X).inv.app F ≫ adj.homEquiv _ _ e.hom) ≫
      R.map ((cohomologyZero Y).hom.app N) ≫ R.map ((sectionsFunctor Y).map v) = _
    rw [hn]
    have hr : R.map ((cohomologyZero Y).inv.app N) ≫
        R.map ((cohomologyZero Y).hom.app N) = 𝟙 _ := by
      rw [← R.map_comp, Iso.inv_hom_id_app, R.map_id]
    have hv : (sectionsFunctor X).map (P.map v) ≫ s.hom.app G =
        s.hom.app N ≫ R.map ((sectionsFunctor Y).map v) := s.hom.naturality v
    simp only [Category.assoc, reassoc_of% hr, Functor.map_comp, hv]
  have hev (x : Γ(X.left, ⊤)) : e'.hom ((1 : B) ⊗ₜ[A, φ] x) = a.appTop x := by
    have hv := congrArg (fun m => m x) he'
    rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply, ha] at hv
    exact hv
  let c := affineStructureSections X
  haveI : IsIso c := (ConcreteCategory.isIso_iff_bijective c).mpr hX
  let : Algebra A B := φ.toAlgebra
  let j := (TensorProduct.rid A B).symm
  have hb := (ConcreteCategory.isIso_iff_bijective (E.map c ≫ e'.hom)).mp inferInstance
  suffices heq : ∀ b : B, groundRingHom Y b = (E.map c ≫ e'.hom) (j b) by
    have hfun : (groundRingHom Y : B → Γ(Y.left, ⊤)) =
        (fun b : B => (E.map c ≫ e'.hom) (j b)) := funext heq
    change Function.Bijective (groundRingHom Y : B → Γ(Y.left, ⊤))
    rw [hfun]
    exact hb.comp j.bijective
  intro b
  have h1 : e'.hom ((1 : B) ⊗ₜ[A,φ] (1 : Γ(X.left, ⊤))) = (1 : Γ(Y.left, ⊤)) := by
    rw [hev, map_one]
  have h2 : e'.hom (b ⊗ₜ[A,φ] (1 : Γ(X.left, ⊤))) =
      groundRingHom Y b := by
    have hs := e'.hom.hom.map_smul b ((1 : B) ⊗ₜ[A,φ] (1 : Γ(X.left, ⊤)))
    change e'.hom ((b * 1) ⊗ₜ[A,φ] (1 : Γ(X.left, ⊤))) =
      groundRingHom Y b * (show Γ(Y.left, ⊤) from
        e'.hom ((1 : B) ⊗ₜ[A,φ] (1 : Γ(X.left, ⊤)))) at hs
    simpa only [h1, mul_one] using hs
  change groundRingHom Y b = e'.hom (b ⊗ₜ[A,φ] (groundRingHom X 1))
  simpa only [map_one] using h2.symm

set_option backward.isDefEq.respectTransparency false in
private theorem flatPreservesAppTop {X Y S T : Scheme.{u}} {a : Y ⟶ X} {b : Y ⟶ T}
    {f : X ⟶ S} {g : T ⟶ S} (H : IsPullback a b f g)
    [IsAffine S] [IsAffine T] [Flat g] [IsProper f] [IsIso f.appTop]
    (hq : (structureModule X).IsQuasicoherent)
    (baseChange : Specs.SchemeFoundations.SeparatedCohomologyLocalization.flatBaseChangeType.{u}) :
    IsIso b.appTop := by
  let A := Γ(S, ⊤)
  let B := Γ(T, ⊤)
  let φ : A →+* B := g.appTop.hom
  let X₀ : SchemeOverRing A := Over.mk (f ≫ S.isoSpec.hom)
  let Y₀ := (changeBase φ).obj X₀
  have hg : g ≫ S.isoSpec.hom = T.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) :=
    Scheme.toSpecΓ_naturality g
  haveI : Flat (g ≫ S.isoSpec.hom) := inferInstance
  haveI : Flat (T.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ)) := hg ▸ inferInstance
  have hφ : φ.Flat := Flat.SpecMap_iff.mp ((MorphismProperty.cancel_left_of_respectsIso @Flat T.isoSpec.hom _).mp
    (show Flat (T.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ)) from inferInstance))
  have K : IsPullback a (b ≫ T.isoSpec.hom) X₀.hom (Spec.map (CommRingCat.ofHom φ)) :=
    H.of_iso (Iso.refl _) (Iso.refl _) T.isoSpec S.isoSpec (by simp)
      (by simp) (by simp [X₀]) hg
  haveI : IsProper X₀.hom := inferInstanceAs (IsProper (f ≫ S.isoSpec.hom))
  haveI : CompactSpace X₀.left := QuasiCompact.compactSpace_of_compactSpace X₀.hom
  have hX : Function.Bijective (groundRingHom X₀) := by
    apply (ConcreteCategory.isIso_iff_bijective
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ X₀.hom.appTop)).mp
    haveI : IsIso X₀.hom.appTop := by
      change IsIso (f ≫ S.isoSpec.hom).appTop
      rw [Scheme.Hom.comp_appTop]
      infer_instance
    infer_instance
  have hY := flatPreservesTopIso φ X₀ (baseChange φ hφ X₀ _ hq) hX
  haveI : IsIso ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ Y₀.hom.appTop) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hY
  haveI : IsIso Y₀.hom.appTop := IsIso.of_isIso_comp_left
    (Scheme.ΓSpecIso (CommRingCat.of B)).inv _
  let e : Y ≅ Y₀.left := K.isoPullback
  have he : e.hom ≫ Y₀.hom = b ≫ T.isoSpec.hom := K.isoPullback_hom_snd
  have he' : T.isoSpec.hom.appTop ≫ b.appTop = Y₀.hom.appTop ≫ e.hom.appTop := by
    simpa only [Scheme.Hom.comp_appTop] using (congrArg Scheme.Hom.appTop he).symm
  exact IsIso.of_isIso_fac_left he'

private theorem isIsoAppOfStructureMap {X S : Scheme.{u}} (f : X ⟶ S)
    [IsIso (structureMap f)] (U : S.Opens) : IsIso (f.app U) := by
  have h := (TopCat.Sheaf.forget CommRingCat S.toTopCat).map_isIso (structureMap f)
  exact (NatTrans.isIso_iff_isIso_app _).mp h (op U)

set_option backward.isDefEq.respectTransparency false in
private theorem flatPreservesStructureMap {X Y S T : Scheme.{u}} {a : Y ⟶ X} {b : Y ⟶ T}
    {f : X ⟶ S} {g : T ⟶ S} (H : IsPullback a b f g)
    [Flat g] [IsProper f] [IsIso (structureMap f)]
    (hq : ∀ Z : Scheme.{u}, (structureModule Z).IsQuasicoherent)
    (baseChange : Specs.SchemeFoundations.SeparatedCohomologyLocalization.flatBaseChangeType.{u}) :
    IsIso (structureMap b) := by
  let I := { V : T.affineOpens // ∃ U : S.affineOpens, V.1 ≤ g ⁻¹ᵁ U.1 }
  let B (i : I) : T.Opens := i.1.1
  apply TopCat.Sheaf.isIso_iff_isIso_basis (B := B)
  · apply Opens.isBasis_iff_nbhd.mpr
    intro W y hy
    obtain ⟨U, hU, hyU, _⟩ := Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
      (show g y ∈ (⊤ : S.Opens) from trivial)
    obtain ⟨V, hV, hyv, hle⟩ := Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
      (show y ∈ W ⊓ g ⁻¹ᵁ U from ⟨hy, hyU⟩)
    exact ⟨V, ⟨⟨⟨V, hV⟩, ⟨⟨U, hU⟩, hle.trans inf_le_right⟩⟩, rfl⟩, hyv,
      hle.trans inf_le_left⟩
  · rintro ⟨⟨V, hV⟩, ⟨⟨U, hU⟩, hVU⟩⟩
    change IsIso (b.app V)
    have hpre : b ⁻¹ᵁ V ≤ a ⁻¹ᵁ f ⁻¹ᵁ U := by
      rw [← Scheme.Hom.comp_preimage, H.w, Scheme.Hom.comp_preimage]
      exact b.preimage_mono hVU
    have K := Scheme.Hom.isPullback_resLE H hVU
      (le_rfl : f ⁻¹ᵁ U ≤ f ⁻¹ᵁ U) (inf_eq_right.mpr hpre).symm
    simp only [Scheme.Hom.resLE_eq_morphismRestrict] at K
    letI : IsAffine U.toScheme := hU
    letI : IsAffine V.toScheme := hV
    letI : IsIso (f.app U) := isIsoAppOfStructureMap f U
    letI : IsIso (f ∣_ U).appTop := by
      rw [← Scheme.Hom.resLE_eq_morphismRestrict]
      exact ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
        (arrowResLEAppIso f U (f ⁻¹ᵁ U) le_rfl)).mpr
        (by simpa only [Scheme.Hom.appLE_eq_app] using ‹IsIso (f.app U)›)
    have hi := flatPreservesAppTop K (hq _) baseChange
    rw [← Scheme.Hom.appLE_eq_app b]
    apply ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
      (arrowResLEAppIso b V (b ⁻¹ᵁ V) le_rfl)).mp
    simpa only [Scheme.Hom.resLE_eq_morphismRestrict] using hi

end FlatBaseChange

set_option backward.isDefEq.respectTransparency false in
/-- Pull back both legs of the factorization and identify the middle scheme by its unit. -/
private theorem canonicalFlatBaseChange {X S T : Scheme.{u}} {f : X ⟶ S}
    {P : Over S} (p : Over.mk f ⟶ P) [IsAffineHom P.hom] [IsProper p.left]
    [IsIso (structureMap p.left)] [IsProper f] (g : T ⟶ S) [Flat g] :
    ∃ (Q : Over T) (q : Over.mk (pullback.snd f g) ⟶ Q) (k : Q.left ⟶ P.left),
      IsCanonical (pullback.snd f g) q ∧
      IsPullback k Q.hom P.hom g ∧
      q.left ≫ k = pullback.fst f g ≫ p.left := by
  let Q := Over.mk (pullback.snd P.hom g)
  let k : Q.left ⟶ P.left := pullback.fst P.hom g
  let q₀ : pullback f g ⟶ Q.left :=
    pullback.lift (pullback.fst f g ≫ p.left) (pullback.snd f g) (by
      rw [Category.assoc, Over.w p]
      exact pullback.condition)
  let q : Over.mk (pullback.snd f g) ⟶ Q := Over.homMk q₀ (by
    exact pullback.lift_snd _ _ _)
  have hq : q₀ ≫ k = pullback.fst f g ≫ p.left := pullback.lift_fst _ _ _
  have H : IsPullback k Q.hom P.hom g := IsPullback.of_hasPullback P.hom g
  have K : IsPullback (pullback.fst f g) q₀ p.left k := by
    have J : IsPullback (pullback.fst f g) (q₀ ≫ Q.hom) (p.left ≫ P.hom) g := by
      rw [show q₀ ≫ Q.hom = pullback.snd f g from Over.w q, Over.w p]
      exact IsPullback.of_hasPullback f g
    exact J.of_bot hq.symm H
  haveI : Flat k := inferInstanceAs (Flat (pullback.fst P.hom g))
  haveI : IsIso (structureMap q.left) := flatPreservesStructureMap K
    unitQuasicoherent SchemeFoundations.SeparatedCohomologyLocalization.flatBaseChange
  haveI : IsAffineHom Q.hom :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) H inferInstance
  exact ⟨Q, q, k, canonicalOfUnit q (directImageQuasicoherent (pullback.snd f g))
    SchemeFoundations.RelativeSpectrum.relativeSpectrum_gluing, H, hq⟩

theorem steinFactorization_conditional
    (geometricallyConnected :
      Specs.SchemeFoundations.ProperGeometricConnectedness.geometricallyConnectedType.{u}) :
    steinFactorizationType.{u} := by
  intro X S f _ _
  obtain ⟨P, p, hc, hfin, hp, hu⟩ := existsFiniteCanonical f
  letI := hfin
  letI := hp
  letI := hu
  letI : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian P.hom
  exact ⟨P, p, hc, hfin, hp, geometricallyConnected p.left hu, hu,
    fun g _ => canonicalFlatBaseChange p g⟩

end

end SchemeFoundations.SteinFactorization

universe v8_closure_f0027815d44c067e_u0
theorem _root_.«SchemeFoundations».«SteinFactorization».«steinFactorization» : _root_.«Specs».«SchemeFoundations».«SteinFactorization».«steinFactorizationType».{v8_closure_f0027815d44c067e_u0} :=
  @_root_.«SchemeFoundations».«SteinFactorization».«steinFactorization_conditional».{v8_closure_f0027815d44c067e_u0} (@_root_.«SchemeFoundations».«ProperGeometricConnectedness».«geometricallyConnected».{v8_closure_f0027815d44c067e_u0})
