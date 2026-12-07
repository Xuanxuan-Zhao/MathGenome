import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.QuasiCoherentAffineTest
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AssociatedAffineSheaves

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct

universe u

set_option linter.style.haveILetI false

namespace SchemeFoundations.QuasiCoherentAffineTest

open Specs.SchemeFoundations.QuasiCoherentAffineTest
open Specs.SchemeFoundations.AssociatedAffineSheaves

noncomputable section

private theorem affineCover (X : Scheme.{u}) :
    IsOpenCover (fun U : X.affineOpens => U.1) :=
  iSup_affineOpens_eq_top X

set_option backward.isDefEq.respectTransparency false in
private theorem moduleQC_of_cover {X : Scheme.{u}} (M : X.Modules) {ι : Type u}
    (U : ι → X.Opens) (hcov : IsOpenCover U) (hU : ∀ i, IsAffineOpen (U i))
    (hloc : ∀ i, (moduleOnAffine M (hU i)).IsQuasicoherent) :
    M.IsQuasicoherent := by
  have hOver (i : ι) : (M.over (U i)).IsQuasicoherent := by
    let f := (hU i).isoSpec.hom
    let g := (hU i).fromSpec
    have : IsOpenImmersion f := by dsimp [f]; infer_instance
    letI : (M.restrict g).IsQuasicoherent := hloc i
    let N := moduleSpecΓFunctor.obj (M.restrict g)
    let pres : (tilde N).Presentation :=
      presentationTilde N Set.univ (by simp) _ (Submodule.span_eq _)
    letI : IsIso (M.restrict g).fromTildeΓ :=
      (isQuasicoherent_iff_isIso_fromTildeΓ _).mp (hloc i)
    let pres' := pres.ofIsIso (M.restrict g).fromTildeΓ
    let e := ((Scheme.Modules.restrictFunctorComp f g).app M).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr (hU i).isoSpec_hom_fromSpec).app M
    let p := (Scheme.Modules.presentationRestrict f pres').ofIsIso e.hom
    let E := Scheme.Modules.overEquiv (U i)
    let q := (Scheme.Modules.overFunctorEquiv (U i)).app M
    let e' := E.inverse.mapIso q.symm ≪≫ (E.unitIso.app (M.over (U i))).symm
    exact ((p.map E.inverse
      ((U i).sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).symm).ofIsIso e'.hom).isQuasicoherent
  have := hOver
  exact SheafOfModules.IsQuasicoherent.of_coversTop M U ((Opens.coversTop_iff X U).mpr hcov)

set_option backward.isDefEq.respectTransparency false in
theorem module_affine_test :
    Specs.SchemeFoundations.QuasiCoherentAffineTest.module_affine_test.{u} := by
  intro X M
  have allAffine : M.IsQuasicoherent → ∀ (U : X.Opens) (hU : IsAffineOpen U),
      IsIso (moduleOnAffine M hU).fromTildeΓ := by
    intro h U hU
    letI : M.IsQuasicoherent := h
    infer_instance
  have fromCover : (∃ (ι : Type u) (U : ι → X.Opens) (_ : IsOpenCover U)
      (hU : ∀ i, IsAffineOpen (U i)),
      ∀ i, (moduleFunctor Γ(X, U i)).essImage (moduleOnAffine M (hU i))) →
        M.IsQuasicoherent := by
    rintro ⟨ι, U, hcov, hU, hlocal⟩
    apply moduleQC_of_cover M U hcov hU
    intro i
    exact (isQuasicoherent_iff_isIso_fromTildeΓ _).mpr
      (isIso_fromTildeΓ_iff.mpr (hlocal i))
  refine ⟨⟨fun h => ?_, fromCover⟩, ⟨allAffine, fun h => fromCover ?_⟩⟩
  · exact ⟨X.affineOpens, Subtype.val, affineCover X, Subtype.property,
      fun U => isIso_fromTildeΓ_iff.mp (allAffine h _ U.2)⟩
  · exact ⟨X.affineOpens, Subtype.val, affineCover X, Subtype.property,
      fun U => isIso_fromTildeΓ_iff.mp (h _ U.2)⟩

theorem module_restriction_compatibility :
    Specs.SchemeFoundations.QuasiCoherentAffineTest.module_restriction_compatibility.{u} := by
  intro X M U V W i j t s m
  rw [M.map_smul, mul_smul]
  congr 2
  exact (M.presheaf.map_comp_apply _ _ _).symm

theorem algebra_restriction_compatibility :
    Specs.SchemeFoundations.QuasiCoherentAffineTest.algebra_restriction_compatibility.{u} := by
  intro X B U V W i j t s b
  rw [map_mul, map_mul, mul_assoc]
  congr 2
  · exact congrArg (fun f : Γ(X, V) ⟶ (algebraSections B W).right => f s)
      (B.hom.hom.naturality (homOfLE j).op).symm
  · exact (B.right.obj.map_comp_apply (homOfLE i).op (homOfLE j).op b).symm

set_option backward.isDefEq.respectTransparency false in
private def underlyingRestrictIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (B : AlgebraSheaf Y) :
    (underlyingModule X).obj ((algebraRestrict f).obj B) ≅
      ((underlyingModule Y).obj B).restrict f := by
  apply (SheafOfModules.fullyFaithfulForget _).preimageIso
  refine PresheafOfModules.isoMk (fun _ => Iso.refl _) ?_
  intros
  ext x
  rfl

set_option backward.isDefEq.respectTransparency false in
private def underlyingAssociatedIso (R : CommRingCat.{u}) (B : Under R) :
    (underlyingModule (Spec R)).obj (algebraSheaf R B) ≅
      (Scheme.Modules.pushforward (Spec.map B.hom)).obj
        (SheafOfModules.unit (Spec B.right).ringCatSheaf) := by
  apply (SheafOfModules.fullyFaithfulForget _).preimageIso
  refine PresheafOfModules.isoMk (fun _ => Iso.refl _) ?_
  intros
  ext x
  rfl

private theorem associatedAlgebra_isQC (R : CommRingCat.{u}) (B : Under R) :
    IsQCAlgebra (algebraSheaf R B) := by
  have h := isIso_fromTildeΓ_pushforward B.hom
    (SheafOfModules.unit (Spec B.right).ringCatSheaf)
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    (underlyingAssociatedIso R B).symm ((isQuasicoherent_iff_isIso_fromTildeΓ _).mpr h)


private theorem isQCAlgebra_of_associated {R : CommRingCat.{u}} {B : AlgebraSheaf (Spec R)}
    (h : IsAssociatedAlgebra B) : IsQCAlgebra B := by
  obtain ⟨A, ⟨e⟩⟩ := h
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    ((underlyingModule _).mapIso e) (associatedAlgebra_isQC R A)

private theorem isQC_algebraOnAffine_iff {X : Scheme.{u}} (B : AlgebraSheaf X)
    {U : X.Opens} (hU : IsAffineOpen U) :
    IsQCAlgebra (algebraOnAffine B hU) ↔
      (moduleOnAffine ((underlyingModule X).obj B) hU).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent (Spec Γ(X, U)).ringCatSheaf).prop_iff_of_iso
    (underlyingRestrictIso hU.fromSpec B)

set_option backward.isDefEq.respectTransparency false in
private theorem algebraComparison_of_isQC {R : CommRingCat.{u}}
    (B : AlgebraSheaf (Spec R)) (hB : IsQCAlgebra B) : AlgebraComparisonIsIso B := by
  let A := (algebraΓ R).obj B
  obtain ⟨φ, hφ, -⟩ := SchemeFoundations.AssociatedAffineSheaves.algebra_morphisms R A B (𝟙 A)
  haveI : IsIso (algebraGlobal A) :=
    inferInstanceAs (IsIso (Scheme.ΓSpecIso A.right).inv)
  have ht : algebraGlobal A ≫ φ.right.hom.app (op ⊤) = 𝟙 A.right := hφ
  haveI : IsIso (φ.right.hom.app (op ⊤)) := by
    apply (isIso_comp_left_iff (algebraGlobal A) _).1
    rw [ht]
    infer_instance
  let G := underlyingModule (Spec R)
  let H := modulesSpecToSheaf (R := R)
  let ψ := H.map (G.map φ)
  have ht' : IsIso (ψ.hom.app (op ⊤)) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ConcreteCategory.bijective_of_isIso (φ.right.hom.app (op ⊤))
  haveI : IsIso ψ := isLocalizing_of_isIso_app_top ht'
    ((isIso_fromTildeΓ_iff_isLocalizing _).mp
      ((isQuasicoherent_iff_isIso_fromTildeΓ _).mp (associatedAlgebra_isQC R A)))
    ((isIso_fromTildeΓ_iff_isLocalizing _).mp ((isQuasicoherent_iff_isIso_fromTildeΓ _).mp hB))
  haveI : IsIso (G.map φ) := isIso_of_reflects_iso _ H
  have hRight : IsIso φ.right := by
    rw [← isIso_iff_of_reflects_iso _ (TopCat.Sheaf.forget CommRingCat (Spec R))]
    rw [NatTrans.isIso_iff_isIso_app]
    intro U
    change IsIso (φ.right.hom.app U)
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ConcreteCategory.bijective_of_isIso ((G.map φ).app U.unop)
  letI : IsIso ((Under.forget (Spec R).sheaf).map φ) := hRight
  haveI : IsIso φ := isIso_of_reflects_iso _ (Under.forget _)
  exact ⟨asIso φ, hφ⟩

set_option backward.isDefEq.respectTransparency false in
theorem algebra_affine_test :
    Specs.SchemeFoundations.QuasiCoherentAffineTest.algebra_affine_test.{u} := by
  intro X B
  have allAffine (h : IsQCAlgebra B) (U : X.Opens) (hU : IsAffineOpen U) :
      AlgebraComparisonIsIso (algebraOnAffine B hU) := by
    haveI : ((underlyingModule X).obj B).IsQuasicoherent := h
    exact algebraComparison_of_isQC _ ((isQC_algebraOnAffine_iff B hU).mpr inferInstance)
  have fromCover : (∃ (ι : Type u) (U : ι → X.Opens) (_ : IsOpenCover U)
      (hU : ∀ i, IsAffineOpen (U i)), ∀ i, IsAssociatedAlgebra (algebraOnAffine B (hU i))) →
        IsQCAlgebra B := by
    rintro ⟨ι, U, hcov, hU, hloc⟩
    exact moduleQC_of_cover ((underlyingModule X).obj B) U hcov hU
      (fun i => (isQC_algebraOnAffine_iff B _).mp (isQCAlgebra_of_associated (hloc i)))
  have associated {R : CommRingCat.{u}} {C : AlgebraSheaf (Spec R)}
      (h : AlgebraComparisonIsIso C) : IsAssociatedAlgebra C :=
    let ⟨e, _⟩ := h
    ⟨(algebraΓ R).obj C, ⟨e⟩⟩
  refine ⟨⟨fun h => ?_, fromCover⟩, ⟨allAffine, fun h => fromCover ?_⟩⟩
  · exact ⟨X.affineOpens, Subtype.val, affineCover X, Subtype.property,
      fun U => associated (allAffine h _ U.2)⟩
  · exact ⟨X.affineOpens, Subtype.val, affineCover X, Subtype.property,
      fun U => associated (h _ U.2)⟩


set_option backward.isDefEq.respectTransparency false in
private theorem spectrumRestrictTensor {R S : CommRingCat.{u}}
    (f : R ⟶ S) [IsOpenImmersion (Spec.map f)] (M : (Spec R).Modules) (hM : M.IsQuasicoherent) :
    letI := f.hom.toAlgebra
    ∃ e : (S ⊗[R] moduleSpecΓFunctor.obj M) ≃ₗ[S]
        moduleSpecΓFunctor.obj (M.restrict (Spec.map f)), ∀ (s : S) (m : moduleSpecΓFunctor.obj M),
      e (s ⊗ₜ m) = s • (show moduleSpecΓFunctor.obj (M.restrict (Spec.map f)) from
        ((Scheme.Modules.restrictAdjunction (Spec.map f)).unit.app M).app ⊤ m) := by
  letI := f.hom.toAlgebra
  obtain ⟨bc, hbc⟩ := SchemeFoundations.AssociatedAffineSheaves.module_pullback.{u}
  let g := Spec.map f
  let G := moduleSpecΓFunctor (R := S)
  let A := moduleSpecΓFunctor.obj M
  let N := (ModuleCat.extendScalars f.hom).obj A
  let c := M.fromTildeΓ
  haveI : IsIso c := (isQuasicoherent_iff_isIso_fromTildeΓ M).mp hM
  let r := Scheme.Modules.restrictAdjunction g
  let p := Scheme.Modules.pullbackPushforwardAdjunction g
  let k := (r.leftAdjointUniq p).app (tilde A)
  let j := (bc R S f).app A
  let b := (Scheme.Modules.restrictFunctor g).mapIso (asIso c).symm ≪≫ k ≪≫ j
  let e := tilde.isoTop N ≪≫ G.mapIso b.symm
  refine ⟨e.toLinearEquiv, fun s m => ?_⟩
  suffices he : e.hom ((1 : S) ⊗ₜ[R] m) = (r.unit.app M).app ⊤ m by
    have hs : s • ((1 : S) ⊗ₜ[R] m : N) = s ⊗ₜ[R] m :=
      (ModuleCat.ExtendScalars.smul_tmul f.hom s 1 m).trans (by rw [mul_one])
    calc
      e.toLinearEquiv (s ⊗ₜ[R] m) = e.toLinearEquiv (s • ((1 : S) ⊗ₜ[R] m : N)) :=
        congrArg e.toLinearEquiv hs.symm
      _ = s • e.hom ((1 : S) ⊗ₜ[R] m) := map_smul e.toLinearEquiv _ _
      _ = _ := congrArg (fun x : G.obj (M.restrict g) => s • x) he
  have hk :
      r.homEquiv _ _ (k.hom ≫ j.hom) = p.homEquiv _ _ j.hom := by
    rw [r.homEquiv_naturality_right]
    have H := Adjunction.homEquiv_leftAdjointUniq_hom_app r p (tilde A)
    change r.homEquiv _ _ k.hom = _ at H
    rw [H]
    exact (p.homEquiv_unit _ _ _).symm
  have hb : r.homEquiv _ _ b.hom = (asIso c).inv ≫ p.homEquiv _ _ j.hom := by
    change r.homEquiv _ _ ((Scheme.Modules.restrictFunctor g).map (asIso c).inv ≫
      (k.hom ≫ j.hom)) = _
    rw [r.homEquiv_naturality_left]
    exact congrArg (fun z => (asIso c).inv ≫ z) hk
  have hunit :
      r.homEquiv _ _ b.hom = r.unit.app M ≫ (Scheme.Modules.pushforward g).map b.hom :=
    r.homEquiv_unit _ _ _
  have hglobal (m : A) : c.app ⊤ (tilde.toOpen A ⊤ m) = m := by
    have h := congrArg (fun z => z m) (Scheme.Modules.toOpen_fromTildeΓ_app M ⊤)
    change c.app ⊤ (tilde.toOpen A ⊤ m) =
      (modulesSpecToSheaf.obj M).obj.map (𝟙 (op ⊤)) m at h
    exact h.trans (congrArg (fun z : A ⟶ A => z m)
      ((modulesSpecToSheaf.obj M).obj.map_id (op ⊤)))
  have happ : b.hom.app ⊤ ((r.unit.app M).app ⊤ m) = tilde.toOpen N ⊤ ((1 : S) ⊗ₜ[R] m) := by
    have hh : c ≫ r.unit.app M ≫ (Scheme.Modules.pushforward g).map b.hom =
        p.homEquiv _ _ j.hom := by
      rw [← hunit, hb, ← Category.assoc]
      change ((asIso c).hom ≫ (asIso c).inv) ≫ _ = _
      rw [Iso.hom_inv_id, Category.id_comp]
      rfl
    have H := congrArg (fun z => z.app ⊤ (tilde.toOpen A ⊤ m)) hh
    have hcomp :
        (p.homEquiv _ _ j.hom).app ⊤ (tilde.toOpen A ⊤ m) =
          tilde.toOpen N ⊤ ((1 : S) ⊗ₜ[R] m) := hbc R S f A m
    have H' := H.trans hcomp
    change b.hom.app ⊤ ((r.unit.app M).app ⊤ (c.app ⊤ (tilde.toOpen A ⊤ m))) = _ at H'
    rwa [hglobal] at H'
  apply (ConcreteCategory.bijective_of_isIso (G.map b.hom)).1
  change (G.map b.hom) ((G.map b.inv) (tilde.toOpen N ⊤ ((1 : S) ⊗ₜ[R] m))) = _
  rw [← ConcreteCategory.comp_apply, ← G.map_comp, b.inv_hom_id, G.map_id]
  exact happ.symm


private theorem affineChart_image_top {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ''ᵁ ⊤ = U :=
  hU.fromSpec.image_top_eq_opensRange.trans hU.opensRange_fromSpec

set_option backward.isDefEq.respectTransparency false in
private def affineSectionEquiv {X : Scheme.{u}} (M : X.Modules) {U : X.Opens}
    (hU : IsAffineOpen U) : moduleSpecΓFunctor.obj (moduleOnAffine M hU) ≃ₗ[Γ(X, U)] Γ(M, U) := by
  let g := hU.fromSpec
  let h := affineChart_image_top hU
  let e := M.restrictAppIso g ⊤ ≪≫ M.presheaf.mapIso (eqToIso h.symm).op
  refine
    { toFun := e.hom
      invFun := e.inv
      left_inv := e.hom_inv_id_apply
      right_inv := e.inv_hom_id_apply
      map_add' := e.hom.hom.map_add
      map_smul' := ?_ }
  intro r m
  have happ : g.appLE U ⊤ (by simp [g]) = (Scheme.ΓSpecIso Γ(X, U)).inv := by
    rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    simp
  have hring : (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (g.appIso ⊤).inv ≫
      X.presheaf.map (eqToHom h.symm).op = 𝟙 _ := by
    rw [← happ, Scheme.Hom.appLE_appIso_inv_assoc, ← Functor.map_comp]
    simp
  change e.hom (r • (show Γ(M.restrict g, ⊤) from m)) = _
  rw [Scheme.Modules.smul_Spec_def]
  change e.hom ((Scheme.ΓSpecIso Γ(X, U)).inv r • (show Γ(M.restrict g, ⊤) from m)) = _
  simp only [e, Iso.trans_hom, ConcreteCategory.comp_apply, Scheme.Modules.smul_restrictAppIso_hom_apply,
    Functor.mapIso_hom, Iso.op_hom, eqToIso.hom]
  have H := congrArg (fun z : Γ(X, U) ⟶ Γ(X, U) => z r) hring
  change M.presheaf.map (eqToHom h.symm).op
      (((g.appIso ⊤).inv ((Scheme.ΓSpecIso Γ(X, U)).inv r)) •
        (M.restrictAppIso g ⊤).hom m) =
    r • M.presheaf.map (eqToHom h.symm).op ((M.restrictAppIso g ⊤).hom m)
  rw [M.map_smul]
  simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using
    congrArg (fun a : Γ(X, U) =>
      a • M.presheaf.map (eqToHom h.symm).op ((M.restrictAppIso g ⊤).hom m)) H


private theorem affineSectionEquiv_apply {X : Scheme.{u}} (M : X.Modules) {U : X.Opens}
    (hU : IsAffineOpen U) (x : moduleSpecΓFunctor.obj (moduleOnAffine M hU)) :
    affineSectionEquiv M hU x = M.presheaf.map (eqToHom (affineChart_image_top hU).symm).op x :=
  rfl

set_option backward.isDefEq.respectTransparency false in
private def restrictChartIso {X : Scheme.{u}} (M : X.Modules)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (g : Spec Γ(X, V) ⟶ Spec Γ(X, U)) [IsOpenImmersion g]
    (hg : g ≫ hU.fromSpec = hV.fromSpec) :
    (moduleOnAffine M hU).restrict g ≅ moduleOnAffine M hV :=
  ((Scheme.Modules.restrictFunctorComp g hU.fromSpec).app M).symm ≪≫
    (Scheme.Modules.restrictFunctorCongr hg).app M

set_option backward.isDefEq.respectTransparency false in
private theorem affineSectionEquiv_restrict {X : Scheme.{u}} (M : X.Modules)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (i : V ≤ U)
    (g : Spec Γ(X, V) ⟶ Spec Γ(X, U)) [IsOpenImmersion g]
    (hg : g ≫ hU.fromSpec = hV.fromSpec) (y : moduleSpecΓFunctor.obj (moduleOnAffine M hU)) :
    affineSectionEquiv M hV
      ((restrictChartIso M hU hV g hg).hom.app ⊤
        (((Scheme.Modules.restrictAdjunction g).unit.app (moduleOnAffine M hU)).app ⊤ y)) =
      M.presheaf.map (homOfLE i).op (affineSectionEquiv M hU y) := by
  rw [affineSectionEquiv_apply, affineSectionEquiv_apply]
  simp only [restrictChartIso, Iso.trans_hom, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.restrictAdjunction_unit_app_app, ConcreteCategory.comp_apply]
  change M.presheaf.map _ (M.presheaf.map _ (M.presheaf.map _
      (M.presheaf.map (hU.fromSpec.opensFunctor.map (homOfLE (g.image_preimage_le ⊤))).op y))) =
    M.presheaf.map _ (M.presheaf.map _ y)
  simp only [← M.presheaf.map_comp_apply, ← op_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem module_tensor_restriction :
    Specs.SchemeFoundations.QuasiCoherentAffineTest.module_tensor_restriction.{u} := by
  intro X M hM U V hU hV i
  let f := ringRes i
  letI := f.hom.toAlgebra
  let g := Spec.map f
  let F := moduleOnAffine M hU
  have hg : g ≫ hU.fromSpec = hV.fromSpec := hU.map_fromSpec hV (homOfLE i).op
  have hcomp : IsOpenImmersion (g ≫ hU.fromSpec) := hg.symm ▸ inferInstance
  haveI : IsOpenImmersion g := IsOpenImmersion.of_comp g hU.fromSpec
  have hF : F.IsQuasicoherent := by
    letI : M.IsQuasicoherent := hM
    infer_instance
  obtain ⟨e, he⟩ := spectrumRestrictTensor f F hF
  let k := restrictChartIso M hU hV g hg
  let α := affineSectionEquiv M hU
  let β := affineSectionEquiv M hV
  let ψ := ((moduleSpecΓFunctor (R := Γ(X, V))).mapIso k).toLinearEquiv
  refine ⟨(α.symm.baseChange Γ(X, U) Γ(X, V)).trans (e.trans (ψ.trans β)), fun s m => ?_⟩
  let y := α.symm m
  let z : moduleSpecΓFunctor.obj (F.restrict g) :=
    ((Scheme.Modules.restrictAdjunction g).unit.app F).app ⊤ y
  have hy : α y = m := α.apply_symm_apply m
  have hh : β (ψ z) = M.presheaf.map (homOfLE i).op (α y) :=
    affineSectionEquiv_restrict M hU hV i g hg y
  change β (ψ (e (s ⊗ₜ[Γ(X, U)] y))) = _
  calc
    _ = β (ψ (s • z)) := congrArg (fun t => β (ψ t)) (he s y)
    _ = s • β (ψ z) := by rw [map_smul, map_smul]
    _ = _ := congrArg (s • ·) (hh.trans (congrArg (M.presheaf.map (homOfLE i).op) hy))


set_option backward.isDefEq.respectTransparency false in
theorem algebra_tensor_restriction :
    Specs.SchemeFoundations.QuasiCoherentAffineTest.algebra_tensor_restriction.{u} := by
  intro X B hB U V hU hV i
  let A := Γ(X, U)
  let S := Γ(X, V)
  let C := (algebraSections B U).right
  let D := (algebraSections B V).right
  letI : Algebra A S := (ringRes i).hom.toAlgebra
  letI : Algebra A C := (algebraSections B U).hom.hom.toAlgebra
  letI : Algebra S D := (algebraSections B V).hom.hom.toAlgebra
  obtain ⟨e, he⟩ := module_tensor_restriction X
    ((underlyingModule X).obj B) hB U V hU hV i
  let e' : (S ⊗[A] C) ≃ₗ[S] D := e
  have he' (s : S) (b : C) :
      e' (s ⊗ₜ[A] b) = (algebraSections B V).hom s * algebraRes B i b :=
    he s b
  refine ⟨Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct e' ?_ ?_, he'⟩
  · intro s t b c
    calc
      e' ((s * t) ⊗ₜ[A] (b * c)) =
          (algebraSections B V).hom (s * t) * algebraRes B i (b * c) := he' _ _
      _ = ((algebraSections B V).hom s * algebraRes B i b) *
          ((algebraSections B V).hom t * algebraRes B i c) := by
        rw [map_mul, map_mul]
        ac_rfl
      _ = _ := congrArg₂ (· * ·) (he' s b).symm (he' t c).symm
  · exact (he' 1 1).trans
      ((congrArg₂ (· * ·) (algebraSections B V).hom.hom.map_one
        (algebraRes B i).hom.map_one).trans (one_mul 1))


abbrev QCModule : QCModuleType.{u} :=
  Specs.SchemeFoundations.QuasiCoherentAffineTest.QCModule

abbrev QCAlgebra : QCAlgebraType.{u} :=
  Specs.SchemeFoundations.QuasiCoherentAffineTest.QCAlgebra

def underlyingModule : underlyingModuleType.{u} :=
  Specs.SchemeFoundations.QuasiCoherentAffineTest.underlyingModule

def algebraRestrict : algebraRestrictType.{u} :=
  Specs.SchemeFoundations.QuasiCoherentAffineTest.algebraRestrict

end

end SchemeFoundations.QuasiCoherentAffineTest
