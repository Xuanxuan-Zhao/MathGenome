import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineMorphismCriterion
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentAffineTest
import Mathlib.Topology.Sheaves.SheafCondition.Sites

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeSpectrum
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace SchemeFoundations.AffineMorphismCriterion

open Specs.SchemeFoundations.QuasiCoherentAffineTest
open Specs.SchemeFoundations.RelativeSpectrum
open Specs.SchemeFoundations.AssociatedAffineSheaves

noncomputable section

private theorem affineBasis (S : Scheme.{u}) :
    Opens.IsBasis (Set.range (Subtype.val : S.affineOpens → S.Opens)) := by
  rw [Subtype.range_coe_subtype]
  exact S.isBasis_affineOpens

set_option backward.isDefEq.respectTransparency false in
theorem affine_local_test_conditional :
    Specs.SchemeFoundations.AffineMorphismCriterion.affine_local_test.{u} := by
  intro X S f
  refine ⟨isAffineHom_iff _, ⟨?_, ?_⟩⟩
  · intro hf
    exact ⟨S.affineOpens, Subtype.val, iSup_affineOpens_eq_top S,
      fun U => ⟨U.2, hf.isAffine_preimage _ U.2⟩⟩
  · rintro ⟨I, U, hcover, hU⟩
    apply isAffineHom_of_forall_exists_isAffineOpen
    intro x
    obtain ⟨i, hi⟩ := hcover.exists_mem x
    exact ⟨U i, hi, hU i⟩

theorem affine_restrict_conditional :
    Specs.SchemeFoundations.AffineMorphismCriterion.affine_restrict.{u} := by
  intro X S f hf U
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsAffineHom) (isPullback_morphismRestrict f U).flip hf

theorem affine_comp_conditional :
    Specs.SchemeFoundations.AffineMorphismCriterion.affine_comp.{u} := by
  intro X Y S f g hf hg
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private def chartIso {S : Scheme.{u}} {B : AlgebraSheaf S} {P : Over S}
    (G : Gluing B P) (U : S.affineOpens) :
    Spec (algebraSections B U.1).right ≅ (P.hom ⁻¹ᵁ U.1).toScheme :=
  (G.isPullback U).isoIsPullback _ _ (isPullback_morphismRestrict P.hom U.1)

set_option backward.isDefEq.respectTransparency false in
private theorem affine_projection {S : Scheme.{u}} {B : AlgebraSheaf S} {P : Over S}
    (G : Gluing B P) : IsAffineHom P.hom :=
  ⟨fun U hU => IsAffine.of_isIso (chartIso G ⟨U, hU⟩).inv⟩

private theorem representedMap {S : Scheme.{u}} {B : AlgebraSheaf S} {P T : Over S}
    (r : (tests B).RepresentableBy P) (g : T ⟶ P) :
    r.homEquiv g = r.homEquiv (𝟙 P) ≫ testAlgebraMap g := by
  rw [← Category.comp_id g, r.homEquiv_comp]
  rfl

private theorem appLE_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

private theorem appLE_top {X Y : Scheme.{u}} (f : X ⟶ Y) (h : ⊤ ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ h = f.appTop := by
  exact Scheme.Hom.appLE_eq_app (f := f) (U := ⊤)

set_option backward.isDefEq.respectTransparency false in
private def algebraOnAffineIso {X S : Scheme.{u}} (f : X ⟶ S)
    {U : S.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) :
    algebraOnAffine (testAlgebra (Over.mk f)) hU ≅
      algebraSheaf Γ(S, U) (Under.mk (f.app U)) := by
  let iS := hU.fromSpec
  let iX := hV.fromSpec
  let g := Spec.map (f.app U)
  have hw : g ≫ iS = iX ≫ f := by
    simpa only [Scheme.Hom.appLE_eq_app] using
      hU.SpecMap_appLE_fromSpec f hV le_rfl
  have hp : IsPullback g iX iS f := by
    apply IsOpenImmersion.isPullback g iX iS f hw.symm
    simp [iS, iX]
  have eqImage (W : (Spec Γ(S, U)).Opens) :
      iX ''ᵁ (g ⁻¹ᵁ W) = f ⁻¹ᵁ (iS ''ᵁ W) :=
    IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback hp W
  have hle (W : (Spec Γ(S, U)).Opens) :
      g ⁻¹ᵁ W ≤ iX ⁻¹ᵁ (f ⁻¹ᵁ (iS ''ᵁ W)) := by
    rw [← eqImage W, Scheme.Hom.preimage_image_eq]
  let a : algebraOnAffine (testAlgebra (Over.mk f)) hU ⟶
      algebraSheaf Γ(S, U) (Under.mk (f.app U)) := Under.homMk ⟨{
    app W := iX.appLE _ _ (hle W.unop)
    naturality W W' j := by
      change X.presheaf.map _ ≫ iX.appLE _ _ _ = iX.appLE _ _ _ ≫ (Spec _).presheaf.map _
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map] }⟩ (by
    apply CategoryTheory.Sheaf.hom_ext
    refine NatTrans.ext (funext fun W => ?_)
    change ((iS.appIso W.unop).inv ≫ f.app _) ≫ iX.appLE _ _ _ = g.app _
    rw [Category.assoc, Iso.inv_comp_eq, Scheme.Hom.appIso_hom']
    conv_lhs => rw [f.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    conv_rhs => rw [g.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr hw.symm _ _ _ _)
  have hi (W : (Spec Γ(S, U)).Opens) : IsIso (a.right.hom.app (op W)) := by
    change IsIso (iX.appLE (f ⁻¹ᵁ (iS ''ᵁ W)) (g ⁻¹ᵁ W) (hle W))
    generalize_proofs e
    rw [← Scheme.Hom.map_appLE' iX _ (eqImage W)]
    rw [← Scheme.Hom.appIso_hom']
    infer_instance
  letI : IsIso ((Under.forget _).map a) := by
    rw [← isIso_iff_of_reflects_iso _ (TopCat.Sheaf.forget _ _)]
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun W => hi W.unop
  have : IsIso a := isIso_of_reflects_iso a (Under.forget _)
  exact asIso a

theorem affine_pushforward_quasiCoherent_conditional :
    Specs.SchemeFoundations.AffineMorphismCriterion.affine_pushforward_quasiCoherent.{u} := by
  intro X S f hf
  apply ((SchemeFoundations.QuasiCoherentAffineTest.algebra_affine_test S
    (testAlgebra (Over.mk f))).1).mpr
  refine ⟨S.affineOpens, fun U => U.1, iSup_affineOpens_eq_top S, Subtype.property, fun U => ?_⟩
  exact ⟨Under.mk (f.app U.1), ⟨(algebraOnAffineIso f U.2 (hf.isAffine_preimage _ U.2)).symm⟩⟩

open Specs.SchemeFoundations.AffineMorphismCriterion (chartSectionsMap)

set_option backward.isDefEq.respectTransparency false in
private theorem chartIso_ι {S : Scheme.{u}} {B : AlgebraSheaf S} {P : Over S}
    (G : Gluing B P) (U : S.affineOpens) :
    (chartIso G U).hom ≫ (P.hom ⁻¹ᵁ U.1).ι = G.ι.app U :=
  (G.isPullback U).isoIsPullback_hom_snd _ _ (isPullback_morphismRestrict P.hom U.1)

set_option backward.isDefEq.respectTransparency false in
private theorem chartSections_isIso {S : Scheme.{u}} {B : AlgebraSheaf S} {P : Over S}
    (G : Gluing B P) (U : S.affineOpens) : IsIso (chartSectionsMap G U) := by
  let V := P.hom ⁻¹ᵁ U.1
  change IsIso ((G.ι.app U).appLE V ⊤ _ ≫ (Scheme.ΓSpecIso _).hom)
  let j : Spec (algebraSections B U.1).right ⟶ P.left := G.ι.app U
  have e : j = (chartIso G U).hom ≫ V.ι := (chartIso_ι G U).symm
  change IsIso (j.appLE V ⊤ _ ≫ (Scheme.ΓSpecIso _).hom)
  rw [appLE_congr e V ⊤ _ (by rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]; simp),
    ← Scheme.Hom.appLE_comp_appLE _ _ _ ⊤ _ V.ι_preimage_self.ge (by simp), appLE_top]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem chartSections_natural {S : Scheme.{u}} {B : AlgebraSheaf S} {P : Over S}
    (G : Gluing B P) {U V : S.affineOpens} (i : U ⟶ V) :
    algebraRes (testAlgebra P) i.le ≫ chartSectionsMap G U =
      chartSectionsMap G V ≫ algebraRes B i.le := by
  have hn : Spec.map (algebraRes B i.le) ≫ G.ι.app V = G.ι.app U :=
    (G.ι.naturality i).trans (Category.comp_id _)
  change P.left.presheaf.map _ ≫ ((G.ι.app U).appLE _ ⊤ _ ≫ (Scheme.ΓSpecIso _).hom) =
    ((G.ι.app V).appLE _ ⊤ _ ≫ (Scheme.ΓSpecIso _).hom) ≫ algebraRes B i.le
  rw [Scheme.Hom.map_appLE_assoc, Category.assoc, ← Scheme.ΓSpecIso_naturality, ← Category.assoc]
  congr 1
  rw [← appLE_top (Spec.map (algebraRes B i.le)) (by simp),
    Scheme.Hom.appLE_comp_appLE]
  exact appLE_congr hn.symm _ _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem chartSections_algebra {S : Scheme.{u}} {B : AlgebraSheaf S} {P : Over S}
    (G : Gluing B P) (U : S.affineOpens) :
    (algebraSections (testAlgebra P) U.1).hom ≫ chartSectionsMap G U =
      (algebraSections B U.1).hom := by
  let a := (algebraSections B U.1).hom
  have hw : G.ι.app U ≫ P.hom = Spec.map a ≫ U.2.fromSpec := (G.isPullback U).w.symm
  change P.hom.app U.1 ≫ ((G.ι.app U).appLE _ ⊤ _ ≫ (Scheme.ΓSpecIso _).hom) = a
  rw [← Scheme.Hom.comp_appLE_assoc,
    appLE_congr hw _ _ _ (by rw [Scheme.Hom.comp_preimage, U.2.fromSpec_preimage_self]; simp),
    Scheme.Hom.comp_appLE_assoc, U.2.fromSpec_app_self, Category.assoc,
    Scheme.Hom.map_appLE_assoc]
  change (Scheme.ΓSpecIso _).inv ≫ (Spec.map a).appTop ≫ (Scheme.ΓSpecIso _).hom = a
  rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem relative_spectrum_affine_conditional (glues : relativeSpectrum_gluing.{u}) :
    Specs.SchemeFoundations.AffineMorphismCriterion.relative_spectrum_affine.{u} := by
  intro S B
  obtain ⟨G⟩ := glues S B
  exact ⟨affine_projection G, fun H => by
    let P := relativeSpectrum S B
    let b : S.affineOpens → S.Opens := Subtype.val
    let α : (inducedFunctor b).op ⋙ (testAlgebra P).right.obj ⟶
        (inducedFunctor b).op ⋙ B.obj.right.obj :=
      { app := fun U => chartSectionsMap H U.unop
        naturality := fun U V i => chartSections_natural H (homOfLE i.unop.hom.le) }
    let c : (testAlgebra P).right ⟶ B.obj.right :=
      ⟨TopCat.Sheaf.restrictHomEquivHom _ _ (affineBasis S) α⟩
    have hc (U : S.affineOpens) : c.hom.app (op U.1) = chartSectionsMap H U :=
      TopCat.Sheaf.extend_hom_app _ _ (affineBasis S) α U
    let a : testAlgebra P ⟶ B.obj := Under.homMk c (by
      apply CategoryTheory.Sheaf.hom_ext
      apply TopCat.Sheaf.hom_ext _ _ (affineBasis S)
      intro U
      change (algebraSections (testAlgebra P) U.1).hom ≫ c.hom.app (op U.1) = _
      rw [hc, chartSections_algebra]
      rfl)
    have : IsIso ((Under.forget _).map a) :=
      TopCat.Sheaf.isIso_iff_isIso_basis (affineBasis S)
        (fun U => hc U ▸ chartSections_isIso H U)
    have ha : IsIso a := isIso_of_reflects_iso a (Under.forget _)
    refine ⟨asIso a, hc, fun e he => ?_⟩
    apply Iso.ext
    apply Under.UnderMorphism.ext
    apply CategoryTheory.Sheaf.hom_ext
    apply TopCat.Sheaf.hom_ext _ _ (affineBasis S)
    intro U
    exact (he U).trans (hc U).symm⟩

set_option backward.isDefEq.respectTransparency false in
private theorem fromSpec_appLE {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V) :
    hV.fromSpec.appLE V ⊤ hV.fromSpec_preimage_self.ge = (Scheme.ΓSpecIso _).inv := by
  rw [Scheme.Hom.appLE, hV.fromSpec_app_self, Category.assoc, ← Functor.map_comp, ← op_comp]
  have : homOfLE hV.fromSpec_preimage_self.ge ≫ eqToHom hV.fromSpec_preimage_self = 𝟙 _ :=
    Subsingleton.elim _ _
  rw [this, op_id, (Spec Γ(X, V)).presheaf.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem liftAlgebraMap {S : Scheme.{u}} {B : AlgebraSheaf S} {P T : Over S}
    (G : Gluing B P) (hT : IsAffineHom T.hom) (a : testAlgebra T ⟶ B) :
    ∃ k : P ⟶ T, ∀ U : S.affineOpens,
        (testAlgebraMap k).right.hom.app (op U.1) ≫ chartSectionsMap G U =
          a.right.hom.app (op U.1) := by
  let V (U : S.affineOpens) := T.hom ⁻¹ᵁ U.1
  let hV (U : S.affineOpens) : IsAffineOpen (V U) := hT.isAffine_preimage _ U.2
  let c : chartDiagram B ⟶ (Functor.const _).obj T.left :=
    { app := fun U => Spec.map (a.right.hom.app (op U.1)) ≫ (hV U).fromSpec
      naturality := fun U W i => by
        change Spec.map (algebraRes B i.le) ≫
            (Spec.map (a.right.hom.app (op W.1)) ≫ (hV W).fromSpec) =
          (Spec.map (a.right.hom.app (op U.1)) ≫ (hV U).fromSpec) ≫ 𝟙 _
        have hn := a.right.hom.naturality (homOfLE (show U.1 ≤ W.1 from i.le)).op
        change T.left.presheaf.map _ ≫ a.right.hom.app (op U.1) =
          a.right.hom.app (op W.1) ≫ algebraRes B i.le at hn
        rw [← Category.assoc, ← Spec.map_comp, ← hn, Spec.map_comp, Category.assoc,
          IsAffineOpen.map_fromSpec, Category.comp_id] }
  let k₀ : P.left ⟶ T.left := G.isColimit.desc (Cocone.mk T.left c)
  have hk₀ (U : S.affineOpens) : G.ι.app U ≫ k₀ = c.app U :=
    G.isColimit.fac (Cocone.mk T.left c) U
  have hbase : k₀ ≫ T.hom = P.hom := by
    apply G.isColimit.hom_ext
    intro U
    change G.ι.app U ≫ (k₀ ≫ T.hom) = G.ι.app U ≫ P.hom
    rw [← Category.assoc, hk₀]
    change (Spec.map (a.right.hom.app (op U.1)) ≫ (hV U).fromSpec) ≫ T.hom =
      G.ι.app U ≫ P.hom
    have wa := NatTrans.congr_app (congrArg (fun t => t.hom) (Under.w a)) (op U.1)
    change T.hom.app U.1 ≫ a.right.hom.app (op U.1) = (algebraSections B U.1).hom at wa
    rw [Category.assoc, ← U.2.SpecMap_appLE_fromSpec T.hom (hV U) le_rfl,
      Scheme.Hom.appLE_eq_app, ← Spec.map_comp_assoc, wa, ← (G.isPullback U).w]
    rfl
  let k : P ⟶ T := Over.homMk k₀ hbase
  refine ⟨k, fun U => ?_⟩
  let j : Spec (algebraSections B U.1).right ⟶ P.left := G.ι.app U
  change k₀.appLE (V U) (P.hom ⁻¹ᵁ U.1) _ ≫
      (j.appLE (P.hom ⁻¹ᵁ U.1) ⊤ _ ≫ (Scheme.ΓSpecIso _).hom) =
    a.right.hom.app (op U.1)
  rw [Scheme.Hom.appLE_comp_appLE_assoc,
    appLE_congr (hk₀ U) _ _ _ (by
      change ⊤ ≤ (Spec.map (a.right.hom.app (op U.1)) ≫ (hV U).fromSpec) ⁻¹ᵁ V U
      rw [Scheme.Hom.comp_preimage, (hV U).fromSpec_preimage_self]; simp)]
  change (Spec.map (a.right.hom.app (op U.1)) ≫ (hV U).fromSpec).appLE (V U) ⊤ _
    ≫ (Scheme.ΓSpecIso _).hom = a.right.hom.app (op U.1)
  rw [← Scheme.Hom.appLE_comp_appLE_assoc _ _ _ ⊤ _
    (hV U).fromSpec_preimage_self.ge (by simp), fromSpec_appLE, appLE_top,
    Scheme.ΓSpecIso_naturality]
  change (Scheme.ΓSpecIso Γ(T.left, V U)).inv ≫
      (Scheme.ΓSpecIso Γ(T.left, V U)).hom ≫ a.right.hom.app (op U.1) = _
  exact Iso.inv_hom_id_assoc _ _

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_of_affineSections {S : Scheme.{u}} {P T : Over S}
    (g : T ⟶ P) (hT : IsAffineHom T.hom) (hP : IsAffineHom P.hom)
    (h : IsIso (testAlgebraMap g)) : IsIso g := by
  let F := Under.forget S.sheaf ⋙ TopCat.Sheaf.forget CommRingCat (S : TopCat)
  have hNat : IsIso (F.map (testAlgebraMap g)) := inferInstance
  have hApp (U : S.Opens) : IsIso ((testAlgebraMap g).right.hom.app (op U)) :=
    (NatTrans.isIso_iff_isIso_app _).mp hNat (op U)
  have hg : IsIso g.left := by
    apply IsZariskiLocalAtTarget.of_iSup_eq_top
      (P := MorphismProperty.isomorphisms Scheme)
      (fun U : S.affineOpens => P.hom ⁻¹ᵁ U.1)
      (IsOpenCover.comap (iSup_affineOpens_eq_top S) P.hom.base.hom)
    intro U
    let W := P.hom ⁻¹ᵁ U.1
    have hw : g.left ⁻¹ᵁ W = T.hom ⁻¹ᵁ U.1 := by
      dsimp only [W]
      rw [← Scheme.Hom.comp_preimage, Over.w]
    have hWa : IsAffineOpen W := hP.isAffine_preimage _ U.2
    have hGa : IsAffineOpen (g.left ⁻¹ᵁ W) := hw.symm ▸ hT.isAffine_preimage _ U.2
    have haff : IsAffine W := hWa
    change IsIso (g.left ∣_ W)
    apply (HasAffineProperty.iff_of_isAffine (P := MorphismProperty.isomorphisms Scheme)).mpr
    refine ⟨hGa, ?_⟩
    have hi : IsIso (g.left.app W) := by
      have := hApp U.1
      change IsIso (g.left.appLE W (T.hom ⁻¹ᵁ U.1) hw.ge) at this
      rw [g.left.app_eq_appLE, ← Scheme.Hom.appLE_map' g.left le_rfl hw]
      infer_instance
    have hj : IsIso (g.left.app (W.ι ''ᵁ ⊤)) := W.ι_image_top.symm ▸ hi
    rw [morphismRestrict_appTop]
    infer_instance
  have : IsIso ((Over.forget S).map g) := hg
  exact isIso_of_reflects_iso g (Over.forget S)

set_option backward.isDefEq.respectTransparency false in
theorem affine_reconstruction_conditional
    (glues : relativeSpectrum_gluing.{u}) (represents : relativeSpectrum_represents.{u}) :
    Specs.SchemeFoundations.AffineMorphismCriterion.affine_reconstruction.{u} := by
  intro X S f hf hB
  let T := Over.mk f
  let B : QCAlgebra S := ⟨testAlgebra T, hB⟩
  let P := relativeSpectrum S B
  obtain ⟨G⟩ := glues S B
  refine ⟨represents S B, fun r => ?_⟩
  let g : T ⟶ P := r.homEquiv.symm (𝟙 B.obj)
  change IsIso g
  let a : testAlgebra T ⟶ testAlgebra P := r.homEquiv (𝟙 P)
  have hg : r.homEquiv g = 𝟙 B.obj := r.homEquiv.apply_symm_apply _
  have hga : a ≫ testAlgebraMap g = 𝟙 B.obj := (representedMap r g).symm.trans hg
  obtain ⟨e, he, _⟩ := (relative_spectrum_affine_conditional glues S B).2 G
  obtain ⟨k, hk⟩ := liftAlgebraMap G hf (a ≫ e.hom)
  have hka : testAlgebraMap k = a := by
    apply Under.UnderMorphism.ext
    apply CategoryTheory.Sheaf.hom_ext
    apply TopCat.Sheaf.hom_ext _ _ (affineBasis S)
    intro U
    have := chartSections_isIso G U
    apply (cancel_mono (chartSectionsMap G U)).mp
    have hU := hk U
    change _ = a.right.hom.app (op U.1) ≫ e.hom.right.hom.app (op U.1) at hU
    simpa only [he U] using hU
  have hkg : k ≫ g = 𝟙 P := by
    apply r.homEquiv.injective
    rw [r.homEquiv_comp k g, hg]
    change 𝟙 B.obj ≫ testAlgebraMap k = a
    rwa [Category.id_comp]
  have hgk : testAlgebraMap g ≫ testAlgebraMap k = 𝟙 (testAlgebra P) := by
    have h := congrArg (fun q : P ⟶ P => (testAlgebraFunctor S).map q.op) hkg
    rw [op_comp, (testAlgebraFunctor S).map_comp, op_id, (testAlgebraFunctor S).map_id] at h
    exact h
  exact isIso_of_affineSections g hf (affine_projection G)
    ⟨⟨testAlgebraMap k, hgk, by rw [hka]; exact hga⟩⟩

end

end SchemeFoundations.AffineMorphismCriterion

universe v8_closure_e39c47a97683dca3_u0
theorem _root_.«SchemeFoundations».«AffineMorphismCriterion».«affine_comp» : _root_.«Specs».«SchemeFoundations».«AffineMorphismCriterion».«affine_comp».{v8_closure_e39c47a97683dca3_u0} :=
  @_root_.«SchemeFoundations».«AffineMorphismCriterion».«affine_comp_conditional».{v8_closure_e39c47a97683dca3_u0}
theorem _root_.«SchemeFoundations».«AffineMorphismCriterion».«affine_local_test» : _root_.«Specs».«SchemeFoundations».«AffineMorphismCriterion».«affine_local_test».{v8_closure_e39c47a97683dca3_u0} :=
  @_root_.«SchemeFoundations».«AffineMorphismCriterion».«affine_local_test_conditional».{v8_closure_e39c47a97683dca3_u0}
theorem _root_.«SchemeFoundations».«AffineMorphismCriterion».«affine_pushforward_quasiCoherent» : _root_.«Specs».«SchemeFoundations».«AffineMorphismCriterion».«affine_pushforward_quasiCoherent».{v8_closure_e39c47a97683dca3_u0} :=
  @_root_.«SchemeFoundations».«AffineMorphismCriterion».«affine_pushforward_quasiCoherent_conditional».{v8_closure_e39c47a97683dca3_u0}
theorem _root_.«SchemeFoundations».«AffineMorphismCriterion».«affine_reconstruction» : _root_.«Specs».«SchemeFoundations».«AffineMorphismCriterion».«affine_reconstruction».{v8_closure_e39c47a97683dca3_u0} :=
  @_root_.«SchemeFoundations».«AffineMorphismCriterion».«affine_reconstruction_conditional».{v8_closure_e39c47a97683dca3_u0} (@_root_.«SchemeFoundations».«RelativeSpectrum».«relativeSpectrum_gluing».{v8_closure_e39c47a97683dca3_u0}) (@_root_.«SchemeFoundations».«RelativeSpectrum».«relativeSpectrum_represents».{v8_closure_e39c47a97683dca3_u0})
theorem _root_.«SchemeFoundations».«AffineMorphismCriterion».«affine_restrict» : _root_.«Specs».«SchemeFoundations».«AffineMorphismCriterion».«affine_restrict».{v8_closure_e39c47a97683dca3_u0} :=
  @_root_.«SchemeFoundations».«AffineMorphismCriterion».«affine_restrict_conditional».{v8_closure_e39c47a97683dca3_u0}
theorem _root_.«SchemeFoundations».«AffineMorphismCriterion».«relative_spectrum_affine» : _root_.«Specs».«SchemeFoundations».«AffineMorphismCriterion».«relative_spectrum_affine».{v8_closure_e39c47a97683dca3_u0} :=
  @_root_.«SchemeFoundations».«AffineMorphismCriterion».«relative_spectrum_affine_conditional».{v8_closure_e39c47a97683dca3_u0} (@_root_.«SchemeFoundations».«RelativeSpectrum».«relativeSpectrum_gluing».{v8_closure_e39c47a97683dca3_u0})
