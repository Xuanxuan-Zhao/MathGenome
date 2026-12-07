import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularEmbeddingSchemeScalarTransport
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.RegularEmbeddingSchemeScalarTransport

open Specs.SchemeFoundations.RegularEmbeddingSchemeScalarTransport
open Specs.SchemeFoundations.DerivedSheafHom (moduleSections)
open SchemeFoundations.DerivedSchemeSections (baseScalars sections)

attribute [local instance] HasDerivedCategory.standard
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

private theorem sectionHomologyUnit_shifted {V W : Type*} [Category* V] [Abelian V] [EnoughInjectives V]
    [Category* W] [Abelian W] (F : V ⥤ W) [F.Additive] {K L : CochainComplex.Plus V}
    {s : ℤ} (f : ShiftedHom K L s) (r t : ℤ) (h : s + r = t) :
    let T := HomologicalComplex.homologyFunctor W (.up ℤ) 0
    let B := DerivedCategory.Plus.homologyFunctor W 0
    let R := F.rightDerivedFunctorPlus
    let a := f.map (CochainComplex.Plus.ι V)
    sectionHomologyUnit F K r ≫ B.shiftMap ((f.map DerivedCategory.Plus.Q).map R) r t h =
      T.shiftMap (a.map (F.mapHomologicalComplex (.up ℤ))) r t h ≫ sectionHomologyUnit F L t := by
  let Q := DerivedCategory.Plus.Q (C := V)
  let P := F.mapCochainComplexPlus
  let R := F.rightDerivedFunctorPlus
  let U := F.rightDerivedFunctorPlusUnit
  let B := DerivedCategory.Plus.homologyFunctor W
  let T := HomologicalComplex.homologyFunctor W (.up ℤ) 0
  let c := DerivedCategory.homologyFunctorFactors W
  let a := f.map (CochainComplex.Plus.ι V)
  have hn := ShiftedHom.map_naturality f U
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] at hn
  rw [ShiftedHom.comp_map, ShiftedHom.comp_map] at hn
  have hm := congrArg (fun g => (B 0).shiftMap g r t h) hn
  rw [Functor.shiftMap_comp, Functor.shiftMap_comp'] at hm
  change (B 0).shiftMap ((f.map P).map (DerivedCategory.Plus.Q (C := W))) r t h ≫ (B t).map (U.app L) =
    (B r).map (U.app K) ≫ (B 0).shiftMap ((f.map Q).map R) r t h at hm
  simp only [sectionHomologyUnit, Category.assoc]
  rw [← hm]
  let j := CochainComplex.Plus.ι W
  let j₀ := DerivedCategory.Plus.ι (C := W)
  let q := DerivedCategory.Plus.Q (C := W)
  let q₀ := DerivedCategory.Q (C := W)
  have hnP := ShiftedHom.map_naturality f F.mapCochainComplexPlusCompι.hom
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map, ShiftedHom.comp_map] at hnP
  change (f.map P).map j ≫ (shiftFunctor _ s).map (𝟙 (j.obj (P.obj L))) =
    𝟙 (j.obj (P.obj K)) ≫ a.map (F.mapHomologicalComplex (.up ℤ)) at hnP
  have hiP : (shiftFunctor (CochainComplex W ℤ) s).map (𝟙 (j.obj (P.obj L))) = 𝟙 _ :=
    (shiftFunctor (CochainComplex W ℤ) s).map_id _
  erw [hiP, Category.comp_id, Category.id_comp] at hnP
  have hnQ := ShiftedHom.map_naturality (f.map P) (DerivedCategory.Plus.QCompιIso W).hom
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map, ShiftedHom.comp_map] at hnQ
  change ((f.map P).map q).map j₀ ≫ (shiftFunctor _ s).map (𝟙 (q₀.obj (P.obj L).obj)) =
    𝟙 (q₀.obj (P.obj K).obj) ≫ ((f.map P).map j).map q₀ at hnQ
  have hiQ : (shiftFunctor (DerivedCategory W) s).map (𝟙 (q₀.obj (P.obj L).obj)) = 𝟙 _ :=
    (shiftFunctor (DerivedCategory W) s).map_id _
  erw [hiQ, Category.comp_id, Category.id_comp, hnP] at hnQ
  have hh := DerivedCategory.shiftMap_homologyFunctor_map_Q
    (a.map (F.mapHomologicalComplex (.up ℤ))) r t h
  rw [← hnQ] at hh
  have hplus (k : ShiftedHom (q.obj (P.obj K)) (q.obj (P.obj L)) s) :
      (DerivedCategory.homologyFunctor W 0).shiftMap (k.map j₀) r t h =
        (B 0).shiftMap k r t h := by
    simp [Functor.shiftMap, ShiftedHom.map, Functor.shiftIso]
    let L₀ := DerivedCategory.homologyFunctor W
    let v := (L₀ r).map ((j₀.commShiftIso s).hom.app (q.obj (P.obj L))) ≫
      ((L₀ 0).shiftIso s r t h).hom.app (q.obj (P.obj L)).obj
    change (L₀ r).map k.hom ≫ v = (L₀ r).map k.hom ≫ 𝟙 _ ≫ v
    rw [Category.id_comp]
  rw [hplus] at hh
  rw [hh]
  erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc]

/-- Reindex the section unit on both sides of a map between shifted complexes. -/
private theorem sectionHomologyUnit_betweenShifts {V W : Type*}
    [Category* V] [Abelian V] [EnoughInjectives V] [Category* W] [Abelian W]
    (F : V ⥤ W) [F.Additive] {K L : CochainComplex.Plus V}
    (n d r s t : ℤ) (hs : n + r = s) (ht : d + r = t)
    (g : K⟦n⟧ ⟶ L⟦d⟧) :
    let Q := DerivedCategory.Plus.Q (C := V)
    let R := F.rightDerivedFunctorPlus
    let B := DerivedCategory.Plus.homologyFunctor W
    let T := HomologicalComplex.homologyFunctor W (.up ℤ) 0
    let j := CochainComplex.Plus.ι V
    let F₀ := F.mapHomologicalComplex (.up ℤ)
    let σ : ShiftedHom ((Q.obj K)⟦n⟧) (Q.obj L) d :=
      (Q.commShiftIso n).inv.app K ≫ (show ShiftedHom (K⟦n⟧) L d from g).map Q
    let ψ : ShiftedHom ((F₀.obj K.obj)⟦n⟧) (F₀.obj L.obj) d :=
      ((j ⋙ F₀).commShiftIso n).inv.app K ≫
        ((show ShiftedHom (K⟦n⟧) L d from g).map j).map F₀
    sectionHomologyUnit F K s ≫ ((B 0).shiftIso n r s hs).inv.app (R.obj (Q.obj K)) ≫
        (B 0).shiftMap ((R.commShiftIso n).inv.app (Q.obj K) ≫ σ.map R) r t ht =
      (T.shiftIso n r s hs).inv.app (F₀.obj K.obj) ≫ T.shiftMap ψ r t ht ≫ sectionHomologyUnit F L t := by
  let Q := DerivedCategory.Plus.Q (C := V)
  let R := F.rightDerivedFunctorPlus
  let B := DerivedCategory.Plus.homologyFunctor W 0
  let j := CochainComplex.Plus.ι V
  let F₀ := F.mapHomologicalComplex (.up ℤ)
  let T := HomologicalComplex.homologyFunctor W (.up ℤ) 0
  let u : ShiftedHom (K⟦n⟧) K n := 𝟙 _
  let v : ShiftedHom (K⟦n⟧) L d := g
  let α := (B.shift r).map (((Q ⋙ R).commShiftIso n).hom.app K) ≫
    (B.shiftIso n r s hs).hom.app (R.obj (Q.obj K))
  let α' := (B.shiftIso n r s hs).inv.app (R.obj (Q.obj K)) ≫
    (B.shift r).map (((Q ⋙ R).commShiftIso n).inv.app K)
  let β := (T.shift r).map (((j ⋙ F₀).commShiftIso n).hom.app K) ≫
    (T.shiftIso n r s hs).hom.app (F₀.obj K.obj)
  let β' := (T.shiftIso n r s hs).inv.app (F₀.obj K.obj) ≫
    (T.shift r).map (((j ⋙ F₀).commShiftIso n).inv.app K)
  have hα : α ≫ α' = 𝟙 _ := by
    simp [α, α', ← Functor.map_comp]
  have hβ : β' ≫ β = 𝟙 _ := by
    simp only [β, β', Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
    erw [(T.shift r).map_id, Category.id_comp, Iso.inv_hom_id_app]
  have hu : sectionHomologyUnit F (K⟦n⟧) r ≫ α = β ≫ sectionHomologyUnit F K s := by
    have h := sectionHomologyUnit_shifted F u r s hs
    have hQ : Q.map u = 𝟙 (Q.obj (K⟦n⟧)) := Q.map_id _
    have hj : j.map u = 𝟙 (j.obj (K⟦n⟧)) := j.map_id _
    have hR : R.map (𝟙 (Q.obj (K⟦n⟧))) = 𝟙 (R.obj (Q.obj (K⟦n⟧))) := R.map_id _
    have h₀ : F₀.map (𝟙 (j.obj (K⟦n⟧))) = 𝟙 (F₀.obj (j.obj (K⟦n⟧))) := F₀.map_id _
    simp only [Functor.shiftMap, ShiftedHom.map, Functor.map_comp, Category.assoc] at h
    erw [hQ, hj, hR, h₀, (B.shift r).map_id, (T.shift r).map_id, Category.id_comp,
      Category.id_comp] at h
    simpa only [α, β, Functor.commShiftIso_comp_hom_app, Functor.comp_obj,
      Functor.map_comp, Category.assoc] using! h
  have hv := sectionHomologyUnit_shifted F v r t ht
  have hh : sectionHomologyUnit F K s ≫ α' = β' ≫ sectionHomologyUnit F (K⟦n⟧) r := by
    have h := congrArg (fun f => β' ≫ f ≫ α') hu
    simp only [Category.assoc, hα, reassoc_of% hβ] at h
    erw [Category.comp_id] at h
    exact h.symm
  change sectionHomologyUnit F K s ≫ (B.shiftIso n r s hs).inv.app _ ≫
      B.shiftMap ((R.commShiftIso n).inv.app _ ≫
        (show ShiftedHom ((Q.obj K)⟦n⟧) (Q.obj L) d from
          (Q.commShiftIso n).inv.app K ≫ v.map Q).map R) r t ht = _
  simp only [ShiftedHom.map, Functor.shiftMap, Functor.map_comp, Category.assoc,
    Functor.commShiftIso_comp_inv_app, Functor.comp_obj] at hv ⊢
  have hh' := reassoc_of% hh
  simp only [α', β', Functor.commShiftIso_comp_inv_app, Functor.comp_obj, Functor.map_comp,
    Category.assoc] at hh'
  rw [hh', hv]
  rfl

private def shiftShortComplexMap {V : Type*} [Category* V] [Abelian V]
    {K L : CochainComplex V ℤ} {n d r s t : ℤ} (hs : n + r = s) (ht : d + r = t)
    (g : K⟦n⟧ ⟶ L⟦d⟧) : K.sc s ⟶ L.sc t :=
  (CochainComplex.shiftShortComplexFunctorIso V n r s hs).inv.app K ≫
    (HomologicalComplex.shortComplexFunctor V (.up ℤ) r).map g ≫
      (CochainComplex.shiftShortComplexFunctorIso V d r t ht).hom.app L

private theorem shiftShortComplexMap_component {V : Type*} [Category* V] [Abelian V]
    {K L : CochainComplex V ℤ} {n d r s t : ℤ} (hs : n + r = s) (ht : d + r = t)
    (g : K⟦n⟧ ⟶ L⟦d⟧) :
    (shiftShortComplexMap hs ht g).τ₂ =
      (K.shiftFunctorObjXIso n r s (by omega)).inv ≫
        g.f r ≫ (L.shiftFunctorObjXIso d r t (by omega)).hom := by
  rfl

private theorem shiftShortComplexMap_homology {V : Type*} [Category* V] [Abelian V]
    {K L : CochainComplex V ℤ} {n d r s t : ℤ} (hs : n + r = s) (ht : d + r = t)
    (g : K⟦n⟧ ⟶ L⟦d⟧) :
    let H₀ := HomologicalComplex.homologyFunctor V (.up ℤ) 0
    ShortComplex.homologyMap (shiftShortComplexMap hs ht g) =
      (H₀.shiftIso n r s hs).inv.app K ≫ H₀.shiftMap g r t ht := by
  simp only [shiftShortComplexMap, ShortComplex.homologyMap_comp, Functor.shiftMap,
    Functor.shiftIso, Functor.ShiftSequence.shiftIso, CochainComplex.ShiftSequence.shiftIso_hom_app,
    CochainComplex.ShiftSequence.shiftIso_inv_app]
  rfl

private theorem mapBetweenShifts_comp {V W Y : Type*} [Category* V] [Category* W] [Category* Y]
    [HasShift V ℤ] [HasShift W ℤ] [HasShift Y ℤ]
    (F : V ⥤ W) (G : W ⥤ Y) [F.CommShift ℤ] [G.CommShift ℤ]
    {K L : V} {n d : ℤ} (f : K⟦n⟧ ⟶ L⟦d⟧) :
    mapBetweenShifts (F ⋙ G) f = mapBetweenShifts G (mapBetweenShifts F f) := by
  simp only [mapBetweenShifts, Functor.commShiftIso_comp_hom_app,
    Functor.commShiftIso_comp_inv_app, Functor.comp_map, Functor.comp_obj, Functor.map_comp,
    Category.assoc]

private theorem reindexedHomologyMap_sandwich {V W : Type*} [Category* V] [Category* W]
    [HasShift V ℤ] (H : V ⥤ W) [H.ShiftSequence ℤ] {K K' L L' : V} {n d r s b : ℤ}
    (hs : n + r = s) (hb : d + r = b) (f : K⟦n⟧ ⟶ L⟦d⟧)
    (a : K' ⟶ K) (c : L ⟶ L') :
    reindexedHomologyMap H hs hb ((shiftFunctor V n).map a ≫ f ≫ (shiftFunctor V d).map c) =
      (H.shift s).map a ≫ reindexedHomologyMap H hs hb f ≫ (H.shift b).map c := by
  simp only [reindexedHomologyMap, Functor.map_comp, Category.assoc,
    ← H.shiftIso_inv_naturality_assoc, H.shiftIso_hom_naturality]

private theorem reindexedHomologyMap_comp {V W Y : Type*} [Category* V] [Category* W]
    [Category* Y] [HasShift V ℤ] [HasShift W ℤ]
    (F : V ⥤ W) [F.CommShift ℤ] (H : W ⥤ Y) [H.ShiftSequence ℤ]
    {K L : V} {n d r s b : ℤ} (hs : n + r = s) (hb : d + r = b)
    (f : K⟦n⟧ ⟶ L⟦d⟧) :
    reindexedHomologyMap (F ⋙ H) hs hb f =
      reindexedHomologyMap H hs hb (mapBetweenShifts F f) := by
  have e (i j k : ℤ) (h : i + j = k) :
      (F ⋙ H).shiftIso i j k h =
        (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight (F.commShiftIso i) _ ≪≫
          Functor.associator _ _ _ ≪≫ isoWhiskerLeft F (H.shiftIso i j k h) := rfl
  dsimp only [reindexedHomologyMap]
  rw [e n r s hs, e d r b hb]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, isoWhiskerLeft_hom,
    isoWhiskerLeft_inv, isoWhiskerRight_hom, isoWhiskerRight_inv, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, Category.assoc, mapBetweenShifts, Functor.map_comp]
  erw [Category.id_comp]
  rfl

private theorem mapBetweenShifts_sandwich {V W : Type*} [Category* V] [Category* W]
    [HasShift V ℤ] [HasShift W ℤ] (F : V ⥤ W) [F.CommShift ℤ]
    {K K' L L' : V} {n d : ℤ} (f : K⟦n⟧ ⟶ L⟦d⟧) (a : K' ⟶ K) (c : L ⟶ L') :
    mapBetweenShifts F ((shiftFunctor V n).map a ≫ f ≫ (shiftFunctor V d).map c) =
      (shiftFunctor W n).map (F.map a) ≫ mapBetweenShifts F f ≫
        (shiftFunctor W d).map (F.map c) := by
  simp only [mapBetweenShifts, Functor.map_comp, Category.assoc,
    Functor.commShiftIso_inv_naturality_assoc]
  rw [F.commShiftIso_hom_naturality]

private theorem sectionHomologyUnit_reindexed {V W : Type*} [Category* V] [Abelian V]
    [EnoughInjectives V] [Category* W] [Abelian W]
    (F : V ⥤ W) [F.Additive] {K L : CochainComplex.Plus V}
    {n d r s b : ℤ} (hs : n + r = s) (hb : d + r = b) (g : K⟦n⟧ ⟶ L⟦d⟧) :
    let F₀ := F.mapHomologicalComplex (.up ℤ)
    let R := F.rightDerivedFunctorPlus
    let H := DerivedCategory.Plus.homologyFunctor W 0
    let h := HomologicalComplex.homologyFunctor W (.up ℤ) 0
    sectionHomologyUnit F K s ≫ reindexedHomologyMap (R ⋙ H) hs hb
      (mapBetweenShifts DerivedCategory.Plus.Q g) =
      reindexedHomologyMap h hs hb (mapBetweenShifts (CochainComplex.Plus.ι V ⋙ F₀) g) ≫
        sectionHomologyUnit F L b := by
  dsimp only
  rw [reindexedHomologyMap_comp, mapBetweenShifts_comp]
  simpa only [reindexedHomologyMap, mapBetweenShifts, Functor.shiftMap, ShiftedHom.map,
    Functor.commShiftIso_comp_inv_app, Functor.comp_obj, Functor.map_comp, Category.assoc] using!
    sectionHomologyUnit_betweenShifts F n d r s b hs hb g

/-- The scalar cycle map on the section complex is obtained termwise. -/
private theorem reindexedSectionMap_component {V W : Type*} [Category* V] [Abelian V]
    [Category* W] [Abelian W] (F : V ⥤ W) [F.Additive]
    {K L : CochainComplex V ℤ} {n d r s b : ℤ}
    (hs : n + r = s) (hb : d + r = b) (g : K⟦n⟧ ⟶ L⟦d⟧) :
    (shiftShortComplexMap hs hb (mapBetweenShifts (F.mapHomologicalComplex (.up ℤ)) g)).τ₂ =
      F.map (shiftShortComplexMap hs hb g).τ₂ := by
  rw [shiftShortComplexMap_component, shiftShortComplexMap_component]
  obtain rfl : s = r + n := by omega
  obtain rfl : b = r + d := by omega
  simp only [mapBetweenShifts, HomologicalComplex.comp_f,
    CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
    Iso.refl_inv, Functor.mapHomologicalComplex_commShiftIso_hom_app_f,
    Functor.mapHomologicalComplex_commShiftIso_inv_app_f,
    Functor.mapHomologicalComplex_map_f, Category.assoc]
  erw [Category.id_comp, Category.comp_id, Category.comp_id, Category.id_comp, Category.comp_id]
  erw [Category.id_comp]


private theorem reindexedHomologyMap_of_compatibility
    {V W Y : Type*} [Category* V] [Category* W] [Category* Y]
    [HasShift V ℤ] [HasShift W ℤ]
    (F : V ⥤ W) [F.CommShift ℤ] (H : W ⥤ Y) [H.ShiftSequence ℤ]
    {A B K L : V} (e : A ≅ K) (a : B ⟶ L) {n d r s b : ℤ}
    (hs : n + r = s) (hb : d + r = b) (σ : A⟦n⟧ ⟶ B⟦d⟧) (τ : K⟦n⟧ ⟶ L⟦d⟧)
    (h : σ ≫ (shiftFunctor V d).map a = (shiftFunctor V n).map e.hom ≫ τ) :
    (H.shift s).map (F.map e.inv) ≫ reindexedHomologyMap H hs hb (mapBetweenShifts F σ) ≫
        (H.shift b).map (F.map a) =
      reindexedHomologyMap H hs hb (mapBetweenShifts F τ) := by
  have hτ : (shiftFunctor V n).map e.inv ≫ σ ≫ (shiftFunctor V d).map a = τ := by
    rw [h, ← Functor.map_comp_assoc, e.inv_hom_id, (shiftFunctor V n).map_id, Category.id_comp]
  rw [← hτ, mapBetweenShifts_sandwich, reindexedHomologyMap_sandwich]

private theorem derivedSectionTransport {V W : Type*}
    [Category* V] [Abelian V] [EnoughInjectives V] [Category* W] [Abelian W]
    (F : V ⥤ W) [F.Additive]
    {K L : CochainComplex.Plus V} {A B : DerivedCategory.Plus V}
    (e : A ≅ DerivedCategory.Plus.Q.obj K) (a : B ⟶ DerivedCategory.Plus.Q.obj L)
    {n d r s b : ℤ} (hs : n + r = s) (hb : d + r = b)
    (σ : A⟦n⟧ ⟶ B⟦d⟧) (ψ : K⟦n⟧ ⟶ L⟦d⟧)
    (compatibility : σ ≫ (shiftFunctor _ d).map a =
      (shiftFunctor _ n).map e.hom ≫ mapBetweenShifts DerivedCategory.Plus.Q ψ) :
    let R := F.rightDerivedFunctorPlus
    let Z₁ := R ⋙ DerivedCategory.Plus.ι
    let H := DerivedCategory.homologyFunctor W
    let Hplus := DerivedCategory.Plus.homologyFunctor W
    sectionHomologyUnit F K s ≫ (H s).map (Z₁.map e.inv) ≫
        reindexedHomologyMap (H 0) hs hb (mapBetweenShifts Z₁ σ) ≫
          (Hplus b).map (R.map a) =
      ShortComplex.homologyMap (shiftShortComplexMap hs hb
        (mapBetweenShifts (CochainComplex.Plus.ι V ⋙ F.mapHomologicalComplex (.up ℤ)) ψ)) ≫
          sectionHomologyUnit F L b := by
  let R := F.rightDerivedFunctorPlus
  let j := DerivedCategory.Plus.ι (C := W)
  let Z₁ := R ⋙ j
  let H := DerivedCategory.homologyFunctor W
  let Hplus := DerivedCategory.Plus.homologyFunctor W
  let τ := mapBetweenShifts DerivedCategory.Plus.Q ψ
  have h :=
    reindexedHomologyMap_of_compatibility Z₁ (H 0) e a hs hb σ τ compatibility
  change (H s).map (Z₁.map e.inv) ≫ reindexedHomologyMap (H 0) hs hb
    (mapBetweenShifts Z₁ σ) ≫ (Hplus b).map (R.map a) = _ at h
  have hτ :
      reindexedHomologyMap (R ⋙ Hplus 0) hs hb τ =
        reindexedHomologyMap (H 0) hs hb (mapBetweenShifts Z₁ τ) := by
    rw [reindexedHomologyMap_comp R, mapBetweenShifts_comp R j]
    exact reindexedHomologyMap_comp j (H 0) hs hb (mapBetweenShifts R τ)
  dsimp only
  rw [h, ← hτ, shiftShortComplexMap_homology]
  exact sectionHomologyUnit_reindexed F hs hb ψ

private theorem mapCyclesIso_inv_homologyπ {V W : Type*} [Category* V] [Abelian V]
    [Category* W] [Abelian W] (F : V ⥤ W) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (C : ShortComplex V) :
    (C.mapCyclesIso F).inv ≫ (C.map F).homologyπ =
      F.map C.homologyπ ≫ (C.mapHomologyIso F).inv := by
  have h : (C.map F).homologyπ ≫ (C.mapHomologyIso F).hom =
      (C.mapCyclesIso F).hom ≫ F.map C.homologyπ := by
    let c := C.homologyData.left
    have hπ : C.homologyπ = c.cyclesIso.hom ≫ c.π := by
      have hc : c.homologyIso.hom = 𝟙 _ := by
        change (C.leftHomologyIso.symm ≪≫ C.leftHomologyIso).hom = 𝟙 _
        simp
      simpa only [hc, Category.comp_id] using c.homologyπ_comp_homologyIso_hom C
    have hi : (c.map F).cyclesIso.hom = (C.mapCyclesIso F).hom ≫ F.map c.cyclesIso.hom := by
      apply (cancel_mono (F.map c.i)).1
      rw [Category.assoc, ← Functor.map_comp, ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i,
        ShortComplex.mapCyclesIso_hom_iCycles]
      exact (c.map F).cyclesIso_hom_comp_i
    change (C.map F).homologyπ ≫ (c.map F).homologyIso.hom = _
    rw [(c.map F).homologyπ_comp_homologyIso_hom, hi, hπ, Functor.map_comp, Category.assoc]
    rfl
  apply (cancel_mono (C.mapHomologyIso F).hom).mp
  rw [Category.assoc, h, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem restrictScalarsCycle {R S : Type u} [Ring R] [Ring S] (ρ : R →+* S)
    (C : ShortComplex (ModuleCat.{u} S)) (D : ShortComplex (ModuleCat.{u} R))
    (f : C.map (ModuleCat.restrictScalars ρ) ⟶ D)
    {g : (ModuleCat.restrictScalars ρ).obj C.X₂ ⟶ D.X₂}
    (hg : f.τ₂ = g) (z : C.cycles) :
    ∃ z' : D.cycles, D.iCycles z' = g (C.iCycles z) ∧
      ShortComplex.homologyMap f ((C.mapHomologyIso (ModuleCat.restrictScalars ρ)).inv
        (C.homologyπ z)) = D.homologyπ z' := by
  let F := ModuleCat.restrictScalars.{u} ρ
  let c := (C.mapCyclesIso F).inv z
  refine ⟨ShortComplex.cyclesMap f c, ?_, ?_⟩
  · have h : (C.mapCyclesIso F).inv ≫ (C.map F).iCycles = F.map C.iCycles := by
      rw [← ShortComplex.mapCyclesIso_hom_iCycles, Iso.inv_hom_id_assoc]
    have hc : (C.map F).iCycles c = C.iCycles z := ConcreteCategory.congr_hom h z
    rw [← hg, ← hc]
    exact ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i f) c
  · have hc : (C.map F).homologyπ c =
        (C.mapHomologyIso F).inv (C.homologyπ z) :=
      ConcreteCategory.congr_hom (mapCyclesIso_inv_homologyπ F C) z
    rw [← hc]
    simpa only [ConcreteCategory.comp_apply] using
      ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality f) c


theorem transportSectionCycle : transportSectionCycleType.{u} := by
  intro k _ X q K L A B e a n d r s b hs hb σ ψ compatibility
  dsimp only
  intro z
  let C := (moduleSections (⊤ : X.Opens)).obj K.obj
  let S := baseScalars q ⊤
  letI : S.Additive := by unfold S baseScalars; infer_instance
  letI : PreservesFiniteLimits S := by unfold S baseScalars; infer_instance
  letI : PreservesFiniteColimits S := by unfold S baseScalars; infer_instance
  let F := sections (⊤ : X.Opens) ⋙ S
  letI : F.Additive := by unfold F; infer_instance
  let F₀ := F.mapHomologicalComplex (.up ℤ)
  let j := CochainComplex.Plus.ι X.Modules
  let targetComplex := F₀.obj L.obj
  let f := shiftShortComplexMap hs hb (mapBetweenShifts (j ⋙ F₀) ψ)
  let ψ₀ := mapBetweenShifts j ψ
  have hf : f.τ₂ = F.map (shiftShortComplexMap hs hb ψ₀).τ₂ := by
    dsimp only [f, ψ₀]
    rw [mapBetweenShifts_comp]
    exact reindexedSectionMap_component F hs hb (mapBetweenShifts j ψ)
  have hf' : f.τ₂ = F.map ((K.obj.shiftFunctorObjXIso n r s (by omega)).inv ≫ ψ₀.f r ≫
      (L.obj.shiftFunctorObjXIso d r b (by omega)).hom) :=
    hf.trans (congrArg (fun g => F.map g) (shiftShortComplexMap_component hs hb ψ₀))
  let ρ := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ q.appLE ⊤ (⊤ : X.Opens) le_top).hom
  obtain ⟨z', hMiddle, hClass⟩ := restrictScalarsCycle ρ (C.sc s) (targetComplex.sc b) f hf' z
  refine ⟨z', hMiddle, ?_⟩
  · let R := F.rightDerivedFunctorPlus
    let Z₁ := R ⋙ DerivedCategory.Plus.ι
    letI : Z₁.CommShift ℤ := by unfold Z₁ R; infer_instance
    let H := DerivedCategory.homologyFunctor (ModuleCat.{u} k)
    let Hplus := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} k)
    let x := ((C.sc s).mapHomologyIso S).inv (C.homologyπ s z)
    change ShortComplex.homologyMap f x = targetComplex.homologyπ b z' at hClass
    have h := derivedSectionTransport F e a hs hb σ ψ compatibility
    change ((sectionHomologyUnit F K s ≫ (H s).map (Z₁.map e.inv) ≫
        reindexedHomologyMap (H 0) hs hb (mapBetweenShifts Z₁ σ) ≫
          (Hplus b).map (R.map a)) : _ ⟶ _) x = _
    have hx := ConcreteCategory.congr_hom h x
    change _ = (sectionHomologyUnit F L b) (ShortComplex.homologyMap f x) at hx
    rw [hClass] at hx
    exact hx

end SchemeFoundations.RegularEmbeddingSchemeScalarTransport
