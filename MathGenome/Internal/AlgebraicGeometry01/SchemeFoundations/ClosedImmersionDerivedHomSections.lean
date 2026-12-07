import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClosedImmersionDerivedHomSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomCochains

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CochainComplex.HomComplex
open Specs.SchemeFoundations.DerivedSheafHom
open Specs.SchemeFoundations.ClosedImmersionDerivedHomSections
open SchemeFoundations.LineBundleSpecs (HomOn homToSheaf internalHom)

universe u

namespace SchemeFoundations.ClosedImmersionDerivedHomSections

attribute [local instance] HasDerivedCategory.standard

set_option linter.style.haveILetI false

-- The two ordinary Hom complexes can live over different schemes.
private lemma homologyMap_class {X Z : Scheme.{u}} {K L : Complex X} {K' L' : Complex Z} {r n : ℤ}
    (f : (CochainComplex.HomComplex K L).sc r ⟶ (CochainComplex.HomComplex K' L').sc n)
    (x : Cocycle K L r) (y : Cocycle K' L' n)
    (hy : f.τ₂ x.1 = y.1) :
    ShortComplex.homologyMap f ((homologyAddEquiv K L r).symm (CohomologyClass.mk x)) =
      (homologyAddEquiv K' L' n).symm (CohomologyClass.mk y) := by
  let source := leftHomologyData K L r
  let target := leftHomologyData K' L' n
  let γ := ShortComplex.leftHomologyMapData f source target
  have hcycle : γ.φK x = y := by
    apply Cocycle.ext
    exact (congrArg (fun k => k x) γ.commi).trans hy
  have hclass : γ.φH (source.π x) = target.π y :=
    (congrArg (fun k => k x) γ.commπ).trans (congrArg (fun z => target.π z) hcycle)
  change ShortComplex.homologyMap f (source.homologyIso.inv (source.π x)) =
    target.homologyIso.inv (target.π y)
  rw [γ.homologyMap_eq]
  change target.homologyIso.inv
    (γ.φH (source.homologyIso.hom (source.homologyIso.inv (source.π x)))) = _
  rw [source.homologyIso.inv_hom_id_apply, hclass]

private lemma restrict_app {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    {M N : X.Modules} (k : M ⟶ N) (V : Y.Opens) (y : Γ(M.restrict f, V)) :
    (N.restrictAppIso f V).hom (((Scheme.Modules.restrictFunctor f).map k).app V y) =
      k.app (f ''ᵁ V) ((M.restrictAppIso f V).hom y) := rfl

private lemma homToSheaf_injective {X : Scheme.{u}} (M N : X.Modules) (U : X.Opens) :
    Function.Injective ((homToSheaf M N).app (op U)) := by
  letI := SchemeFoundations.LineBundles.homSections X M N
  let E := PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)
  exact (E.mapIso (asIso (homToSheaf M N))).toLinearEquiv.injective

private lemma topComponent {X : Scheme.{u}} {H : InternalMaps.{u}} (S : SignedModel H)
    {A B : Complex X} {r : ℤ} (t : Triplet r)
    (x : Γ((totalObj S A B).X r, (⊤ : X.Opens))) (z : Cochain A B r)
    (hz : (S.sectionIso (⊤ : X.Opens) A B).hom.f r x = z.map (onOpen ⊤))
    (v : HomOn (A.X t.p) (B.X t.q) ⊤)
    (hv : (projection S A B t).app ⊤ x = (homToSheaf _ _).app (op ⊤) v)
    (W : Over (⊤ : X.Opens)) (s : Γ(A.X t.p, W.left)) :
    v.val.apply W s = (z.v t.p t.q t.hpq).app W.left s := by
  obtain ⟨w, hw, h⟩ := S.section_component (⊤ : X.Opens) A B r t x
  have hvw : v = w := homToSheaf_injective _ _ _ (hv.symm.trans hw)
  subst w
  let U : X.Opens := ⊤
  have he (V : U.toScheme.Opens) (s : Γ(A.X t.p, U.ι ''ᵁ V)) :
      v.val.apply (Over.mk (homOfLE (U.ι_image_le V))) s =
        (z.v t.p t.q t.hpq).app (U.ι ''ᵁ V) s := by
    let eA := (A.X t.p).restrictAppIso U.ι V
    let eB := (B.X t.q).restrictAppIso U.ι V
    have hs := h V (eA.inv s)
    rw [hz, Cochain.map_v] at hs
    have hs' := congrArg (fun y => eB.hom y) hs
    change _ = eB.hom (eB.inv (v.val.apply (Over.mk (homOfLE (U.ι_image_le V))) (eA.hom (eA.inv s)))) at hs'
    rw [restrict_app] at hs'
    simpa only [eA, eB, Iso.inv_hom_id_apply] using hs'.symm
  have hsur : Function.Surjective (fun V : U.toScheme.Opens => U.ι ''ᵁ V) := by
    intro W
    refine ⟨U.ι ⁻¹ᵁ W, ?_⟩
    simp [Scheme.Hom.image_preimage_eq_opensRange_inf, U]
  rcases W with ⟨W, w⟩
  obtain ⟨V, rfl⟩ := hsur W
  exact he V s

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
private lemma cochainCounitOnSections {Z X : Scheme.{u}} {i : Z ⟶ X}
    {R : X.Modules ⥤ Z.Modules} [R.Additive] (adj : push i ⊣ R)
    {H : InternalMaps.{u}} (S : SignedModel H) (I : Complex X) (B : Complex Z)
    (e : ∀ (M : Z.Modules) (N : X.Modules),
      internalHom ((push i).obj M) N ≅ (push i).obj (internalHom M (R.obj N)))
    (he : CounitOnSections adj e)
    (r : ℤ) (z : Cochain B ((rightComplex R).obj I) r)
    (c : totalObj S ((pushComplex i).obj B) I ≅
      (pushComplex i).obj (totalObj S B ((rightComplex R).obj I)))
    (hc : ∀ (s : ℤ) (t : Triplet s),
      c.hom.f s ≫ (push i).map (projection S B ((rightComplex R).obj I) t) =
        projection S ((pushComplex i).obj B) I t ≫ (e (B.X t.p) (I.X t.q)).hom)
    (g : (topSections X).obj ((pushComplex i).obj (totalObj S B ((rightComplex R).obj I))) ≅
      (topSections Z).obj (totalObj S B ((rightComplex R).obj I)))
    (hg : ∀ n x, g.hom.f n x = (totalObj S B ((rightComplex R).obj I) |>.X n).presheaf.map
      (eqToHom (show (⊤ : Z.Opens) = i ⁻¹ᵁ (⊤ : X.Opens) by simp)).op x)
    (x : Γ((totalObj S ((pushComplex i).obj B) I).X r, (⊤ : X.Opens)))
    (hz : (S.sectionIso (⊤ : Z.Opens) B ((rightComplex R).obj I)).hom.f r
        (g.hom.f r ((c.hom.f r).app ⊤ x)) = z.map (onOpen ⊤)) :
    (S.sectionIso (⊤ : X.Opens) ((pushComplex i).obj B) I).hom.f r x =
      ((z.map (push i)).comp (Cochain.ofHom (complexCounit adj I)) (add_zero r)).map
        (onOpen ⊤) := by
  let A := (pushComplex i).obj B
  let J := (rightComplex R).obj I
  let K := totalObj S B J
  let U : X.Opens := ⊤
  let UZ : Z.Opens := ⊤
  let j : UZ ⟶ i ⁻¹ᵁ U := eqToHom (by simp [U, UZ])
  let y := g.hom.f r ((c.hom.f r).app U x)
  have hy : y = (K.X r).presheaf.map j.op ((c.hom.f r).app U x) := hg r _
  apply Cochain.ext
  intro p q hpq
  let t : Triplet r := ⟨p, q, hpq⟩
  obtain ⟨v, hv, hvapp⟩ := S.section_component U A I r t x
  obtain ⟨w, hw, hfactor⟩ := he (B.X p) (I.X q) U v
  let k := projection S B J t
  have heval : k.app (i ⁻¹ᵁ U) ((c.hom.f r).app U x) =
      (homToSheaf _ _).app (op (i ⁻¹ᵁ U)) w := by
    have h := congrArg (fun f : (totalObj S A I).X r ⟶
      (push i).obj (internalHom (B.X p) (J.X q)) => f.app U x) (hc r t)
    change k.app (i ⁻¹ᵁ U) ((c.hom.f r).app U x) =
      (e (B.X p) (I.X q)).hom.app U ((projection S A I t).app U x) at h
    exact h.trans (by rw [hv]; exact hw)
  -- Change the open indexing the section from the inverse image of the top
  -- open to the top open of the source.
  have htop : k.app UZ y = (homToSheaf _ _).app (op UZ) (w.restrict j) := by
    rw [hy]
    have hn := congrArg (fun f => f ((c.hom.f r).app U x)) (k.mapPresheaf.naturality j.op)
    change k.app UZ ((K.X r).presheaf.map j.op ((c.hom.f r).app U x)) =
      (internalHom (B.X p) (J.X q)).presheaf.map j.op
        (k.app (i ⁻¹ᵁ U) ((c.hom.f r).app U x)) at hn
    rw [hn, heval]
    symm
    exact PresheafOfModules.naturality_apply (homToSheaf (B.X p) (J.X q)) j.op w
  apply SheafOfModules.hom_ext
  ext Vop s
  let V : U.toScheme.Opens := Vop.unop
  change (((S.sectionIso U A I).hom.f r x).v p q hpq).app V s =
    ((((z.map (push i)).comp (Cochain.ofHom (complexCounit adj I)) (add_zero r)).map
      (onOpen U)).v p q hpq).app V s
  let W : Over U := Over.mk (homOfLE (U.ι_image_le V))
  let s' := ((A.X p).restrictAppIso U.ι V).hom s
  have hassoc (a : Γ(B.X p, i ⁻¹ᵁ W.left)) :
      w.val.apply (Over.mk ((Opens.map i.base).map W.hom)) a =
        (z.v p q hpq).app (i ⁻¹ᵁ W.left) a := by
    let W' : Over UZ := Over.mk (homOfLE (show i ⁻¹ᵁ W.left ≤ UZ from le_top))
    exact topComponent S t y z hz (w.restrict j) htop W' a
  have hv' := hvapp V s
  change _ = ((I.X q).restrictAppIso U.ι V).inv (v.val.apply W s') at hv'
  rw [hv']
  let iso := (I.X q).restrictAppIso U.ι V
  apply iso.addCommGroupIsoToAddEquiv.injective
  change iso.hom (iso.inv (v.val.apply W s')) = iso.hom _
  rw [iso.inv_hom_id_apply]
  let k₀ : A.X p ⟶ I.X q :=
    ((z.map (push i)).comp (Cochain.ofHom (complexCounit adj I)) (add_zero r)).v p q hpq
  change v.val.apply W s' = k₀.app (U.ι ''ᵁ V) s'
  refine (hfactor W s').symm.trans ?_
  rw [hassoc]
  unfold k₀
  rw [Cochain.comp_zero_cochain_v]
  rfl

private lemma cocycleOfMap {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {A B : CochainComplex C ℤ} {r : ℤ} (f : ShiftedHom A B r) :
    (Cocycle.equivHomShift (f.map (F.mapHomologicalComplex (.up ℤ)))).1 =
      (Cocycle.equivHomShift f).1.map F := by
  ext p q hpq
  subst q
  simp [Cocycle.equivHomShift_apply, Cochain.rightUnshift_v _ _ _ _ _ _ _ (add_zero p),
    CochainComplex.shiftFunctorObjXIso, ShiftedHom.map,
    Functor.mapHomologicalComplex_commShiftIso_eq]

private lemma represents {X : Scheme.{u}} (J : InjectiveComplex X)
    (B : Complex X) (r : ℤ) (v : ShiftedHom (DerivedCategory.Q.obj B) (DerivedCategory.Q.obj J.obj) r) :
    ∃ f : ShiftedHom B J.obj r, f.map DerivedCategory.Q = v := by
  obtain ⟨b, hb⟩ := J.property.1
  haveI (n : ℤ) : Injective (J.obj.X n) := J.property.2 n
  haveI : J.obj.IsKInjective := CochainComplex.isKInjective_of_injective _ b
  let Q := DerivedCategory.Q (C := X.Modules)
  let e := DerivedCategory.quotientCompQhIso X.Modules
  let s := (Q.commShiftIso r).app J.obj
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
      ((HomotopyCategory.quotient X.Modules (.up ℤ)).obj B) (J.obj⟦r⟧)).surjective
    ((e.app B).inv ≫ v ≫ s.inv ≫ (e.app (J.obj⟦r⟧)).hom)
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient X.Modules (.up ℤ)).map_surjective g
  refine ⟨f, ?_⟩
  have hn := e.hom.naturality f
  change Q.map f ≫ (e.app (J.obj⟦r⟧)).hom =
    (e.app B).hom ≫ DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map f) at hn
  have hQ : Q.map f = v ≫ s.inv := by
    apply (cancel_mono (e.app (J.obj⟦r⟧)).hom).1
    refine hn.trans ?_
    rw [hg]
    change (e.app B).hom ≫ (e.app B).inv ≫ v ≫ s.inv ≫ (e.app (J.obj⟦r⟧)).hom = _
    rw [Iso.hom_inv_id_assoc]
    exact (Category.assoc v s.inv (e.app (J.obj⟦r⟧)).hom).symm
  change Q.map f ≫ s.hom = v
  rw [hQ]
  simp

private lemma mapShiftedPostcomp {C D : Type*} [Category C] [Category D]
    [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ]
    {A B K : C} {r : ℤ} (f : ShiftedHom A B r) (g : B ⟶ K) :
    ShiftedHom.map (f ≫ (shiftFunctor C r).map g) F =
      f.map F ≫ (shiftFunctor D r).map (F.map g) := by
  simp [ShiftedHom.map, Functor.commShiftIso_hom_naturality]

private lemma shiftFactors {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {A B : CochainComplex C ℤ} {r : ℤ} (f : ShiftedHom A B r) :
    (f.map DerivedCategory.Q).map F.mapDerivedCategory =
      F.mapDerivedCategoryFactors.hom.app A ≫
        ((f.map (F.mapHomologicalComplex (.up ℤ))).map DerivedCategory.Q) ≫
          (shiftFunctor _ r).map (F.mapDerivedCategoryFactors.inv.app B) := by
  have h := ShiftedHom.map_naturality_2 f F.mapDerivedCategoryFactors
  rw [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, ShiftedHom.comp_map, ShiftedHom.comp_map] at h
  simpa only [Category.assoc] using h.symm

private lemma cocycleMorphism_top {X : Scheme.{u}} (B : BoundedComplex X)
    (I : InjectiveComplex X) (r : ℤ) (f : ShiftedHom B.obj I.obj r) :
    cocycleMorphism ⊤ B I r (Cocycle.equivHomShift (f.map (onOpenComplex ⊤))) =
      topRestrict r (f.map DerivedCategory.Q ≫ (shiftFunctor _ r).map (injectiveQIso I).inv) := by
  change _ = ShiftedHom.map (f.map DerivedCategory.Q ≫
    (shiftFunctor _ r).map (injectiveQIso I).inv) (onOpenDerived ⊤)
  rw [mapShiftedPostcomp, shiftFactors (onOpen (⊤ : X.Opens))]
  simp only [cocycleMorphism, AddEquiv.symm_apply_apply, Iso.trans_inv, Functor.mapIso_inv,
    ShiftedHom.map, Iso.app_hom, Iso.app_inv, Category.assoc]
  let U : X.Opens := ⊤
  let e := (onOpen U).mapDerivedCategoryFactors
  let F := onOpenDerived U
  have hm := (shiftFunctor (DC U.toScheme) r).map_comp (e.inv.app I.obj)
    (F.map (injectiveQIso I).inv)
  erw [hm, Category.assoc]
  rfl

private lemma pushCounitShift {Z X : Scheme.{u}} {i : Z ⟶ X}
    [PreservesFiniteLimits (push i)] [PreservesFiniteColimits (push i)]
    {B J : Complex Z} {K : Complex X} {r : ℤ}
    (f : ShiftedHom B J r) (e : (pushComplex i).obj J ⟶ K) :
    ShiftedHom.map (f.map (pushComplex i) ≫ (shiftFunctor _ r).map e) DerivedCategory.Q =
      (push i).mapDerivedCategoryFactors.inv.app B ≫
        (f.map DerivedCategory.Q).map (push i).mapDerivedCategory ≫
        (shiftFunctor _ r).map ((push i).mapDerivedCategoryFactors.hom.app J ≫
          DerivedCategory.Q.map e) := by
  rw [mapShiftedPostcomp, shiftFactors (push i)]
  let shift := shiftFunctor (DC X) r
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Functor.map_comp]
  rw [← shift.map_comp_assoc, Iso.inv_hom_id_app]
  erw [shift.map_id, Category.id_comp]

set_option maxHeartbeats 1500000 in
/-- The signed closed-pushforward comparison on hypercohomology represents the
derived transpose given by the shifted counit. -/
theorem compares : comparesType.{u} := by
  intro Z X i R _ _ _ adj H S D C I hJ B r e he
  dsimp only
  intro c hc g hg h hh x v hv
  let A := pushBounded i B
  let J := rightInjective R I hJ
  let KX := homModel S A I
  let KZ := homModel S B J
  let XU : X.Opens := ⊤
  let ZU : Z.Opens := ⊤
  obtain ⟨f, hf⟩ := represents J B.obj r v
  let fX : ShiftedHom A.obj I.obj r :=
    f.map (pushComplex i) ≫ (shiftFunctor _ r).map (complexCounit adj I.obj)
  let zZ := Cocycle.equivHomShift (f.map (onOpenComplex ZU))
  let zX := Cocycle.equivHomShift (fX.map (onOpenComplex XU))
  let sX := S.sectionIso XU A.obj I.obj
  let sZ := S.sectionIso ZU B.obj J.obj
  let m := (topSections X).map c.hom ≫ g.hom
  let mIso := (topSections X).mapIso c ≪≫ g
  -- Pull back the source-side cocycle through the signed comparison in
  -- degree r, then identify the resulting ambient cocycle by the counit.
  let b : Γ(KX.X r, XU) := mIso.inv.f r (sZ.inv.f r zZ.1)
  have hb : m.f r b = sZ.inv.f r zZ.1 := by
    have hi := congrArg (fun k => k.f r (sZ.inv.f r zZ.1)) mIso.inv_hom_id
    exact hi
  have hz : sZ.hom.f r (g.hom.f r ((c.hom.f r).app XU b)) =
      (Cocycle.equivHomShift f).1.map (onOpen ZU) := by
    change sZ.hom.f r (m.f r b) = _
    rw [hb]
    exact (congrArg (fun k => k.f r zZ.1) sZ.inv_hom_id).trans (cocycleOfMap (onOpen ZU) f)
  have hbX : sX.hom.f r b = zX.1 := by
    have hsec := cochainCounitOnSections adj S I.obj B.obj e he r
      (Cocycle.equivHomShift f).1 c hc g hg b hz
    change _ = (Cocycle.equivHomShift (fX.map (onOpenComplex XU))).1
    rw [cocycleOfMap]
    unfold fX
    rw [Cocycle.equivHomShift_comp_shift, Cocycle.postcomp_coe, cocycleOfMap (push i) f]
    exact hsec
  let eX := (((moduleSections XU).obj KX).sc r).mapHomologyIso (forget₂ _ AddCommGrpCat)
  let eZ := (((moduleSections ZU).obj KZ).sc r).mapHomologyIso (forget₂ _ AddCommGrpCat)
  let hX := (HomologicalComplex.homologyFunctor AddCommGrpCat (.up ℤ) r).mapIso sX
  let hZ := (HomologicalComplex.homologyFunctor AddCommGrpCat (.up ℤ) r).mapIso sZ
  let qX := (homologyAddEquiv _ _ r).symm (CohomologyClass.mk zX)
  let qZ := (homologyAddEquiv _ _ r).symm (CohomologyClass.mk zZ)
  let aX := (modelAbelianHomology S XU A.obj I.obj r).inv qX
  let aZ := (modelAbelianHomology S ZU B.obj J.obj r).inv qZ
  have hbm : (sX.inv ≫ m ≫ sZ.hom).f r zX.1 = zZ.1 := by
    change sZ.hom.f r (m.f r (sX.inv.f r zX.1)) = zZ.1
    rw [← hbX]
    have hi : sX.inv.f r (sX.hom.f r b) = b :=
      congrArg (fun k => k.f r b) sX.hom_inv_id
    rw [hi, hb]
    exact congrArg (fun k => k.f r zZ.1) sZ.inv_hom_id
  have hclass := homologyMap_class
    ((HomologicalComplex.shortComplexFunctor AddCommGrpCat (.up ℤ) r).map
      (sX.inv ≫ m ≫ sZ.hom)) zX zZ hbm
  change HomologicalComplex.homologyMap (sX.inv ≫ m ≫ sZ.hom) r qX = qZ at hclass
  have htransport :
      eZ.hom (HomologicalComplex.homologyMap m r (eX.inv aX)) = aZ := by
    change eZ.hom (HomologicalComplex.homologyMap m r (eX.inv (eX.hom (hX.inv qX)))) =
      eZ.hom (hZ.inv qZ)
    have hleft : eX.inv (eX.hom (hX.inv qX)) = hX.inv qX :=
      congrArg (fun k => k (hX.inv qX)) eX.hom_inv_id
    rw [hleft]
    congr 1
    apply hZ.addCommGroupIsoToAddEquiv.injective
    change hZ.hom (HomologicalComplex.homologyMap m r (hX.inv qX)) =
      hZ.hom (hZ.inv qZ)
    have hright : hZ.hom (hZ.inv qZ) = qZ := congrArg (fun k => k qZ) hZ.inv_hom_id
    rw [hright]
    change (HomologicalComplex.homologyMap sX.inv r ≫
      HomologicalComplex.homologyMap m r ≫ HomologicalComplex.homologyMap sZ.hom r) qX = qZ
    simpa only [HomologicalComplex.homologyMap_comp] using hclass
  let x' := modelSectionMap D XU A I r aX
  have hx' : h.hom x' = modelSectionMap D ZU B J r aZ := by
    have hmodel := hh aX
    change h.hom x' = modelSectionMap D ZU B J r
      (eZ.hom (HomologicalComplex.homologyMap m r (eX.inv aX))) at hmodel
    rwa [htransport] at hmodel
  have hZcomp := C.onCocycle ZU B J r zZ
  change C.comparison ZU ((boundedQ Z).obj B) ((injectiveQ Z).obj J) r
    (modelSectionMap D ZU B J r aZ) = cocycleMorphism ZU B J r zZ at hZcomp
  rw [cocycleMorphism_top B J r f, hf, ← hx'] at hZcomp
  have hx : x = x' := h.addCommGroupIsoToAddEquiv.injective
    ((C.comparison ZU ((boundedQ Z).obj B) ((injectiveQ Z).obj J) r).injective
      (hv.trans hZcomp.symm))
  subst x
  have hXcomp := C.onCocycle XU A I r zX
  change C.comparison XU ((boundedQ X).obj A) ((injectiveQ X).obj I) r x' =
    cocycleMorphism XU A I r zX at hXcomp
  rw [hXcomp, cocycleMorphism_top A I r fX]
  unfold fX
  rw [pushCounitShift f (complexCounit adj I.obj), hf]
  simp only [ShiftedHom.map, Category.assoc, ← Functor.map_comp]
  rfl

end SchemeFoundations.ClosedImmersionDerivedHomSections
