import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableExact_Biproducts
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableWedges
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement

noncomputable section

open CategoryTheory CategoryTheory.Limits
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open JointGeometry.StableWedges.Specs

universe u

namespace JointGeometry.StableExact.Biproducts

open JointGeometry.StableExact.Biproducts.Specs (pointSpectrum)
open private zeroSpectrumMap strictWedgeDesc_fac from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableWedges

abbrev constantConvenientMap (E F : ConvenientSpectrum.{u}) : E ⟶ F :=
  ⟨zeroSpectrumMap E.obj F.obj⟩

private abbrev L := stableLocalization.{u}
private abbrev W := convenientStableEquivalence.{u}
private abbrev D := stableCategory.{u}

local instance : L.IsLocalization W :=
  inferInstanceAs (convenientStableEquivalence.Q.IsLocalization convenientStableEquivalence)

private abbrev pointFunctor : D ⥤ D := (Functor.const D).obj (L.obj pointSpectrum)

private theorem pointConstant_id :
    constantConvenientMap pointSpectrum.{u} pointSpectrum = 𝟙 pointSpectrum := by
  apply ObjectProperty.hom_ext convenientStages
  exact SpectrumMap.ext (fun _ ⟨⟩ => rfl)

private def toPointBeforeLocalization : L ⋙ 𝟭 D ⟶ L ⋙ pointFunctor where
  app E := L.map (constantConvenientMap E pointSpectrum)
  naturality := by
    intro E F f
    have h : f ≫ constantConvenientMap F pointSpectrum = constantConvenientMap E pointSpectrum :=
      ObjectProperty.hom_ext _ (SpectrumMap.ext (fun _ _ => rfl))
    change L.map f ≫ L.map (constantConvenientMap F pointSpectrum) =
      L.map (constantConvenientMap E pointSpectrum) ≫ 𝟙 _
    rw [← L.map_comp, h, Category.comp_id]

private def fromPointBeforeLocalization : L ⋙ pointFunctor ⟶ L ⋙ 𝟭 D where
  app E := L.map (constantConvenientMap pointSpectrum E)
  naturality := by
    intro E F f
    have h : constantConvenientMap pointSpectrum E ≫ f = constantConvenientMap pointSpectrum F := by
      apply ObjectProperty.hom_ext convenientStages
      exact SpectrumMap.ext (fun n _ => (f.hom.level n).point_eq)
    change 𝟙 _ ≫ L.map (constantConvenientMap pointSpectrum F) =
      L.map (constantConvenientMap pointSpectrum E) ≫ L.map f
    rw [← L.map_comp, h, Category.id_comp]

local instance (G : D ⥤ D) : Localization.Lifting L W (L ⋙ G) G := ⟨Iso.refl _⟩

/-- The strict maps to and from the point descend to natural transformations
whose point components are identities. They give the two universal properties. -/
theorem localizedPointIsZero : IsZero (L.obj pointSpectrum.{u}) := by
  let toPoint := Localization.liftNatTrans L W _ _ (𝟭 D) pointFunctor toPointBeforeLocalization
  let fromPoint := Localization.liftNatTrans L W _ _ pointFunctor (𝟭 D) fromPointBeforeLocalization
  have ht : toPoint.app (L.obj pointSpectrum) = 𝟙 (L.obj pointSpectrum.{u}) := by
    dsimp only [toPoint]
    rw [Localization.liftNatTrans_app]
    change 𝟙 _ ≫ L.map (constantConvenientMap pointSpectrum pointSpectrum) ≫ 𝟙 _ = _
    rw [pointConstant_id, L.map_id, Category.id_comp, Category.id_comp]
  have hf : fromPoint.app (L.obj pointSpectrum) = 𝟙 (L.obj pointSpectrum.{u}) := by
    dsimp only [fromPoint]
    rw [Localization.liftNatTrans_app]
    change 𝟙 _ ≫ L.map (constantConvenientMap pointSpectrum pointSpectrum) ≫ 𝟙 _ = _
    rw [pointConstant_id, L.map_id, Category.id_comp, Category.id_comp]
  constructor
  · intro Y
    refine ⟨{default := fromPoint.app Y, uniq := fun f => ?_}⟩
    have h := fromPoint.naturality f
    change 𝟙 _ ≫ fromPoint.app Y = fromPoint.app (L.obj pointSpectrum) ≫ f at h
    rw [hf] at h
    exact (Category.id_comp f).symm.trans (h.symm.trans (Category.id_comp _))
  · intro Y
    refine ⟨{default := toPoint.app Y, uniq := fun f => ?_}⟩
    have h := toPoint.naturality f
    change f ≫ toPoint.app (L.obj pointSpectrum) = toPoint.app Y ≫ 𝟙 _ at h
    simpa only [ht, Category.comp_id] using h

/-- Strict constants factor through the point, hence become categorical zeros. -/
theorem localizationMap_constant [HasZeroMorphisms D.{u}] (E F : ConvenientSpectrum.{u}) :
    L.map (constantConvenientMap E F) = 0 := by
  have h : constantConvenientMap E F =
      constantConvenientMap E pointSpectrum ≫ constantConvenientMap pointSpectrum F :=
    ObjectProperty.hom_ext _ (SpectrumMap.ext (fun _ _ => rfl))
  rw [h, L.map_comp, localizedPointIsZero.eq_zero_of_src (L.map
    (constantConvenientMap pointSpectrum F)), comp_zero]

set_option maxHeartbeats 800000 in
private theorem hasBiproductOfFinite [HasZeroMorphisms D.{u}] {J : Type u} [Finite J]
    (F : J → D.{u}) : HasBiproduct F := by
  classical
  let E (i : J) := (Localization.Construction.objEquiv W).symm (F i)
  let e (i : J) : L.obj (E i) ≅ F i :=
    eqToIso ((Localization.Construction.objEquiv W).apply_symm_apply (F i))
  choose C f hc _ hf using fun i => JointGeometry.CWReplacement.cwReplacement (E i)
  obtain ⟨Q, η, hQ⟩ := JointGeometry.CWReplacement.telescopeSpectrification.{u}
  let O (i : J) := Q.obj (E i)
  have hO (i : J) : IsOmegaSpectrum (O i).obj := (hQ (E i)).choose_spec.2.2.2.1
  have hη (i : J) : W (η.app (E i)) := (hQ (E i)).choose_spec.2.2.2.2
  let a (i : J) : C i ⟶ O i := f i ≫ η.app (E i)
  have ha (i : J) : W (a i) := by
    intro j
    change IsIso ((stablePiFunctor j).map ((f i).hom ≫ (η.app (E i)).hom))
    rw [Functor.map_comp]
    have : IsIso ((stablePiFunctor j).map (f i).hom) := hf i j
    have : IsIso ((stablePiFunctor j).map (η.app (E i)).hom) := hη i j
    infer_instance
  let eC (i : J) : L.obj (C i) ≅ F i := Localization.isoOfHom L W (f i) (hf i) ≪≫ e i
  let eEta (i : J) : L.obj (E i) ≅ L.obj (O i) :=
    Localization.isoOfHom L W (η.app (E i)) (hη i)
  let eO (i : J) : L.obj (O i) ≅ F i := (eEta i).symm ≪≫ e i
  let w := JointGeometry.StableWedges.wedgeToProduct a
  have hw : W w := JointGeometry.StableWedges.wedgeToProduct_isStableEquivalence
    C O hc hO a ha (fun _ => Set.toFinite _)
  let ew := Localization.isoOfHom L W w hw
  let inj (i : J) := L.map (convenientWedgeSummand C i)
  let proj (i : J) := L.map (productProjection O i)
  obtain ⟨hcolim⟩ := JointGeometry.StableWedges.wedgeCoproduct C hc
  obtain ⟨hlim⟩ := JointGeometry.StableWedges.omegaProduct O hO
  have hdiag (i : J) : inj i ≫ ew.hom ≫ proj i = L.map (a i) := by
    change L.map _ ≫ L.map w ≫ L.map _ = _
    rw [← L.map_comp, ← L.map_comp]
    congr 1
    unfold w JointGeometry.StableWedges.wedgeToProduct
    rw [← Category.assoc, strictWedgeDesc_fac, JointGeometry.StableWedges.strictProductLift_fac]
    exact dite_eq_left rfl
  have hoff (i k : J) (h : i ≠ k) : inj i ≫ ew.hom ≫ proj k = 0 := by
    change L.map _ ≫ L.map w ≫ L.map _ = _
    rw [← L.map_comp, ← L.map_comp]
    have hz : convenientWedgeSummand C i ≫ w ≫ productProjection O k =
        constantConvenientMap (C i) (O k) := by
      unfold w JointGeometry.StableWedges.wedgeToProduct
      rw [← Category.assoc, strictWedgeDesc_fac, JointGeometry.StableWedges.strictProductLift_fac]
      exact dite_eq_right h
    rw [hz, localizationMap_constant]
  have hcompare (i : J) : L.map (a i) ≫ (eO i).hom = (eC i).hom := by
    change L.map (f i ≫ η.app (E i)) ≫ (eEta i).inv ≫ (e i).hom =
      L.map (f i) ≫ (e i).hom
    rw [L.map_comp, Category.assoc]
    change L.map (f i) ≫ (eEta i).hom ≫ (eEta i).inv ≫ (e i).hom = _
    rw [Iso.hom_inv_id_assoc]
  let b : Bicone F := {
    pt := L.obj (convenientWedge C)
    ι i := (eC i).inv ≫ inj i
    π i := ew.hom ≫ proj i ≫ (eO i).hom
    ι_π := by
      intro i k
      change ((eC i).inv ≫ inj i) ≫ ew.hom ≫ proj k ≫ (eO k).hom = _
      calc
        _ = (eC i).inv ≫ (inj i ≫ ew.hom ≫ proj k) ≫ (eO k).hom := by
          simp only [Category.assoc]
        _ = _ := ?_
      by_cases h : i = k
      · subst k
        rw [hdiag, hcompare, Iso.inv_hom_id]
        simp
      · rw [hoff i k h, zero_comp, comp_zero, dite_eq_right h]
  }
  have lift_fac {X : D.{u}} (g : ∀ i, X ⟶ L.obj (O i)) (i : J) :
      Fan.IsLimit.lift hlim g ≫ proj i = g i :=
    Fan.IsLimit.fac hlim g i
  have desc_fac {X : D.{u}} (g : ∀ i, L.obj (C i) ⟶ X) (i : J) :
      inj i ≫ Cofan.IsColimit.desc hcolim g = g i :=
    Cofan.IsColimit.fac hcolim g i
  refine HasBiproduct.mk ⟨b, ?_, ?_⟩
  · change IsLimit (Fan.mk b.pt b.π)
    refine Fan.IsLimit.mk _ (fun s =>
      Fan.IsLimit.lift hlim (fun i => s.proj i ≫ (eO i).inv) ≫ ew.inv) ?_ ?_
    · intro s i
      change (Fan.IsLimit.lift hlim (fun k => s.proj k ≫ (eO k).inv) ≫ ew.inv) ≫
        ew.hom ≫ proj i ≫ (eO i).hom = s.proj i
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc, lift_fac, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · intro s m hm
      apply (cancel_mono ew.hom).1
      apply Fan.IsLimit.hom_ext hlim
      intro i
      change (m ≫ ew.hom) ≫ proj i =
        ((Fan.IsLimit.lift hlim (fun k => s.proj k ≫ (eO k).inv) ≫ ew.inv) ≫ ew.hom) ≫ proj i
      simp only [Category.assoc, Iso.inv_hom_id_assoc, lift_fac]
      apply (cancel_mono (eO i).hom).1
      have hi : m ≫ ew.hom ≫ proj i ≫ (eO i).hom = s.proj i := hm i
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hi
  · change IsColimit (Cofan.mk b.pt b.ι)
    refine Cofan.IsColimit.mk _ (fun s =>
      Cofan.IsColimit.desc hcolim (fun i => (eC i).hom ≫ s.inj i)) ?_ ?_
    · intro s i
      change ((eC i).inv ≫ inj i) ≫ Cofan.IsColimit.desc hcolim _ = s.inj i
      rw [Category.assoc, desc_fac, Iso.inv_hom_id_assoc]
    · intro s m hm
      apply Cofan.IsColimit.hom_ext hcolim
      intro i
      change inj i ≫ m = inj i ≫ Cofan.IsColimit.desc hcolim _
      rw [desc_fac]
      apply (cancel_epi (eC i).inv).1
      have hi : ((eC i).inv ≫ inj i) ≫ m = s.inj i := hm i
      simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hi

/-- Finite families in the stable category admit biproducts for the specified
zero morphisms. The point theorem provides an instance when needed. -/
theorem stableHasFiniteBiproducts (z : HasZeroMorphisms D.{u}) :
    @HasFiniteBiproducts D.{u} _ z := by
  let := z
  constructor
  intro n
  let : HasBiproductsOfShape (ULift.{u} (Fin n)) D.{u} := ⟨hasBiproductOfFinite⟩
  exact hasBiproductsOfShape_of_equiv D Equiv.ulift.symm

end JointGeometry.StableExact.Biproducts
