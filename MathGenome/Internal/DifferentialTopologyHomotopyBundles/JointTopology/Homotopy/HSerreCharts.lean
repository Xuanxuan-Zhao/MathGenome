import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C4_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HLayerMap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreCharts

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex P202.Cellular
open P202Specs.RelativeSingularChains P202Specs.SingularChains
universe u v
namespace JointTopology.Homotopy.HSerreCharts
open HCG (forgetK)
open HReplacements.Spec C4_2.Spec HFiberSystem.Spec HFilteredNatural
open HSerreH (Base)
open C4_3 HLayer HAttachBoundary HLayerMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open P202Specs.UniversalCoefficientsHomology
section
variable (F : ModuleCat.{u} ℤ ⥤ ModuleCat.{v} ℤ) [F.Additive]
  (C : ChainComplex (ModuleCat.{u} ℤ) ℕ)
local notation "ε" => (degreeEmbedding 0)

def extensionAt (k : ℤ) :
    F.obj ((C.extend ε).X k) ≅ (((F.mapHomologicalComplex _).obj C).extend ε).X k := by
  classical
  exact if h : ∃ i, (ε).f i = k then
    F.mapIso (C.extendXIso ε h.choose_spec) ≪≫
      (((F.mapHomologicalComplex _).obj C).extendXIso ε h.choose_spec).symm
  else (F.map_isZero (C.isZero_extend_X ε k (not_exists.mp h))).iso
    (((F.mapHomologicalComplex _).obj C).isZero_extend_X ε k (not_exists.mp h))

lemma extensionAt_eq (k : ℤ) (i : ℕ) (h : (ε).f i = k) :
    extensionAt F C k = F.mapIso (C.extendXIso ε h) ≪≫
      (((F.mapHomologicalComplex _).obj C).extendXIso ε h).symm := by
  have hx : ∃ i, (ε).f i = k := ⟨i,h⟩
  rw [extensionAt,dite_eq_left hx]
  have hi : hx.choose = i := (ε).injective_f (hx.choose_spec.trans h.symm)
  subst i
  rfl

def extensionIso :
    (F.mapHomologicalComplex _).obj (C.extend ε) ≅
      ((F.mapHomologicalComplex _).obj C).extend ε :=
  HomologicalComplex.Hom.isoOfComponents (extensionAt F C) (by
    intro k l _
    by_cases hk : ∃ i, (ε).f i = k
    · by_cases hl : ∃ j, (ε).f j = l
      · obtain ⟨i,hi⟩ := hk
        obtain ⟨j,hj⟩ := hl
        change _ = F.map ((C.extend ε).d k l) ≫ _
        rw [extensionAt_eq F C k i hi,extensionAt_eq F C l j hj,
          extend_d_eq _ _ hi hj,extend_d_eq C _ hi hj]
        simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Category.assoc,
          Iso.inv_hom_id_assoc,Functor.map_comp, Iso.inv_hom_id_map_assoc]
        rfl
      · exact (((F.mapHomologicalComplex _).obj C).isZero_extend_X ε l (not_exists.mp hl)).eq_of_tgt _ _
    · exact (F.map_isZero (C.isZero_extend_X ε k (not_exists.mp hk))).eq_of_src _ _)
end
section
local notation "ε" => (degreeEmbedding 0)

@[reassoc] lemma extension_natural (F : ModuleCat.{u} ℤ ⥤ ModuleCat.{v} ℤ) [F.Additive]
    {C D : ChainComplex (ModuleCat.{u} ℤ) ℕ} (f : C ⟶ D) :
    (F.mapHomologicalComplex _).map (extendMap f ε) ≫ (extensionIso F D).hom =
      (extensionIso F C).hom ≫ extendMap ((F.mapHomologicalComplex _).map f) ε := by
  apply HomologicalComplex.Hom.ext
  funext k
  change F.map ((extendMap f ε).f k) ≫ (extensionAt F D k).hom =
    (extensionAt F C k).hom ≫ (extendMap ((F.mapHomologicalComplex _).map f) ε).f k
  by_cases h : ∃ i, (ε).f i = k
  · obtain ⟨i,hi⟩ := h
    rw [extensionAt_eq F C k i hi,extensionAt_eq F D k i hi,
      extendMap_f f _ hi,extendMap_f _ _ hi]
    simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Category.assoc,
      Iso.inv_hom_id_assoc,Functor.map_comp,Iso.inv_hom_id_map_assoc]
    rfl
  · exact (F.map_isZero (C.isZero_extend_X ε k (not_exists.mp h))).eq_of_src _ _

def extendThenHomology (F : ModuleCat.{u} ℤ ⥤ ModuleCat.{v} ℤ) [F.Additive] (q : ℕ) :
    (ε).extendFunctor _ ⋙ F.mapHomologicalComplex _ ⋙
      HomologicalComplex.homologyFunctor _ _ (q : ℤ) ≅
    F.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ q := by
  have h : (ε).f q = (q : ℤ) := zero_add _
  refine NatIso.ofComponents (fun C =>
    (HomologicalComplex.homologyFunctor _ _ (q : ℤ)).mapIso (extensionIso F C) ≪≫
      ((F.mapHomologicalComplex _).obj C).extendHomologyIso ε h) ?_
  intro C D f
  change homologyMap ((F.mapHomologicalComplex _).map (extendMap f ε)) (q : ℤ) ≫
      homologyMap (extensionIso F D).hom _ ≫ _ =
    (homologyMap (extensionIso F C).hom _ ≫ _) ≫ homologyMap ((F.mapHomologicalComplex _).map f) q
  rw [← Category.assoc, ← homologyMap_comp, extension_natural, homologyMap_comp,
    Category.assoc, extendHomologyIso_hom_naturality, Category.assoc]
end

theorem fiberComparison : comparisonType.{u,v} := by
  intro M _ q
  unfold windowH
  rw [homCoeff_eq]
  exact ⟨(Functor.isoWhiskerLeft (chainFunctor ℤ ℤ) (extendThenHomology (tensorFunctor ℤ M) q)).symm⟩

open Incidence.Splitting (K)

variable (η : ∀ p, Ori p) (hη : ∀ p, Fundamental p (η p))
  (M : Type v) [AddCommGroup M] (q : ℕ) (X Y : Base.{u})

include hη in
/-- A graded lift and a disk comparison give the same map after projection.
It suffices to compare their values on inserted nonnegative chains. -/
lemma compatible (L : Maps X.s) (hL : Good X.s (fun p _ => η p) L) (p : ℕ) :
    HLayerMap.Comparison X.s p (η p) (L p) := by
  intro a
  obtain ⟨e,he⟩ := HLayer.products p (fiber X.s p a) (η p) (hη p)
  obtain ⟨g,hg,h⟩ := diskLift_product X.s a (η p)
  refine ⟨g,e.hom,hg,he,?_⟩
  apply HLayerMap.gen_ext
  intro r z
  rw [← hL p a _ (diskLift_product X.s a (η p)) _,comp_f,ModuleCat.comp_apply,
    ModuleCat.comp_apply]
  unfold gen
  erw [h r z,he r z]
  exact CategoryTheory.congr_fun (congrArg (fun k => k.f ((p+r : ℕ) : ℤ))
    (projection_map K g).symm) _

lemma shift_natural (j : ℤ) (p : ℕ) {A B : TopCat.{u}} (f : A ⟶ B) :
    (shiftIso A j p).hom ≫ (win (deg j p)).map (shiftMap p f) =
      (win j).map (K.map f) ≫ (shiftIso B j p).hom := by
  apply ShortComplex.hom_ext <;>
    simp [shiftIso, signIso, win, shiftMap, K, absC] <;>
    first | exact (XIsoOfEq_hom_naturality ((ordinaryFunctor ℤ ℤ).map f) _).symm
          | exact congrArg (fun z => (-1 : ℤ)^p • z) (XIsoOfEq_hom_naturality ((ordinaryFunctor ℤ ℤ).map f) _).symm

variable (I : H.{u,v} M q ≅ windowH M q)

def summand (L : Maps X.s) : Summands M q X := fun p a =>
  I.hom.app (fiber X.s p a) ≫ (homCoeff M).map (chart X.s q L p a)

lemma transfer {A : TopCat.{u}} {B : Cplx.{u}} {p n : ℕ}
    (w : Fin n → ℤ) (Y : Fin n → TopCat.{u}) (f : ∀ i, A ⟶ Y i)
    (L : shifted p A ⟶ B) (R : ∀ i, shifted p (Y i) ⟶ B)
    (h : Homotopy L (∑ i, w i • (shiftMap p (f i) ≫ R i))) :
    I.hom.app A ≫ (homCoeff M).map ((shiftIso A q p).hom ≫ (win (deg q p)).map L) =
      ∑ i, w i • ((H M q).map (f i) ≫ I.hom.app (Y i) ≫
        (homCoeff M).map ((shiftIso (Y i) q p).hom ≫ (win (deg q p)).map (R i))) := by
  let j := deg (q : ℤ) p
  have hw := win_homotopy h j
  have : (win.{u} j).Additive :=
    ⟨by intros; apply ShortComplex.hom_ext <;> rfl⟩
  rw [Functor.map_sum] at hw
  simp only [Functor.map_zsmul,Functor.map_comp] at hw
  have e := (coeff_sum M w _ _ hw).1
  rw [Functor.map_comp,e,Preadditive.comp_sum,Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (H M q).map (f i) ≫ I.hom.app (Y i) =
      I.hom.app A ≫ (homCoeff M).map ((win q).map (K.map (f i))) := I.hom.naturality _
  rw [Preadditive.comp_zsmul,Preadditive.comp_zsmul,← Category.assoc _ (I.hom.app _),hi,
    Category.assoc,← (homCoeff M).map_comp,← (homCoeff M).map_comp,
    ← Category.assoc (shiftIso A _ _).hom,shift_natural,Category.assoc]

include hη in
lemma boundary_formula (T : Moves X.s) (hT : Correct X.s T)
    (L : Maps X.s) (hL : Good X.s (fun p _ => η p) L) :
    Boundary M q η X T (summand M q X I L) := by
  obtain ⟨d,hd,hs⟩ := differentials.{u,v} X.s (fun p _ => η p)
    (fun p _ => hη p) T hT q L hL
  refine ⟨d,hd,?_⟩
  intro p a
  obtain ⟨n,N,w,hw,hl,h⟩ := hs p a
  refine ⟨n,N,w,hw,hl,?_⟩
  unfold summand
  rw [Category.assoc,(h M).1,Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro i _
  let f := TopCat.ofHom (T (HAttachBoundary.route N i))
  have hi : (H M q).map f ≫ I.hom.app (fiber X.s p (N.c i)) =
      I.hom.app (fiber X.s (p+1) a) ≫ (homCoeff M).map ((win q).map (K.map f)) :=
    I.hom.naturality f
  rw [Preadditive.comp_zsmul,← Category.assoc _ (I.hom.app _),hi,Category.assoc]

include hη in
lemma map_formula (T : Moves Y.s) (hT : Correct Y.s T)
    (L : Maps X.s) (hL : Good X.s (fun p _ => η p) L)
    (R : Maps Y.s) (hR : Good Y.s (fun p _ => η p) R) :
    Natural M q X Y T (summand M q X I L) (summand M q Y I R) := by
  intro e b w c J G h hG F hF p a D
  let hc : CellularAt c.map p := ⟨c.skeletal p,c.skeletal (p+1)⟩
  obtain ⟨f,hf,⟨Hf⟩⟩ := HLayerMap.formula X.s Y.s c.map p hc G h (η p) (hη p)
    (L p) (R p) (compatible η hη X L hL p) (compatible η hη Y R hR p) a D
  let x := characteristic X.B p a (origin p)
  let u := TopCat.ofHom (F x)
  let v := TopCat.ofHom (T (J.evalAt x))
  let t := fun i => TopCat.ofHom (T (HLayerMap.route D i))
  have eq (i : Fin D.n) : f i = u ≫ v ≫ t i := by
    apply TopCat.hom_ext
    ext z : 1
    rw [hf]
    change _ = T _ (T _ (F x z))
    rw [hT,hT,hF]
    apply congrArg (move Y.s (HLayerMap.route D i))
    apply forgetK.injective
    exact Subtype.ext (hG x z)
  have he := transfer M q I D.sign (fun i => fiber Y.s p (D.c i)) f _
    (fun i => R p (D.c i)) Hf
  dsimp only [summand,chart]
  rw [Category.assoc,← (homCoeff M).map_comp,Category.assoc,← (win _).map_comp,he]
  apply Finset.sum_congr rfl
  intro i _
  rw [eq,Functor.map_comp,Functor.map_comp,Category.assoc,Category.assoc]

theorem simultaneousCharts : result.{u,v} := by
  intro η hη M _ q T hT _
  obtain ⟨I⟩ := fiberComparison.{u,v} M q
  choose L hL he using fun X : Base.{u} =>
    maps_exist X.s (fun p _ => η p) (fun p _ => hη p)
  refine ⟨fun X => summand M q X I (L X),?_,?_,?_⟩
  · intro X p
    have hi := (assemble M (deg q p) (entry X.s q p) (fun a => shifted p (fiber X.s p a))
      (relC (layer X.s p)) (fun a => shiftIso (fiber X.s p a) q p) (L X p) (he X p)).1
    exact assembleSum (fun a => I.hom.app (fiber X.s p a))
      (fun a => (homCoeff M).map (chart X.s q (L X) p a)) (𝟙 _) hi
      (by infer_instance) _ (by intro a; rw [Category.comp_id]; rfl)
  · exact fun X => boundary_formula η hη M q X I (T X) (hT X) (L X) (hL X)
  · exact fun X Y => map_formula η hη M q X Y I (T Y) (hT Y) (L X) (hL X) (L Y) (hL Y)

end JointTopology.Homotopy.HSerreCharts
