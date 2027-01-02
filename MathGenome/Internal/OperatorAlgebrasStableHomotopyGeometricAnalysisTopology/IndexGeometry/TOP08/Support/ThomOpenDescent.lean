import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThomOpenDescent
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ThomSectionChains
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ThomAcyclicModels
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.MayerVietoris
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularDegreeZero

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Topology
open P202Specs.RelativeSingularChains IndexGeometry.TOP05.OrdinarySpec
open P202Specs.MayerVietoris P202.MayerVietoris
namespace IndexGeometry.TOP08.ThomOpenDescent
open ThomFamily ThomSectionChains ThomAcyclicModels.Spec
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

abbrev diagram {A X : TopCat.{u}} (p : C(A,X)) := Expected.diagram p
abbrev diagramMap {A B X Y : TopCat.{u}} {p : C(A,X)} {q : C(B,Y)} (s : Square p q) := Expected.diagramMap s
local instance upAdd (k : ℤ) : (up.{u} k).Additive := by unfold up; infer_instance

lemma zeroSing (X : TopCat.{u}) [IsEmpty X] : IsZero (sing.obj X) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.hom_ext
  intro i
  exact (P202.SingularDegreeZero.emptyOrdinaryX ℤ ℤ X i).eq_of_src _ _

theorem empty : Expected.empty.{u} := by
  intro A X p k F H h
  let P := pair (pull p H.hom.hom)
  haveI : IsEmpty P.space := ⟨fun x => h.false ((fibreCone (pull p H.hom.hom)).proj x)⟩
  have z : IsZero (relativeComplex sing P) := IsZero.of_epi (projection sing P) (zeroSing _)
  haveI := (zeroSing H.left).isIso ((up k).map_isZero z) (F.app H)
  infer_instance

lemma quasiSum {A B C D : Ch.{u}} (a : A ⟶ B) (b : C ⟶ D)
    [QuasiIso a] [QuasiIso b] : QuasiIso (biprod.map a b) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℤ) i
  haveI : IsIso (H.map a) := by change IsIso (homologyMap a i); infer_instance
  haveI : IsIso (H.map b) := by change IsIso (homologyMap b i); infer_instance
  have e : H.map (biprod.map a b) ≫ (H.mapBiprod B D).hom =
      (H.mapBiprod A C).hom ≫ biprod.map (H.map a) (H.map b) := by
    apply biprod.hom_ext <;> simp only [Functor.mapBiprod_hom, Category.assoc, biprod.lift_fst, biprod.lift_snd, biprod.map_fst, biprod.map_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc, ← H.map_comp]
  change IsIso (H.map (biprod.map a b))
  rw [← Iso.eq_comp_inv] at e
  rw [e]
  haveI : IsIso (biprod.map (H.map a) (H.map b)) := (biprod.mapIso (asIso (H.map a)) (asIso (H.map b))).isIso_hom
  infer_instance

lemma shiftQuasi (k : ℤ) {A B : Ch.{u}} (a : A ⟶ B)
    (h : ∀ i, IsIso (homologyMap a i)) : QuasiIso ((up k).map a) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have e := ThomAcyclicModels.natural k i a
  rw [← Iso.eq_comp_inv] at e
  rw [e]
  infer_instance

lemma shiftExact (k : ℤ) {T : ShortComplex Ch.{u}} (h : T.ShortExact) :
    (T.map (up k)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  exact (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp h (i+k)

lemma compareRows {I M B : Ch.{u}} (i : I ⟶ M) [Mono i]
    (T : ShortComplex Ch.{u}) (ht : T.ShortExact)
    (a : I ⟶ T.X₁) (b : M ⟶ T.X₂) (e : a ≫ T.f = i ≫ b)
    (c : cokernel i ⟶ B) {D : Ch.{u}} (d : T.X₃ ⟶ D) (f : B ⟶ D)
    (w : cokernel.π i ≫ c ≫ f = b ≫ T.g ≫ d)
    [QuasiIso a] [QuasiIso b] [QuasiIso c] [QuasiIso d] : QuasiIso f := by
  let g := cokernel.desc i (b ≫ T.g) (by rw [← Category.assoc, ← e, Category.assoc, T.zero, comp_zero])
  let φ : ShortComplex.cokernelSequence i ⟶ T :=
    ShortComplex.Hom.mk a b g e (cokernel.π_desc _ _ _).symm
  haveI : QuasiIso g := HomologySequence.quasiIso_τ₃ φ
    { exact := ShortComplex.cokernelSequence_exact i, mono_f := inferInstanceAs (Mono i), epi_g := inferInstanceAs (Epi (cokernel.π i)) } ht ‹QuasiIso a› ‹QuasiIso b›
  have eq : c ≫ f = g ≫ d := by
    apply (cancel_epi (cokernel.π i)).mp
    rw [w, ← Category.assoc (cokernel.π i), show cokernel.π i ≫ g = _ from cokernel.π_desc _ _ _, Category.assoc]
  rw [← quasiIso_iff_comp_left c f, eq]
  infer_instance

abbrev absF := theoryFunctor.{0,u} ℤ .ordinary
abbrev relF := theoryFunctor.{0,u} ℤ .relative

lemma coverCompare (C D : CoverPair.{u,0}) (k : ℤ)
    (f : absF.obj C.pair ⟶ (up k).obj (relF.obj D.pair))
    (l : absF.obj C.leftPair ⟶ (up k).obj (relF.obj D.leftPair))
    (r : absF.obj C.rightPair ⟶ (up k).obj (relF.obj D.rightPair))
    (a : absF.obj C.intersectionPair ⟶ (up k).obj (relF.obj D.intersectionPair))
    (hl : absF.map C.toLeft ≫ l = a ≫ (up k).map (relF.map D.toLeft))
    (hr : absF.map C.toRight ≫ r = a ≫ (up k).map (relF.map D.toRight))
    (wl : absF.map C.leftInclusion ≫ f = l ≫ (up k).map (relF.map D.leftInclusion))
    (wr : absF.map C.rightInclusion ≫ f = r ≫ (up k).map (relF.map D.rightInclusion))
    [QuasiIso a] [QuasiIso l] [QuasiIso r] : QuasiIso f := by
  let E := up.{u} k
  letI : E.Additive := by unfold E up; infer_instance
  let e := E.mapBiprod (relF.obj D.leftPair) (relF.obj D.rightPair)
  let b := biprod.map l r ≫ e.inv
  haveI : QuasiIso (biprod.map l r) := quasiSum l r
  haveI : QuasiIso b := by unfold b; infer_instance
  obtain ⟨hm,_,hc⟩ := all_presentation_properties ℤ .ordinary C
  obtain ⟨hn,_,hd⟩ := relative_presentation_properties ℤ D
  haveI : QuasiIso (P202.MayerVietoris.comparison absF C) :=
    (quasiIso_iff _).mpr fun n => (quasiIsoAt_iff_isIso_homologyMap _ n).mpr (hc n)
  haveI : QuasiIso (E.map (P202.MayerVietoris.comparison relF D)) := shiftQuasi k _ hd
  refine compareRows (chainFirst absF C) _ (shiftExact k (presentation_shortExact relF D))
    a b ?_ (P202.MayerVietoris.comparison absF C) (E.map (P202.MayerVietoris.comparison relF D)) f ?_
  · change a ≫ E.map (chainFirst relF D) = chainFirst absF C ≫ biprod.map l r ≫ e.inv
    rw [← Category.assoc, Iso.eq_comp_inv, Category.assoc]
    unfold chainFirst e
    rw [biprod.map_lift_mapBiprod, E.map_neg]
    apply biprod.hom_ext <;> simp [hl,hr,E]
  · change (presentation absF C).g ≫ P202.MayerVietoris.comparison absF C ≫ f =
      (biprod.map l r ≫ e.inv) ≫ E.map (presentation relF D).g ≫ E.map (P202.MayerVietoris.comparison relF D)
    rw [← Category.assoc, presentation_comparison, ← E.map_comp, presentation_comparison,
      Category.assoc]
    unfold chainSum e
    rw [biprod.mapBiprod_inv_map_desc]
    apply biprod.hom_ext' <;> simp [wl,wr,E]

lemma pieceIsoExists {P Q : Pair.{u}} (f : Q ⟶ P) (W : Set P.space)
    (he : IsEmbedding f.map) (hr : Set.range f.map = W)
    (hs : f.map ⁻¹' P.subspace = Q.subspace) :
    ∃ e : Q ≅ piece P W, e.hom ≫ pieceInclusion P W = f := by
  subst W
  let e := he.toHomeomorph
  let g : Q ⟶ piece P (Set.range f.map) :=
    ⟨TopCat.ofHom ⟨e,e.continuous⟩,fun _ hx => f.mapsTo hx⟩
  let j : piece P (Set.range f.map) ⟶ Q :=
    ⟨TopCat.ofHom ⟨e.symm,e.symm.continuous⟩,by
      intro x hx
      rw [← hs]
      change (e (e.symm x)).val ∈ P.subspace
      rw [e.apply_symm_apply]
      exact hx⟩
  refine ⟨⟨g,j,?_,?_⟩,PairMap.ext _ _ rfl⟩
  · apply PairMap.ext
    ext x
    exact e.symm_apply_apply x
  · apply PairMap.ext
    apply ConcreteCategory.hom_ext
    intro x
    exact e.apply_symm_apply x

variable {A X : TopCat.{u}} (p : C(A,X)) (H : Over X)
abbrev totalPair := pair (pull p H.hom.hom)
abbrev above (W : Set H.left) : Set (totalPair p H).space :=
  (fibreCone (pull p H.hom.hom)).proj ⁻¹' W

def incl (W : Set H.left) : restrict H W ⟶ H :=
  Over.homMk (TopCat.ofHom (⟨Subtype.val,continuous_subtype_val⟩ : C(TopCat.of W,H.left))) rfl

def inclSub {W V : Set H.left} (h : W ⊆ V) : restrict H W ⟶ restrict H V :=
  Over.homMk (TopCat.ofHom (⟨fun x => ⟨x.val,h x.property⟩,
    continuous_subtype_val.subtype_mk _⟩ : C(TopCat.of W,TopCat.of V))) rfl

lemma restrictIsoExists (W : Set H.left) (hw : IsOpen W) :
    ∃ e : totalPair p (restrict H W) ≅ piece (totalPair p H) (above p H W),
      e.hom ≫ pieceInclusion _ _ = pairMap (arrow p (incl H W)) := by
  let j : C(TopCat.of W,H.left) := ⟨Subtype.val,continuous_subtype_val⟩
  let q := pull p H.hom.hom
  let s := ThomFamily.comparison q j
  obtain ⟨he,hr,hs⟩ := openRestriction q j hw.isOpenEmbedding_subtypeVal
  have hr' : Set.range (pairMap s).map = above p H W :=
    hr.trans (congrArg (fun S => (fibreCone q).proj ⁻¹' S) Subtype.range_val)
  obtain ⟨e,h⟩ := pieceIsoExists (pairMap s) _ he.toIsEmbedding hr' hs
  let n := nest p H.hom.hom j
  let t := flatten p H.hom.hom j
  have c := composite p H.hom.hom j
  let i : totalPair p (restrict H W) ≅ pair (pull q j) :=
    ⟨pairMap n,pairMap t,by
      rw [← (functorial.2 n t).1,show t.comp n = _ from c.1,(functorial.1 _).1]; rfl,by
      rw [← (functorial.2 t n).1,show n.comp t = _ from c.2.1,(functorial.1 _).1]⟩
  refine ⟨i ≪≫ e,?_⟩
  change (pairMap n ≫ e.hom) ≫ _ = _
  rw [Category.assoc,h,← (functorial.2 n s).1]
  rfl

def pieceIso (W : Set H.left) (hw : IsOpen W) := (restrictIsoExists p H W hw).choose

lemma iso_incl (W : Set H.left) (hw : IsOpen W) :
    (pieceIso p H W hw).hom ≫ pieceInclusion _ _ = pairMap (arrow p (incl H W)) :=
  (restrictIsoExists p H W hw).choose_spec

lemma iso_sub {W V : Set H.left} (hw : IsOpen W) (hv : IsOpen V) (h : W ⊆ V) :
    pairMap (arrow p (inclSub H h)) ≫ (pieceIso p H V hv).hom =
    (pieceIso p H W hw).hom ≫ pieceMono (totalPair p H) (Set.preimage_mono
      (f := (fibreCone (pull p H.hom.hom)).proj) h) := by
  have cancel {Q : Pair.{u}} (a b : Q ⟶ piece (totalPair p H) (above p H V))
      (e : a ≫ pieceInclusion _ _ = b ≫ pieceInclusion _ _) : a = b := by
    apply PairMap.ext
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (ConcreteCategory.congr_hom (congrArg PairMap.map e) x)
  apply cancel
  rw [Category.assoc,iso_incl,← (functorial.2 _ _).1,Category.assoc]
  exact (iso_incl p H W hw).symm

variable (k : ℤ) (F : S X ⟶ diagram p k)
abbrev shifted := relF.{u} ⋙ up k

def localMap (W : Set H.left) (hw : IsOpen W) :
    sing.obj (TopCat.of W) ⟶ (shifted k).obj (piece (totalPair p H) (above p H W)) :=
  F.app (restrict H W) ≫ (shifted k).map (pieceIso p H W hw).hom

lemma local_incl (W : Set H.left) (hw : IsOpen W) :
    sing.map (incl H W).left ≫ F.app H =
      localMap p H k F W hw ≫ (shifted k).map (pieceInclusion _ _) := by
  unfold localMap
  rw [Category.assoc, ← Functor.map_comp, iso_incl]
  exact F.naturality (incl H W)

lemma local_sub {W V : Set H.left} (hw : IsOpen W) (hv : IsOpen V) (h : W ⊆ V) :
    sing.map (inclSub H h).left ≫ localMap p H k F V hv =
      localMap p H k F W hw ≫ (shifted k).map
        (pieceMono (totalPair p H) (Set.preimage_mono
          (f := (fibreCone (pull p H.hom.hom)).proj) h)) := by
  have n : sing.map (inclSub H h).left ≫ F.app (restrict H V) =
      F.app (restrict H W) ≫ (shifted k).map (pairMap (arrow p (inclSub H h))) :=
    F.naturality (inclSub H h)
  unfold localMap
  rw [← Category.assoc,n,Category.assoc,Category.assoc,← Functor.map_comp,
    ← Functor.map_comp,iso_sub]

lemma local_quasi (W : Set H.left) (hw : IsOpen W) (h : QuasiIso (F.app (restrict H W))) :
    QuasiIso (localMap p H k F W hw) := by
  unfold localMap
  infer_instance

theorem glue : Expected.glue.{u} := by
  intro A X p k F H U V hu hv cover hU hV hI
  let C : CoverPair.{u,0} := CoverPair.ofSets ⟨H.left,∅⟩ U V hu hv cover
  let π := (fibreCone (pull p H.hom.hom)).proj
  have hc : above p H U ∪ above p H V = Set.univ := by
    change π ⁻¹' U ∪ π ⁻¹' V = _
    rw [← Set.preimage_union, cover, Set.preimage_univ]
  let D : CoverPair.{u,0} := CoverPair.ofSets (totalPair p H) (above p H U) (above p H V)
    (hu.preimage π.continuous) (hv.preimage π.continuous) hc
  exact @coverCompare C D k (F.app H) (localMap p H k F U hu) (localMap p H k F V hv)
    (localMap p H k F (U ∩ V) (hu.inter hv))
    (local_sub p H k F (hu.inter hv) hu Set.inter_subset_left)
    (local_sub p H k F (hu.inter hv) hv Set.inter_subset_right)
    (local_incl p H k F U hu) (local_incl p H k F V hv)
    (local_quasi p H k F _ (hu.inter hv) hI)
    (local_quasi p H k F U hu hU) (local_quasi p H k F V hv hV)

end IndexGeometry.TOP08.ThomOpenDescent
