import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.NormalizationImage
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_SINGULAR
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.IntegralWeak
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_REMOVAL
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_SINGULAR
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.IntegralWeak
noncomputable section
open CategoryTheory TopologicalSpace Opposite Filter Topology TopCat.Presheaf
open FourVolumes.AN05.SpaceCharts
universe u
namespace FourVolumes.AN05.Normalization
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {X Y : TopCat.{u}} {A : ComplexSpace X} {B : ComplexSpace Y}
  {U V : Opens X} {n : ℕ}

lemma scalarGerm (A : ComplexSpace X) (x : X) (hx : x ∈ U) (c : ℂ) :
    germ A.ring.obj U x hx (A.scalar U c) =
    germ A.ring.obj ⊤ x trivial (A.scalar ⊤ c) := by
  rw [← A.natural (homOfLE (show U ≤ ⊤ from le_top)), germ_res_apply]

lemma chartRes (e : AnalyticChart A.toLocalComplexSheaf n) (x : e.domain)
    (g : germRing (e.coord x)) :
    IsLocalRing.residue (LocalAnalyticRing A x.val) (e.proj x g) =
      constantResidue A x.val (germValue _ g) := by
  obtain ⟨v,_,hv,hc,hu,_⟩ := (chartAlgebra e x).2
  change _ = IsLocalRing.residue (LocalAnalyticRing A x.val)
    (germ A.ring.obj ⊤ x.val trivial (A.scalar ⊤ _))
  rw [← scalarGerm A _ x.property, ← sub_eq_zero, ← map_sub]
  apply (IsLocalRing.residue_eq_zero_iff _).mpr
  apply (hu _).mp
  erw [map_sub,hv,hc,sub_self]

open scoped Classical in
def val (A : ComplexSpace X) {U : Opens X} (s : Scalars A.ring U) (x : X) : ℂ :=
  if h : x ∈ U then Function.invFun (constantResidue A x) (sectionResidue A U x h s) else 0

lemma val_spec (s : Scalars A.ring U) (x : X) (hx : x ∈ U) :
    sectionResidue A U x hx s = constantResidue A x (val A s x) := by
  obtain ⟨n,e,h⟩ := A.cover x
  obtain ⟨g,hg⟩ := e.onto ⟨x,h⟩ (germ A.ring.obj U x hx s)
  have he : sectionResidue A U x hx s = constantResidue A x (germValue _ g) := by
    unfold sectionResidue
    erw [RingHom.comp_apply, ← hg]
    exact chartRes e ⟨x,h⟩ g
  rw [val,dif_pos hx,he,Function.leftInverse_invFun (constantResidue A x).injective _]

lemma val_res (i : V ⟶ U) (s : Scalars A.ring U) (x : X) (h : x ∈ V) :
    val A (U := V) (A.ring.obj.map i.op s) x = val A s x :=
  (constantResidue A x).injective <| (val_spec (A := A) _ x h).symm.trans
    ((residue_res A i x h s).trans (val_spec s x (i.le h)))

lemma val_chart (e : AnalyticChart A.toLocalComplexSheaf n) (x : e.domain)
    (s : Scalars A.ring U) (hx : x.val ∈ U) (g : germRing (e.coord x))
    (h : germ A.ring.obj U x.val hx s = e.proj x g) :
    val A s x.val = germValue _ g := by
  apply (constantResidue A x.val).injective
  rw [← val_spec s _ hx]
  unfold sectionResidue
  erw [RingHom.comp_apply,h]
  exact chartRes e x g

lemma val_cont (s : Scalars A.ring U) (x : X) (hx : x ∈ U) :
    ContinuousAt (val A s) x := by
  obtain ⟨n,e,h⟩ := A.cover x
  obtain ⟨V,f,hf,W,j,i,hw,H⟩ := sectionExtension e ⟨x,h⟩ U hx s
  let c : W → Cn n := fun y => e.coord ⟨y.val,j y.property⟩
  have hc : Continuous c := e.embedding.continuous.comp
    (continuous_subtype_val.subtype_mk _)
  have hh : Continuous (fun y : W => val A s y.val) := by
    have eq : (fun y : W => val A s y.val) = f ∘ c := by
      funext y
      obtain ⟨hy,ey⟩ := H y
      exact val_chart e ⟨y.val,j y.property⟩ s (i y.property) _ ey
    rw [eq]
    exact ((holomorphicIff V.isOpen).mp hf).continuousOn.comp_continuous hc
      (fun y => (H y).choose)
  exact (continuousOn_iff_continuous_restrict.mpr hh x hw).continuousAt (W.isOpen.mem_nhds hw)


lemma val_zero (s : Scalars A.ring U) (x : X) (hx : x ∈ U) :
    val A s x = 0 ↔ ¬ IsUnit (germ A.ring.obj U x hx s) := by
  rw [← (constantResidue A x).injective.eq_iff, map_zero, ← val_spec s _ hx]
  exact IsLocalRing.residue_eq_zero_iff (R := LocalAnalyticRing A x) _

lemma val_sub (s t : Scalars A.ring U) (x : X) (hx : x ∈ U) :
    val A (s - t) x = val A s x - val A t x := by
  apply (constantResidue A x).injective
  rw [map_sub, ← val_spec s _ hx, ← val_spec t _ hx, ← val_spec _ _ hx, map_sub]

lemma val_constant (A : ComplexSpace X) (c : ℂ) (x : X) (hx : x ∈ U) :
    val A (A.scalar U c) x = c := by
  apply (constantResidue A x).injective
  rw [← val_spec _ _ hx]
  unfold sectionResidue
  erw [RingHom.comp_apply,scalarGerm]
  rfl

abbrev pre (f : HolomorphicMorphism B A) (U : Opens X) := (Opens.map f.map).obj U

lemma val_pull (f : HolomorphicMorphism B A) (s : Scalars A.ring U) (y : Y)
    (hy : f.map y ∈ U) :
    val B (U := pre f U) (f.pull.hom.app (op U) s) y = val A s (f.map y) := by
  let c := val A s (f.map y)
  let t := s - A.scalar U c
  have ht : ¬ IsUnit (germ A.ring.obj U _ hy t) := by
    apply (val_zero t _ hy).mp
    unfold t
    rw [val_sub s _ _ hy,val_constant A c _ hy,sub_self]
  have hn := mt (f.localMap y _) ht
  have he : analyticPullback B A f.map f.pull y (germ A.ring.obj U _ hy t) =
      germ B.ring.obj (pre f U) y hy (f.pull.hom.app (op U) t) := by
    unfold analyticPullback
    rw [ConcreteCategory.comp_apply]
    refine (congrArg (stalkPushforward RingCat f.map B.ring.obj y)
      (stalkFunctor_map_germ_apply U _ hy f.pull.hom t)).trans ?_
    exact ConcreteCategory.congr_hom (stalkPushforward_germ RingCat f.map B.ring.obj U y hy)
      (f.pull.hom.app (op U) t)
  rw [he] at hn
  have hz := (val_zero (A := B) (U := pre f U) _ y hy).mpr hn
  have eq : f.pull.hom.app (op U) t =
      f.pull.hom.app (op U) s - f.pull.hom.app (op U) (A.scalar U c) := by
    unfold t
    exact map_sub (f.pull.hom.app (op U)).hom _ _
  erw [eq,f.scalar,val_sub (A := B) (U := pre f U) (f.pull.hom.app (op U) s) (B.scalar (pre f U) c) y hy,val_constant B _ y hy] at hz
  exact sub_eq_zero.mp hz

lemma descendBound (f : HolomorphicMorphism B A) (hf : IsNormalization f)
    (s : Scalars B.ring (pre f U)) (t : Scalars A.ring (regPart A U))
    (he : ∀ y, f.map y ∈ regPart A U → val B s y = val A t (f.map y)) :
    WeakBound A U t := by
  letI := A.hausdorff
  letI := compactCharts A
  intro x hx _
  obtain ⟨K,hK,hxK,hKU⟩ := exists_compact_subset U.isOpen hx
  obtain ⟨M,b⟩ := (hf.2.2.1.1 K hK).exists_bound_of_continuousOn
    (f := val B s) (fun y hy => (val_cont s y (hKU hy)).continuousWithinAt)
  refine ⟨⟨interior K,isOpen_interior⟩,M,hxK,fun z hz hr => ⟨_,val_spec t z hr,?_⟩⟩
  obtain ⟨y,rfl⟩ := hf.2.2.2.1 z
  rw [← he y hr]
  exact b y (interior_subset (s := K) hz)

lemma openCoord (e : AnalyticChart A.toLocalComplexSheaf n) (h : e.count = 0) :
    IsOpenEmbedding e.coord := by
  refine ⟨e.embedding,?_⟩
  have eq : Set.range e.coord = e.ambient := by
    rw [e.image]
    exact Set.ext fun z => ⟨fun hz => hz.1,fun hz => ⟨hz,fun i => by have := i.isLt; omega⟩⟩
  rw [eq]
  exact e.ambient.isOpen

lemma regularExt (hu : U ≤ regularLocus A) (s t : Scalars A.ring U)
    (h : ∀ x ∈ U, val A s x = val A t x) : s = t := by
  apply section_ext A.ring
  intro x hx
  obtain ⟨n,e,he,h0⟩ := hu hx
  let a : e.domain := ⟨x,he⟩
  obtain ⟨V,f,hf,W,j,i,hw,H⟩ := sectionExtension e a U hx s
  obtain ⟨V',g,hg,W',j',i',hw',H'⟩ := sectionExtension e a U hx t
  obtain ⟨hf₀,ef⟩ := H ⟨x,hw⟩
  obtain ⟨hg₀,eg⟩ := H' ⟨x,hw'⟩
  have eq : f =ᶠ[𝓝 (e.coord a)] g := by
    rw [← (openCoord e h0).map_nhds_eq a, Filter.EventuallyEq, eventually_map]
    filter_upwards [continuous_subtype_val.continuousAt (x := a) (W.isOpen.mem_nhds hw),
      continuous_subtype_val.continuousAt (x := a) (W'.isOpen.mem_nhds hw')] with y hy hy'
    obtain ⟨_,ey⟩ := H ⟨y.val,hy⟩
    obtain ⟨_,ey'⟩ := H' ⟨y.val,hy'⟩
    exact (val_chart e y s _ _ ey).symm.trans ((h y.val (i hy)).trans (val_chart e y t _ _ ey'))
  exact ef.trans ((congrArg (e.proj a) (Subtype.ext (Germ.coe_eq.mpr eq))).trans eg.symm)

lemma reducedExt (iw : Expected.integralWeak.{u}) (ha : SpaceReduced A)
    (s t : Scalars A.ring U) (h : ∀ x ∈ regPart A U, val A s x = val A t x) : s = t := by
  apply section_ext A.ring
  intro x hx
  obtain ⟨i,_,hi,hj,_⟩ := iw A ha x
  apply hj
  obtain ⟨a,ha',ea⟩ := hi U hx s
  obtain ⟨b,hb',eb⟩ := hi U hx t
  have eq : a = b := by
    apply Subtype.ext
    rw [ha',hb']
    let k := homOfLE (show regPart A U ≤ U from inf_le_left)
    exact regularExt (A := A) inf_le_right _ _ fun y hy =>
      (val_res k s y hy).trans ((h y hy).trans (val_res k t y hy).symm)
  rw [ea,eb,eq]

lemma denseExt (iw : Expected.integralWeak.{u}) (ha : SpaceReduced A)
    {D : Set X} (hd : Dense D) (s t : Scalars A.ring U)
    (h : ∀ x ∈ U, x ∈ D → val A s x = val A t x) : s = t := by
  apply reducedExt iw ha
  intro x hx
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (hd x)
  apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[D] x) (val_cont s x hx.1).continuousWithinAt
    (val_cont t x hx.1).continuousWithinAt
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds hx.1)]
    with y hy hyu using h y hyu hy

lemma glueDense (iw : Expected.integralWeak.{u}) (ha : SpaceReduced A)
    (U : Opens X) {D : Set X} (hd : Dense D) (g : X → ℂ)
    (loc : ∀ x ∈ U, ∃ W : Opens X, x ∈ W ∧ W ≤ U ∧ ∃ s : Scalars A.ring W,
      ∀ y ∈ W, y ∈ D → val A s y = g y) :
    ∃ s : Scalars A.ring U, ∀ y ∈ U, y ∈ D → val A s y = g y := by
  choose W hw i s h using fun x : U => loc x.val x.property
  have cover : U ≤ iSup W := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hw ⟨x,hx⟩⟩
  have hc : IsCompatible A.ring.obj W s := by
    intro a b
    apply denseExt iw ha hd
    intro y hy hD
    exact (val_res (Opens.infLELeft _ _) (s a) y hy).trans ((h a y hy.1 hD).trans
      ((h b y hy.2 hD).symm.trans (val_res (Opens.infLERight _ _) (s b) y hy).symm))
  obtain ⟨t,ht,_⟩ := TopCat.Sheaf.existsUnique_gluing' A.ring W U
    (fun a => homOfLE (i a)) cover s hc
  refine ⟨t,fun y hy hd' => ?_⟩
  let a : U := ⟨y,hy⟩
  have eq := val_res (homOfLE (i a)) t y (hw a)
  rw [ht a] at eq
  exact eq.symm.trans (h a y (hw a) hd')

lemma normalLift (iw : Expected.integralWeak.{u}) (ha : AnalyticallyNormal A)
    (hd : Dense (regularLocus A : Set X))
    (s : weakSections A U) :
    ∃ t : Scalars A.ring U, ∀ y ∈ regPart A U, val A t y = val A s.val y := by
  suffices ∃ t : Scalars A.ring U, ∀ y ∈ U, y ∈ regularLocus A →
      val A t y = val A s.val y by
    obtain ⟨t,ht⟩ := this
    exact ⟨t,fun y hy => ht y hy.1 hy.2⟩
  apply glueDense iw ha.1 U hd
  intro x hx
  obtain ⟨i,_,hi,_,_,_,_,hs⟩ := iw A ha.1 x
  obtain ⟨b,hb⟩ := hs.mpr (ha.2 x) (germ (weakSheaf A).obj U x hx s)
  obtain ⟨V,hv,t,ht⟩ := exists_germ_eq A.ring.obj b
  obtain ⟨a,ea,ha'⟩ := hi V hv t
  obtain ⟨W,hw,j,k,eq⟩ := germ_eq (weakSheaf A).obj x hv hx a s
    (ha'.symm.trans ((congrArg i ht).trans hb))
  refine ⟨W,hw,k.le,A.ring.obj.map j.op t,fun y hy hr => ?_⟩
  have hy' : y ∈ regPart A W := ⟨hy,hr⟩
  have e : A.ring.obj.map (regIncl A j).op a.val =
      A.ring.obj.map (regIncl A k).op s.val := congrArg Subtype.val eq
  have v := val_res (regIncl A j) a.val y hy'
  rw [e,ea] at v
  exact (val_res j t y hy).trans ((val_res (homOfLE (show regPart A V ≤ V from inf_le_left)) t y ⟨j.le hy,hr⟩).symm.trans
    (v.symm.trans (val_res (regIncl A k) s.val y hy')))

lemma val_diff (e : AnalyticChart A.toLocalComplexSheaf n) (h0 : e.count = 0)
    (r : Cn n → X) (hr : ∀ y, r (e.coord y) = y.val)
    (s : Scalars A.ring U) (x : e.domain) (hx : x.val ∈ U) :
    DifferentiableAt ℂ (val A s ∘ r) (e.coord x) := by
  obtain ⟨V,f,hf,W,j,i,hw,H⟩ := sectionExtension e x U hx s
  obtain ⟨hv,_⟩ := H ⟨x.val,hw⟩
  apply (((holomorphicIff V.isOpen).mp hf).differentiableAt
    (V.isOpen.mem_nhds (show e.coord x ∈ V from hv))).congr_of_eventuallyEq
  rw [← (openCoord e h0).map_nhds_eq x,Filter.EventuallyEq,eventually_map]
  filter_upwards [continuous_subtype_val.continuousAt (x := x) (W.isOpen.mem_nhds hw)] with y hy
  obtain ⟨_,ey⟩ := H ⟨y.val,hy⟩
  rw [Function.comp_apply,hr]
  exact val_chart e y s _ _ ey

lemma localRemoval {D : Opens X} (hd : Dense (D : Set X))
    (hz : SpaceAnalyticSubset A (D : Set X)ᶜ)
    (s : Scalars A.ring (U ⊓ D)) (x : X) (hx : x ∈ U) (hr : RegularPoint A x)
    (b : ∀ a ∈ U, a ∉ D → ∃ M : ℝ, ∀ᶠ y in 𝓝 a, y ∈ U ⊓ D → ‖val A s y‖ ≤ M) :
    ∃ W : Opens X, x ∈ W ∧ W ≤ regPart A U ∧ ∃ t : Scalars A.ring W,
      ∀ y ∈ W, y ∈ D → val A t y = val A s y := by
  obtain ⟨n,e,he,h0⟩ := hr
  let a : e.domain := ⟨x,he⟩
  letI : Nonempty e.domain := ⟨a⟩
  let r : Cn n → X := fun z => (Function.invFun e.coord z).val
  have ri : ∀ y, r (e.coord y) = y.val := fun y =>
    congrArg Subtype.val (Function.leftInverse_invFun e.embedding.injective y)
  have oe := openCoord e h0
  have rc (y : e.domain) : ContinuousAt r (e.coord y) := by
    rw [ContinuousAt,ri,← oe.map_nhds_eq]
    rw [tendsto_map'_iff]
    exact Tendsto.congr'
      (Eventually.of_forall fun z => (ri z).symm) (continuous_subtype_val.continuousAt (x := y))
  let S := e.coord '' {y : e.domain | y.val ∈ U}
  have os : IsOpen S := oe.isOpenMap _ (U.isOpen.preimage continuous_subtype_val)
  let Z := S ∩ r ⁻¹' (D : Set X)ᶜ
  have az : IsAnalyticSubset S Z := by
    refine ⟨os,Set.inter_subset_left,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨V,hv,k,t,ht⟩ := hz y.val
    obtain ⟨L,hl,ol,yl⟩ := mem_nhds_iff.mp
      (inter_mem (os.mem_nhds (show e.coord y ∈ S from ⟨y,hy,rfl⟩))
        (rc y (V.isOpen.mem_nhds (by rw [ri]; exact hv : r (e.coord y) ∈ V))))
    refine ⟨L,ol,yl,fun z h => (hl h).1,k,fun i => val A (t i) ∘ r,?_,?_⟩
    · intro i
      apply (holomorphicIff ol).mpr
      intro z h
      obtain ⟨w,_,rfl⟩ := (hl h).1
      have hm : r (e.coord w) ∈ V := (hl h).2
      rw [ri] at hm
      exact (val_diff e h0 r ri (t i) w hm).differentiableWithinAt
    · intro z h
      have hm : r z ∈ V := (hl h).2
      exact (and_iff_right (hl h).1).trans ((ht ⟨r z,hm⟩).trans
        (forall_congr' fun i => (val_zero (t i) _ hm).symm))
  have ds : S \ Z = S ∩ r ⁻¹' (D : Set X) := by
    ext z
    simp [Z]
  have oc : IsOpen (S \ Z) := by
    rw [ds]
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨⟨y,hy,rfl⟩,h⟩
    exact inter_mem (os.mem_nhds ⟨y,hy,rfl⟩) (rc y (D.isOpen.mem_nhds h))
  have hc : ∀ z ∈ S, ¬ connectedComponentIn S z ⊆ Z := by
    rintro _ ⟨y,hy,rfl⟩ sub
    apply mem_closure_iff_frequently.mp (hd y.val)
    rw [← e.domain.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq y,eventually_map]
    filter_upwards [e.embedding.continuous.continuousAt
      (connectedComponentIn_mem_nhds (os.mem_nhds (show e.coord y ∈ S from ⟨y,hy,rfl⟩)))]
      with w hw
    have h : r (e.coord w) ∉ D := (sub hw).2
    rwa [ri] at h
  have hp : HolomorphicOn (val A s ∘ r) (S \ Z) := by
    apply (holomorphicIff oc).mpr
    rw [ds]
    rintro _ ⟨⟨y,hy,rfl⟩,h⟩
    have hm : r (e.coord y) ∈ D := h
    rw [ri] at hm
    exact (val_diff e h0 r ri s y ⟨hy,hm⟩).differentiableWithinAt
  have hb : ∀ z ∈ Z, ∃ M : ℝ, ∀ᶠ w in 𝓝[S \ Z] z, ‖(val A s ∘ r) w‖ ≤ M := by
    rintro _ ⟨⟨y,hy,rfl⟩,h⟩
    have hm : r (e.coord y) ∉ D := h
    rw [ri] at hm
    obtain ⟨M,H⟩ := b _ hy hm
    have H' := rc y
    rw [ContinuousAt,ri] at H'
    refine ⟨M,?_⟩
    rw [ds]
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (H'.eventually H)]
      with w hw hw'
    apply hw'
    refine ⟨?_,hw.2⟩
    obtain ⟨z,hz,rfl⟩ := hw.1
    rwa [ri]
  obtain ⟨G,hG,eq,_⟩ := boundedExtension az hc hp hb
  obtain ⟨W,j,t,hw,ht⟩ := e.sections ⟨S,os⟩ G hG a ⟨a,hx,rfl⟩
  refine ⟨W ⊓ U,⟨hw,hx⟩,fun y hy => ⟨hy.2,n,e,j hy.1,h0⟩,
    A.ring.obj.map (Opens.infLELeft W U).op t,fun y hy hd' => ?_⟩
  let w : e.domain := ⟨y,j hy.1⟩
  obtain ⟨_,ey⟩ := ht ⟨y,hy.1⟩
  refine (val_res _ t y hy).trans ((val_chart e w t hy.1 _ ey).trans ?_)
  have hz' : e.coord w ∈ S \ Z := by
    rw [ds]
    exact ⟨⟨w,hy.2,rfl⟩,show r (e.coord w) ∈ D by rw [ri]; exact hd'⟩
  exact (eq hz').trans (congrArg (val A s) (ri w))

lemma normalRemoval (iw : Expected.integralWeak.{u}) (ha : AnalyticallyNormal A)
    (hr : Dense (regularLocus A : Set X))
    {D : Opens X} (hd : Dense (D : Set X)) (hz : SpaceAnalyticSubset A (D : Set X)ᶜ)
    (s : Scalars A.ring (U ⊓ D))
    (b : ∀ a ∈ U, a ∉ D → ∃ M : ℝ, ∀ᶠ y in 𝓝 a, y ∈ U ⊓ D → ‖val A s y‖ ≤ M) :
    ∃ t : Scalars A.ring U, A.ring.obj.map (Opens.infLELeft U D).op t = s := by
  obtain ⟨g,hg⟩ := glueDense iw ha.1 (regPart A U) hd (val A s)
    (fun x hx => localRemoval hd hz s x hx.1 hx.2 b)
  have hw : WeakBound A U g := by
    intro x hx _
    obtain ⟨M,H⟩ : ∃ M : ℝ, ∀ᶠ y in 𝓝 x, y ∈ U ⊓ D → ‖val A s y‖ ≤ M := by
      by_cases h : x ∈ D
      · have hc := (val_cont s x ⟨hx,h⟩).norm
        refine ⟨‖val A s x‖ + 1,?_⟩
        filter_upwards [hc.eventually (gt_mem_nhds (lt_add_one _))] with y hy using fun _ => le_of_lt hy
      exact b x hx h
    obtain ⟨V,i,o,hv⟩ := mem_nhds_iff.mp H
    refine ⟨⟨V,o⟩,M,hv,fun y hy hy' => ⟨_,val_spec g y hy',?_⟩⟩
    haveI := mem_closure_iff_nhdsWithin_neBot.mp (hd y)
    apply le_of_tendsto (x := 𝓝[(D : Set X)] y) (val_cont g y hy').norm.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (o.mem_nhds hy),
      mem_nhdsWithin_of_mem_nhds ((regPart A U).isOpen.mem_nhds hy')] with z hz' hV hu
    rw [hg z hu hz']
    exact i hV ⟨hu.1,hz'⟩
  obtain ⟨t,ht⟩ := normalLift iw ha hr (U := U) ⟨g,hw⟩
  refine ⟨t,reducedExt iw ha.1 _ _ ?_⟩
  intro y hy
  exact (val_res (Opens.infLELeft U D) t y hy.1).trans
    ((ht y ⟨hy.1.1,hy.2⟩).trans (hg y ⟨hy.1.1,hy.2⟩ hy.1.2))

lemma preAnalytic (f : HolomorphicMorphism B A) {Z : Set X} (h : SpaceAnalyticSubset A Z) :
    SpaceAnalyticSubset B (f.map ⁻¹' Z) := by
  intro y
  obtain ⟨W,hw,k,t,ht⟩ := h (f.map y)
  refine ⟨pre f W,hw,k,fun i => f.pull.hom.app (op W) (t i),fun z => ?_⟩
  apply (ht ⟨f.map z.val,z.property⟩).trans
  apply forall_congr'
  intro i
  exact (val_zero (t i) _ z.property).symm.trans
    (((val_pull f (t i) z.val z.property).symm.congr_left).trans
      (val_zero (A := B) (U := pre f W) _ _ z.property))

abbrev cut (A : ComplexSpace X) (U : Opens X) : regPart A U ⟶ U :=
  homOfLE inf_le_left

lemma liftSection (iw : Expected.integralWeak.{u}) (sl : Expected.spaceSingularLocus.{u})
    (f : HolomorphicMorphism B A) (hf : IsNormalization f) (s : weakSections A U) :
    ∃ t : Scalars (directImage f.map B.ring) U,
      (directImage f.map B.ring).obj.map (cut A U).op t =
        f.pull.hom.app (op (regPart A U)) s.val := by
  have hr : Dense (regularLocus B : Set Y) :=
    interior_compl_eq_empty_iff_dense.mp (sl B hf.2.1.1).2.1
  apply normalRemoval iw hf.2.1 hr (U := pre f U) (D := pre f (regularLocus A))
    hf.2.2.2.2.2 (preAnalytic f (sl A hf.1).1)
  intro y hy h
  obtain ⟨V,M,hv,H⟩ := s.property (f.map y) hy h
  refine ⟨M,?_⟩
  filter_upwards [(pre f V).isOpen.mem_nhds (show y ∈ pre f V from hv)] with z hz
  intro hr'
  obtain ⟨c,he,hm⟩ := H (f.map z) hz hr'
  have he' := (constantResidue A _).injective ((val_spec s.val _ hr').symm.trans he)
  exact le_of_eq_of_le (congrArg norm ((val_pull f s.val z hr').trans he')) hm

lemma sectionIso (iw : Expected.integralWeak.{u}) (sl : Expected.spaceSingularLocus.{u})
    (f : HolomorphicMorphism B A) (hf : IsNormalization f) (U : Opens X) :
    ∃ q : Scalars (directImage f.map B.ring) U ≃+* weakSections A U,
      ∀ t, f.pull.hom.app (op (regPart A U)) (q t).val =
        (directImage f.map B.ring).obj.map (cut A U).op t := by
  let P := directImage f.map B.ring
  let R := regPart A U
  let e : Scalars A.ring R ≃+* Scalars P R :=
    RingEquiv.ofBijective (f.pull.hom.app (op R)).hom (hf.2.2.2.2.1.2 R inf_le_right)
  let d := e.symm.toRingHom.comp (P.obj.map (cut A U).op).hom
  have eq (t : Scalars P U) : f.pull.hom.app (op R) (d t) = P.obj.map (cut A U).op t :=
    e.apply_symm_apply _
  have hb (t : Scalars P U) : d t ∈ weakSections A U := by
    apply descendBound f hf (U := U) t
    intro y hy
    have h := val_pull f (d t) y hy
    rw [eq] at h
    exact (val_res ((Opens.map f.map).map (cut A U)) (A := B) t y hy).symm.trans h
  let q := d.codRestrict (weakSections A U) hb
  have hi : Function.Injective q := by
    intro s t h
    have h' : d s = d t := congrArg Subtype.val h
    have hr : P.obj.map (cut A U).op s = P.obj.map (cut A U).op t := by
      rw [← eq,← eq,h']
    apply denseExt iw hf.2.1.1 hf.2.2.2.2.2 (U := pre f U)
    intro y hy hd
    let j := (Opens.map f.map).map (cut A U)
    have hval := congrArg (fun a : Scalars B.ring (pre f R) => val B a y) hr
    exact (val_res j (A := B) s y ⟨hy,hd⟩).symm.trans
      (hval.trans (val_res j (A := B) t y ⟨hy,hd⟩))
  have hs : Function.Surjective q := by
    intro s
    obtain ⟨t,ht⟩ := liftSection iw sl f hf s
    refine ⟨t,Subtype.ext (e.injective ?_)⟩
    exact (eq t).trans ht
  exact ⟨RingEquiv.ofBijective q ⟨hi,hs⟩,eq⟩

end FourVolumes.AN05.Normalization

namespace FourVolumes.AN05
open Normalization

theorem normalizationImage_conditional (iw : Expected.integralWeak.{u})
    (sl : Expected.spaceSingularLocus.{u}) : Expected.normalizationImage.{u} := by
  intro X Y A B f hf
  let P := directImage f.map B.ring
  choose q hq using sectionIso iw sl f hf
  have nat : ∀ {U V : Opens X} (i : V ⟶ U) (t : Scalars P U),
      q V (P.obj.map i.op t) = weakRestriction A i (q U t) := by
    intro U V i t
    apply Subtype.ext
    apply (hf.2.2.2.2.1.2 (regPart A V) inf_le_right).1
    change f.pull.hom.app _ (q V (P.obj.map i.op t)).val =
      f.pull.hom.app _ (A.ring.obj.map (regIncl A i).op (q U t).val)
    rw [hq]
    have hn := ConcreteCategory.congr_hom (f.pull.hom.naturality (regIncl A i).op) (q U t).val
    rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,hq] at hn
    refine Eq.trans ?_ hn.symm
    rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
      ← Functor.map_comp,← Functor.map_comp]
    rfl
  let E : P.obj ≅ (weakSheaf A).obj := NatIso.ofComponents
    (fun U => (q U.unop).toRingCatIso) (by
      intro U V i
      apply RingCat.hom_ext
      apply RingHom.ext
      intro t
      exact nat i.unop t)
  refine ⟨ObjectProperty.isoMk _ E,fun U s => ?_⟩
  exact (hq U ((q U).symm s)).symm.trans
    (congrArg (fun a : weakSections A U => f.pull.hom.app (op (regPart A U)) a.val)
      ((q U).apply_symm_apply s))

end FourVolumes.AN05

universe v8_closure_4dd357b7b328e686_u0
theorem _root_.«FourVolumes».«AN05».«normalizationImage» : _root_.«FourVolumes».«AN05».«Expected».«normalizationImage».{v8_closure_4dd357b7b328e686_u0} :=
  @_root_.«FourVolumes».«AN05».«normalizationImage_conditional».{v8_closure_4dd357b7b328e686_u0} (@_root_.«FourVolumes».«AN05».«integralWeak».{v8_closure_4dd357b7b328e686_u0}) (@_root_.«FourVolumes».«AN05».«spaceSingularLocus».{v8_closure_4dd357b7b328e686_u0})
