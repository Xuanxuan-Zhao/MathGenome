import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.FaceFlux
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C02_03
noncomputable section
open Set MeasureTheory Metric Filter P201 P201.SmoothFlux P102.U4.GraphPieces P102.U4.GraphArea
open P102.Sobolev.Geometry P102.Sobolev.Extension
open scoped InnerProductSpace Topology ContDiff
namespace FourVolumes.EQ01.C02_03
open Spec
set_option maxHeartbeats 900000
variable {m : ℕ} {S : Domain (m+1)} {U : Set (E m)} {ν F : E m → E m} {v : E m → ℝ}

private def Valid (S : Domain (m+1)) (ν F : E m → E m) (v : E m → ℝ) : Prop :=
  IntegrableOn (fun x => inner ℝ (F x) (gradient v x) + divergence F x * v x) S ∧
  Integrable (fun x => v x * inner ℝ (F x) (ν x)) (boundaryMeasure S) ∧
  (∫ x in S, inner ℝ (F x) (gradient v x) + divergence F x * v x) =
    ∫ x, v x * inner ℝ (F x) (ν x) ∂boundaryMeasure S

private lemma combine {w : E m → ℝ} (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w)
    (a : Valid S ν F v) (b : Valid S ν F w) : Valid S ν F (v + w) := by
  have h : ∀ x, gradient (v+w) x = gradient v x + gradient w x := by
    intro x
    ext i
    change fderiv ℝ (v+w) x _ = fderiv ℝ v x _ + fderiv ℝ w x _
    rw [fderiv_add (hv.differentiable one_ne_zero x) (hw.differentiable one_ne_zero x)]
    rfl
  unfold Valid
  simp only [h, inner_add_right, Pi.add_apply, mul_add, add_mul,
    add_add_add_comm (inner ℝ (F _) _) (inner ℝ (F _) _) (divergence F _ * _) _]
  refine ⟨a.1.add b.1, a.2.1.add b.2.1, ?_⟩
  rw [integral_add a.1 b.1, integral_add a.2.1 b.2.1, a.2.2, b.2.2]

private lemma vanish {x : E m} (h : x ∉ tsupport v) :
    v x = 0 ∧ gradient v x = 0 := by
  refine ⟨Classical.byContradiction fun hn => h (subset_tsupport v hn), ?_⟩
  ext i
  change fderiv ℝ v x _ = 0
  rw [fderiv_of_notMem_tsupport ℝ h, zero_apply]

private lemma localize (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v)
    (h : ∀ x ∈ tsupport v, ∃ V : Set (E m), IsOpen V ∧ x ∈ V ∧
      ∀ w, ContDiff ℝ 1 w → HasCompactSupport w → tsupport w ⊆ V → Valid S ν F w) :
    Valid S ν F v := by
  let P := fun K : Set (E m) => ∃ V : Set (E m), IsOpen V ∧ K ⊆ V ∧
      ∀ w, ContDiff ℝ 1 w → HasCompactSupport w → tsupport w ⊆ V → Valid S ν F w
  have hp : P (tsupport v) := by
    refine IsCompact.induction_on hc ?_ ?_ ?_ ?_
    · refine ⟨∅, isOpen_empty, Subset.rfl, fun w _ _ hs => ?_⟩
      have hz := fun x => vanish (v := w) (x := x) (fun hx => hs hx)
      simp [Valid, fun x => (hz x).1, fun x => (hz x).2]
    · rintro s t hst ⟨V,ho,ht,he⟩
      exact ⟨V,ho,hst.trans ht,he⟩
    · rintro s t ⟨V,ho,hs,ha⟩ ⟨W,ho',ht,hb⟩
      refine ⟨V ∪ W,ho.union ho',union_subset_union hs ht,?_⟩
      intro w hw hk hsub
      have hK : IsCompact (tsupport w \ W) := IsCompact.diff hk ho'
      obtain ⟨R,hR,hr,hrv,_⟩ := exists_open_between_and_isCompact_closure hK ho
        (fun x hx => (hsub hx.1).resolve_right hx.2)
      obtain ⟨T,_,hT,hkt,htr⟩ := exists_compact_closed_between hK hR hr
      obtain ⟨χ,hχ,_,hsχ,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1) hR hT htr
      have hd : ContDiff ℝ 1 (χ * w) := hχ.mul hw
      have hu : HasCompactSupport (χ * w) := hk.mul_left
      have hv' : tsupport (χ * w) ⊆ V :=
        tsupport_mul_subset_left.trans (show tsupport χ ⊆ V by unfold tsupport; rwa [hsχ])
      have hw' : tsupport (w - χ * w) ⊆ W := by
        intro x hx
        by_contra hn
        have hxw : x ∈ tsupport w :=
          (tsupport_sub w (χ * w) hx).elim id (fun h => tsupport_mul_subset_right h)
        apply notMem_tsupport_iff_eventuallyEq.mpr _ hx
        filter_upwards [isOpen_interior.mem_nhds (hkt ⟨hxw,hn⟩)] with y hy
        simp [(h1 y).mp (interior_subset hy)]
      have hz := combine (w := w - χ * w) hd (hw.sub hd) (ha _ hd hu hv') (hb _ (hw.sub hd) (hk.sub hu) hw')
      rwa [add_sub_cancel] at hz
    · intro x hx
      obtain ⟨V,ho,hx,he⟩ := h x hx
      exact ⟨V,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx),V,ho,Subset.rfl,he⟩
  obtain ⟨V,_,hs,he⟩ := hp
  exact he v hv hc hs

private lemma away (ha : ∀ x ∈ frontier (S : Set _), x ∉ tsupport v)
    (hb : IntegrableOn (fun x => inner ℝ (F x) (gradient v x) + divergence F x * v x) S)
    (he : (∫ x in S, inner ℝ (F x) (gradient v x) + divergence F x * v x) = 0) :
    Valid S ν F v := by
  have hz : (fun x => v x * inner ℝ (F x) (ν x)) =ᵐ[boundaryMeasure S] fun _ => 0 := by
    filter_upwards [P102.Trace.Ordinary.boundaryMeasure_ae_frontier S] with x hx
    simp [(vanish (ha x hx)).1]
  exact ⟨hb,(integrable_zero _ _ _).congr hz.symm,by rw [he, integral_congr_ae hz, integral_zero]⟩

private lemma flux (ho : IsOpen U) (hn : Oriented S U ν) (hf : Regular S U F)
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ U) :
    Valid S ν F v := by
  apply localize hv hc
  intro x hx
  by_cases hb : x ∈ frontier (S : Set _)
  · obtain ⟨C,hxC,hC,a,ha,hν⟩ := hn x ⟨hb,hs hx⟩
    refine ⟨patch C,(graphFrame m).toHomeomorph.isOpenMap _
      (chartImage_open C.frame C.graph_lipschitz),hxC,?_⟩
    intro w hw hk hwc
    obtain ⟨hd,ht,d,hcd,hed⟩ := hf
    exact FaceFlux.faceFlux S C a ha ν F w hν (hd.mono (inter_subset_inter_right _ hC))
      (ht.mono (inter_subset_inter_right _ hC))
      ⟨d,hcd.mono (inter_subset_inter_right _ hC),hed.mono (inter_subset_inter_right _ hC)⟩
      hw hk hwc
  rw [S.isOpen.frontier_eq] at hb
  by_cases hi : x ∈ S
  · let V := (S : Set (E m)) ∩ U
    have hV : IsOpen V := S.isOpen.inter ho
    refine ⟨V,hV,⟨hi,hs hx⟩,?_⟩
    intro w hw hk hwv
    apply away (fun y hy h => (S.isOpen.frontier_eq ▸ hy : y ∈ closure (S : Set _) \ S).2 (hwv h).1)
    all_goals
      have hW : ContDiff ℝ 1 (fun y => w y • F y) := by
        rw [contDiff_iff_contDiffAt]
        intro y
        by_cases hy : y ∈ tsupport w
        · exact hw.contDiffAt.smul ((hf.1 y (hwv hy)).contDiffAt (hV.mem_nhds (hwv hy)))
        · apply (contDiffAt_const (c := (0 : E m))).congr_of_eventuallyEq
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
          simp [hz]
      have hiW := interior_divergence S _ hW hk.smul_right
        ((tsupport_smul_subset_left w F).trans (hwv.trans inter_subset_left))
      have he : divergence (fun y => w y • F y) =
          fun y => inner ℝ (F y) (gradient w y) + divergence F y * w y := by
        funext y
        by_cases hy : y ∈ tsupport w
        · exact divergence_product F w y (hf.1.differentiableOn one_ne_zero y (hwv hy)
            |>.differentiableAt (hV.mem_nhds (hwv hy))) (hw.differentiable one_ne_zero y)
        · rw [divergence_eq_zero_of_not_mem_tsupport (fun z => w z • F z) (x := y)
            (fun h => hy (tsupport_smul_subset_left w F h))]
          simp [(vanish hy).1,(vanish hy).2]
      rw [← he]
    · exact hiW.1
    · exact hiW.2
  · refine ⟨(closure (S : Set (E m)))ᶜ,isClosed_closure.isOpen_compl,fun h => hb ⟨h,hi⟩,?_⟩
    intro w _ _ hw
    have hz : (fun y => inner ℝ (F y) (gradient w y) + divergence F y * w y)
        =ᵐ[volume.restrict (S : Set _)] fun _ => 0 := by
      filter_upwards [ae_restrict_mem S.isOpen.measurableSet] with y hy
      obtain ⟨a,b⟩ := vanish (v := w) (x := y) (fun h => hw h (subset_closure hy))
      simp [a,b]
    exact away (fun y hy h => hw h (frontier_subset_closure hy))
      ((integrable_zero _ _ _).congr hz.symm) (by rw [integral_congr_ae hz, integral_zero])

private lemma splitFlux (ho : IsOpen U) (hn : Oriented S U ν) (hf : Regular S U F)
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ U) :
    IntegrableOn (fun x => v x * inner ℝ (F x) (ν x)) U (boundaryMeasure S) ∧
    (∫ x in S, inner ℝ (F x) (gradient v x)) + (∫ x in S, divergence F x * v x) =
      ∫ x in U, v x * inner ℝ (F x) (ν x) ∂boundaryMeasure S := by
  obtain ⟨hi,hb,he⟩ := flux ho hn hf (hv.of_le (by simp)) hc hs
  obtain ⟨d,hd,hd'⟩ := hf.2.2
  let K := closure (S : Set (E m)) ∩ tsupport v
  have hk : IsCompact K := IsCompact.inter_left hc isClosed_closure
  have hk' : IntegrableOn (fun x => d x * v x) K :=
    ((hd.mono (inter_subset_inter_right _ hs)).mul hv.continuous.continuousOn).integrableOn_compact hk
  have hi' : IntegrableOn (fun x => divergence F x * v x) S := by
    apply ((integrable_indicator_iff hk.measurableSet).mpr hk').integrableOn.congr
    filter_upwards [ae_restrict_mem S.isOpen.measurableSet] with x hx
    by_cases h : x ∈ tsupport v
    · rw [indicator_of_mem (show x ∈ K from ⟨subset_closure hx,h⟩),hd' (show x ∈ _ from ⟨hx,hs h⟩)]
    · rw [indicator_of_notMem (show x ∉ K from fun hh => h hh.2), (vanish h).1, mul_zero]
  have ha : IntegrableOn (fun x => inner ℝ (F x) (gradient v x)) S := by
    simpa only [Pi.sub_def,add_sub_cancel_right] using hi.sub hi'
  refine ⟨hb.integrableOn,?_⟩
  rw [← integral_add ha hi',he,setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  rw [(vanish (mt (@hs x) hx)).1,zero_mul]

theorem jump : Spec.jump := by
  intro m U ho A B _ hab _ ν F G hn hn' hf hg v hv hc hs
  obtain ⟨ia,ea⟩ := splitFlux ho hn hf hv hc hs
  obtain ⟨ib,eb⟩ := splitFlux ho hn' hg hv hc hs
  have hμ : (boundaryMeasure A).restrict U = (boundaryMeasure B).restrict U := by
    unfold boundaryMeasure P201Specs.boundaryMeasure P102.Trace.Ordinary.boundaryMeasure
    rw [Measure.restrict_restrict ho.measurableSet,Measure.restrict_restrict ho.measurableSet,
      inter_comm U,hab,inter_comm]
  unfold IntegrableOn at ib
  rw [← hμ] at ib eb
  simp only [Pi.neg_apply,inner_neg_right,mul_neg] at ib eb
  rw [integral_neg] at eb
  simp only [inner_sub_left,mul_sub]
  rw [integral_sub (by simpa using ib.neg) ia]
  linarith

private lemma oriented_univ (hS : IsBoundedLipschitzOpen S)
    (hn : P201Specs.SmoothFlux.IsGeometricNormalField S ν) : Oriented S univ ν := by
  intro x hx
  let e := graphFrame m
  have hp : e.symm x ∈ frontier (geometricOpen e S : Set (Ambient m)) := by
    change e.symm x ∈ frontier (e.toHomeomorph ⁻¹' (S : Set _))
    rw [← e.toHomeomorph.preimage_frontier]
    simpa [mem_preimage] using hx.1
  obtain ⟨C,hC⟩ := hS.2.2 _ hp
  obtain ⟨a,ha⟩ := gradient_existence m ⟨ball C.center C.radius,isOpen_ball⟩
    C.graphFunction C.constant C.graph_lipschitz
  refine ⟨C,⟨e.symm x,?_,e.apply_symm_apply x⟩,subset_univ _,a,ha,
    geometric_normal_chart_ae S C a ha ν hn⟩
  exact (C.boundary.symm.subset ⟨_,⟨_,mem_ball_self C.radius_pos,rfl⟩,hC⟩).2

private lemma constDiv (a : E m) (x : E m) : divergence (fun _ => a) x = 0 := by
  simp [divergence,P201Specs.divergence]

private lemma axis (i : Fin (m+1)) (a : E m) :
    inner ℝ (coordinate (m+1) i) a = a i := by
  simpa [coordinate,P201Specs.coordinate,P102.U4.coordinateVector,EuclideanSpace.basisFun_apply] using EuclideanSpace.inner_single_left i (1 : ℝ) a

theorem extension : Spec.extension := by
  intro m S hS ν hn u hu i v hv hc
  let F := fun x => u x • coordinate (m+1) i
  have he : EqOn (divergence F) (fun x => gradient u x i) (S : Set (E m)) := by
    intro x hx
    have hx' : DifferentiableAt ℝ u x :=
      (hu.1.differentiableOn (by simp) x hx).differentiableAt (S.isOpen.mem_nhds hx)
    exact (divergence_product (fun _ => coordinate (m+1) i) u x (differentiableAt_const _) hx').trans
      (by change inner ℝ (coordinate (m+1) i) (gradient u x) +
            divergence (fun _ => coordinate (m+1) i) x * u x = _
          rw [axis,constDiv,zero_mul,add_zero])
  have hr : Regular S univ F := by
    unfold Regular
    simp only [inter_univ]
    obtain ⟨d,hd,he'⟩ := hu.2.2 {i} (by simp)
    refine ⟨(hu.1.of_le (by simp)).smul contDiffOn_const,
      hu.2.1.smul continuousOn_const,d,hd,?_⟩
    intro x hx
    apply Eq.trans _ (he hx).symm
    have h := he' hx
    change d x = P102.U4.multiPartial u {i} x at h
    simpa only [P102.U4.multiPartial, Multiset.sort_singleton, P102.U4.partialWord] using h
  have h := (splitFlux isOpen_univ (oriented_univ hS hn) hr hv hc (subset_univ _)).2
  have hd : (∫ x in S, divergence F x * v x) = ∫ x in S, gradient u x i * v x :=
    setIntegral_congr_fun S.isOpen.measurableSet fun x hx => congrArg (· * v x) (he hx)
  rw [hd,setIntegral_univ] at h
  simp only [F,inner_smul_left,RCLike.conj_to_real,axis] at h
  linarith

theorem plane : Spec.plane := by
  intro m
  constructor
  · intro x hx
    have h : Continuous (fun y : E m => y (Fin.last m)) := PiLp.continuous_apply _ _ _
    rcases lt_or_gt_of_ne hx with hn | hp
    · refine (divergence_congr_of_eventuallyEq ?_).trans (constDiv 0 x)
      filter_upwards [h.continuousAt.eventually (gt_mem_nhds hn)] with y hy
      exact ite_eq_right (not_lt.mpr (le_of_lt hy))
    · refine (divergence_congr_of_eventuallyEq ?_).trans
        (constDiv (coordinate (m+1) (Fin.last m)) x)
      filter_upwards [h.continuousAt.eventually (lt_mem_nhds hp)] with y hy
      exact ite_eq_left hy
  intro v hv hc
  let e := graphFrame m
  let W : Ambient m → Ambient m := fun z => WithLp.toLp 2 ((0 : Space m),v (e z))
  have hv' : ContDiff ℝ 1 v := hv.of_le (by simp)
  have hw : ContDiff ℝ 1 W :=
    (WithLp.linearEquiv 2 ℝ (Space m × ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_const.prodMk (hv'.comp e.contDiff))
  have hk : HasCompactSupport W :=
    (hc.comp_homeomorph e.toHomeomorph).comp_left
      (g := fun t : ℝ => WithLp.toLp 2 ((0 : Space m),t)) rfl
  let D := epigraphSide (⊤ : TopologicalSpace.Opens (Space m)) (fun _ => 0)
  have he := (vertical_epigraph (⊤ : TopologicalSpace.Opens (Space m)) (fun _ => 0)
    0 ((LipschitzWith.const _).lipschitzOnWith) W hw hk).2.2
  change (∫ z in D, fderiv ℝ (v ∘ e) z (WithLp.toLp 2 ((0 : Space m),(1 : ℝ)))) =
    -(∫ y : Space m in univ, v (e (WithLp.toLp 2 (y,(0 : ℝ))))) at he
  rw [setIntegral_univ] at he
  rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding]
  apply neg_eq_iff_eq_neg.mpr
  refine Eq.trans ?_ he
  rw [← integral_indicator (isOpen_epigraphSide _ _ continuousOn_const).measurableSet]
  apply integral_congr_ae
  filter_upwards with z
  have hz : (e z) (Fin.last m) = z.ofLp.2 := by
    have h : (e.symm (e z)).ofLp.2 = (e z) (Fin.last m) :=
      P102.Trace.Ordinary.alignedCoordinates_height m _
    rwa [LinearIsometryEquiv.symm_apply_apply,eq_comm] at h
  have hd : z ∈ D ↔ 0 < z.ofLp.2 := ⟨fun h => h.2,fun h => ⟨trivial,h⟩⟩
  by_cases h : 0 < z.ofLp.2
  · rw [indicator_of_mem (hd.mpr h),stepFlux,hz,ite_eq_left h,axis]
    change fderiv ℝ v (e z) (coordinate (m+1) (Fin.last m)) = _
    rw [fderiv_comp z (hv'.differentiable one_ne_zero _) (e.differentiable _),
      ContinuousLinearMap.comp_apply,e.fderiv]
    change _ = fderiv ℝ v (e z) (graphFrame m _)
    rw [← graphFrame_symm_vertical,LinearIsometryEquiv.apply_symm_apply]
  · rw [indicator_of_notMem (mt hd.mp h),stepFlux,hz,ite_eq_right h,inner_zero_left]

end FourVolumes.EQ01.C02_03
