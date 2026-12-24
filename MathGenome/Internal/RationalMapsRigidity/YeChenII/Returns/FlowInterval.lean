import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.FlowInterval
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtFirst
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.Flowbox
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.FlowPeriods
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtHits
noncomputable section

open Filter Set Metric
open scoped Topology ContDiff

namespace YeChenII

open RtFlowDataSpec FlowboxSpec FlowPeriodsSpec FormSpec RtCompleteSpec RtFirstSpec
open RtHitsSpec FlowIntervalSpec Specs.YeChenII.FlowExist
open RtCylDataSpec (CylinderData CylinderEnd)
open RtEndChartSpec (height scale chart radius strip)
local notation "FlowDomain" => RtFlowDataSpec.FlowDomain
open private cylinderGeometry cylinder_geometry innerRadius innerRadius_nonneg
  norm_chart' radius_lt_radius' compact_radial_band analytic_dslope from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.Form
open private disk_cap_eq_sphere chart_cap_image directed_height_point form_poles
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.FlowPeriods
open private completeTrajectory from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtComplete

private def ReturnGeometry (D : FlowDomain) : Prop :=
  match D with
  | .disk .. => True
  | .cylinder C =>
    C.heights.lower ≠ ⊤ ∧ C.heights.upper ≠ ⊥ ∧
    (∃ s : CylinderEnd, ∃ y : ℝ, C.heights.endpoint s = (y : EReal)) ∧
    C.truncatedHeights.lower < ((0 : ℝ) : EReal) ∧
    ((0 : ℝ) : EReal) < C.truncatedHeights.upper ∧
    (∃ m : ℝ, RtCylDataSpec.CylinderCaps C m) ∧
    RtCylDataSpec.CylinderLiftOnStrip C

private theorem mem_caps {D : FlowDomain} {z : ℂ} :
    z ∈ D.caps ↔ ∃ c : D.capIndices, z ∈ flowCap D c := by
  simp only [RtFlowDataSpec.FlowDomain.caps, flowCap, mem_iUnion]
  exact ⟨fun ⟨c, hc, hz⟩ => ⟨⟨c, hc⟩, hz⟩, fun ⟨c, hz⟩ => ⟨c.val, c.property, hz⟩⟩

private theorem radialFrontier {r R : ℝ} (hr : 0 ≤ r) (hR : r < R) :
    frontier {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} =
      sphere 0 R ∪ (if r = 0 then ∅ else sphere 0 r) := by
  have hband : {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} = closedBall 0 R ∩ (ball 0 r)ᶜ := by
    ext z
    simp [dist_zero_right, not_lt, and_comm]
  rw [hband, (isClosed_closedBall.inter isOpen_ball.isClosed_compl).frontier_eq,
    interior_inter, interior_closedBall _ (hr.trans_lt hR).ne', interior_compl]
  by_cases h : r = 0
  · subst r
    simp [closedBall_sdiff_ball]
  · rw [closure_ball _ h, ite_eq_right h]
    ext z
    simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff, mem_closedBall, mem_ball,
      mem_union, mem_sphere, dist_zero_right, not_lt, not_and, not_not]
    constructor
    · rintro ⟨⟨ho, hi⟩, hn⟩
      by_cases he : ‖z‖ < R
      · exact Or.inr ((hn he).antisymm hi)
      · exact Or.inl (ho.antisymm (le_of_not_gt he))
    · rintro (he | he) <;> rw [he]
      · exact ⟨⟨le_rfl, hR.le⟩, fun hn => (lt_irrefl _ hn).elim⟩
      · exact ⟨⟨hR.le, le_rfl⟩, fun _ => le_rfl⟩

private theorem cylinderRegion {C : CylinderData} (h : ReturnGeometry (.cylinder C)) :
    let D := FlowDomain.cylinder C
    IsCompact D.compactification ∧ IsOpen D.omega ∧ D.caps = frontier D.compactification ∧
      ∀ c c' : D.capIndices, c ≠ c' → Disjoint (flowCap D c) (flowCap D c') := by
  let D := FlowDomain.cylinder C
  obtain ⟨hlo, hhi, hcap, hzlo, hzhi, _, _⟩ := h
  obtain ⟨upper, a, b, hs, hΩ, _, hEnd, hEnd', hbdy, hbdy'⟩ := cylinder_geometry hlo hhi hcap
  have hab : ∀ t ∈ b, a < t := by
    have hz : (0 : ℂ) ∈ D.omegaLift := by
      change C.truncatedHeights.lower < ((Complex.im 0 + 0 : ℝ) : EReal) ∧
        ((Complex.im 0 - 0 : ℝ) : EReal) < C.truncatedHeights.upper
      simpa using And.intro hzlo hzhi
    rw [hΩ] at hz
    exact fun t ht => hz.1.trans (hz.2 _ ht)
  have hr : innerRadius b < radius a := by
    cases b with
    | none => exact Real.exp_pos _
    | some t => exact radius_lt_radius'.mpr (hab t (by simp))
  have hq : D.project = chart upper := by
    funext z
    change Complex.exp (D.exponentialFactor * z) = _
    rw [hs, chart]
  have ho : D.omega = RtEndChartSpec.chartDomain a b := by
    change D.project '' D.omegaLift = _
    rw [hq, hΩ]
    exact Subset.antisymm (stripExponential upper a b).1.image_subset
      (stripExponential upper a b).2.1
  have hcImage (s : CylinderEnd) :
      (D.project ∘ D.capLift (some s)) '' Icc (0 : ℝ) 1 =
        sphere 0 (radius (if upper then C.capHeight s else -C.capHeight s)) :=
    chart_cap_image hq s
  have hheight {y : ℝ} (hy : y = a ∨ y ∈ b) : ∃ s ∈ D.finiteEnds,
      (if upper then C.capHeight s else -C.capHeight s) = y := by
    let z : ℂ := ((if upper then y else -y) : ℂ) * Complex.I
    have hz : height upper z = y := directed_height_point upper y
    obtain ⟨s, hse, hsi⟩ := hbdy z (by rw [hz]; exact hy)
    exact ⟨s, hse, by simpa [height, hsi] using hz⟩
  have hc : D.caps = sphere 0 (radius a) ∪
      (if innerRadius b = 0 then ∅ else sphere 0 (innerRadius b)) := by
    ext z
    rw [mem_caps]
    constructor
    · rintro ⟨⟨c, s, hs', rfl⟩, hz⟩
      change z ∈ (D.project ∘ D.capLift (some s)) '' Icc (0 : ℝ) 1 at hz
      rw [hcImage] at hz
      have hy : (if upper then C.capHeight s else -C.capHeight s) = a ∨
          (if upper then C.capHeight s else -C.capHeight s) ∈ b := by
        simpa [height, Complex.mul_im] using
          hbdy' s hs' ((C.capHeight s : ℂ) * Complex.I) (by simp [Complex.mul_im])
      rcases hy with hy | hy
      · exact Or.inl (hy ▸ hz)
      · cases b with
        | none => simp at hy
        | some t =>
          have he := (Option.mem_some_iff.mp hy).symm
          have ht : radius t ≠ 0 := (Real.exp_pos _).ne'
          exact Or.inr (by simpa [innerRadius, ht, he] using hz)
    · intro hz
      have hmem (y : ℝ) (hy : y = a ∨ y ∈ b) (hz : z ∈ sphere 0 (radius y)) :
          ∃ c : D.capIndices, z ∈ flowCap D c := by
        obtain ⟨s, hs', he⟩ := hheight hy
        refine ⟨⟨some s, s, hs', rfl⟩, ?_⟩
        change z ∈ (D.project ∘ D.capLift (some s)) '' Icc (0 : ℝ) 1
        rwa [hcImage, he]
      rcases hz with hz | hz
      · exact hmem a (Or.inl rfl) hz
      · cases b with
        | none => simp [innerRadius] at hz
        | some t =>
          have ht : radius t ≠ 0 := (Real.exp_pos _).ne'
          exact hmem t (Or.inr (by simp)) (by simpa [innerRadius, ht] using hz)
  have hfilled : D.filledPoints = if b = none then {0} else ∅ := by
    by_cases hb : b = none
    · rw [ite_eq_left hb]
      obtain ⟨s, hs', _⟩ := hEnd' hb
      exact Subset.antisymm (fun _ ⟨_, _, he⟩ => he.symm)
        (fun _ he => ⟨s, hs', he.symm⟩)
    · rw [ite_eq_right hb]
      exact eq_empty_of_forall_notMem fun _ ⟨s, hs', _⟩ => hb (hEnd s hs').1
  have hS : D.compactification = {z : ℂ | innerRadius b ≤ ‖z‖ ∧ ‖z‖ ≤ radius a} := by
    change D.omega ∪ D.caps ∪ D.filledPoints = _
    rw [ho, hc, hfilled]
    ext z
    have hr' : 0 < radius a := Real.exp_pos _
    cases b with
    | none =>
      simp [RtEndChartSpec.chartDomain, innerRadius]
      by_cases hz : z = 0
      · simp [hz, hr'.le]
      · simp [hz, le_iff_lt_or_eq]
    | some t =>
      have ht : radius t < radius a := hr
      have ht' : radius t ≠ 0 := (Real.exp_pos _).ne'
      simp [RtEndChartSpec.chartDomain, innerRadius, ht']
      constructor
      · rintro (h | h | h)
        · exact ⟨h.1.le, h.2.le⟩
        · exact ⟨h ▸ ht.le, h.le⟩
        · exact ⟨h.ge, h ▸ ht.le⟩
      · intro ⟨hl, hu⟩
        rcases hl.lt_or_eq with hl | hl
        · rcases hu.lt_or_eq with hu | hu
          · exact Or.inl ⟨hl, hu⟩
          · exact Or.inr (Or.inl hu)
        · exact Or.inr (Or.inr hl.symm)
  refine ⟨hS ▸ compact_radial_band a b, ho ▸ ?_, ?_, ?_⟩
  · exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  · rw [hS, radialFrontier (innerRadius_nonneg _) hr, hc]
  · rintro ⟨c, s, hs', rfl⟩ ⟨c', s', hs'', rfl⟩ hne
    have hsne : s ≠ s' := fun he => hne (Subtype.ext (congrArg some he))
    apply disjoint_left.mpr
    intro z hz hz'
    change z ∈ (D.project ∘ D.capLift (some s)) '' Icc (0 : ℝ) 1 at hz
    change z ∈ (D.project ∘ D.capLift (some s')) '' Icc (0 : ℝ) 1 at hz'
    rw [hcImage, mem_sphere, dist_zero_right] at hz hz'
    have he : (if upper then C.capHeight s else -C.capHeight s) =
        (if upper then C.capHeight s' else -C.capHeight s') := by
      have hinj : Function.Injective radius :=
        (show StrictAnti radius from fun _ _ h => radius_lt_radius'.mpr h).injective
      exact hinj (hz.symm.trans hz')
    have he' : C.capHeight s = C.capHeight s' := by cases upper <;> simpa using he
    have hstrict : C.capHeight .lower < C.capHeight .upper := by
      have hfinite : ∀ e : CylinderEnd, ∃ y : ℝ, C.heights.endpoint e = (y : EReal) := by
        intro e
        cases s <;> cases s' <;> cases e <;> first | contradiction | exact hs' | exact hs''
      obtain ⟨x, hx⟩ := hfinite .lower
      obtain ⟨y, hy⟩ := hfinite .upper
      change C.heights.lower = (x : EReal) at hx
      change C.heights.upper = (y : EReal) at hy
      simp [RtCylDataSpec.CylinderData.truncatedHeights, hx] at hzlo
      simp [RtCylDataSpec.CylinderData.truncatedHeights, hy] at hzhi
      linarith
    cases s <;> cases s' <;> first | contradiction | linarith

private theorem returnRegion (D : FlowDomain) (h : ReturnGeometry D) :
    IsCompact D.compactification ∧ IsOpen D.omega ∧ D.caps = frontier D.compactification ∧
      ∀ c c' : D.capIndices, c ≠ c' → Disjoint (flowCap D c) (flowCap D c') := by
  cases D with
  | cylinder C => exact cylinderRegion h
  | disk W Δ =>
    let D := FlowDomain.disk W Δ
    have ho : D.omega = ball 0 1 := Set.image_id _
    have hc : D.caps = sphere 0 1 := disk_cap_eq_sphere W Δ
    have hf : D.filledPoints = ∅ := by simp [D, RtFlowDataSpec.FlowDomain.filledPoints,
      RtFlowDataSpec.FlowDomain.filledEnds]
    have hS : D.compactification = closedBall 0 1 := by
      change D.omega ∪ D.caps ∪ D.filledPoints = _
      rw [ho, hc, hf, union_empty, union_comm, sphere_union_ball]
    refine ⟨hS ▸ isCompact_closedBall _ _, ho ▸ isOpen_ball, ?_, ?_⟩
    · rw [hS, frontier_closedBall _ one_ne_zero, hc]
    · intro c c' hne
      exact (hne (Subtype.ext (by
        have h₁ : c.val = none := by simpa [D, RtFlowDataSpec.FlowDomain.capIndices] using c.property
        have h₂ : c'.val = none := by simpa [D, RtFlowDataSpec.FlowDomain.capIndices] using c'.property
        exact h₁.trans h₂.symm))).elim


private theorem simpleTimePole_of_flowSimplePole {form : ℂ → ℂ} {p r : ℂ}
    (h : FlowSimplePole form p r) : SimpleTimePole form p r := by
  obtain ⟨g, hg, hgr, hr, he⟩ := h
  have hd := analytic_dslope hg
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hd.eventually_analyticAt
  obtain ⟨s, hs, hEq⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp he
  refine ⟨hr, min R s, lt_min hR hs, dslope g p, ?_, ?_⟩
  · exact fun z hz => (hball (ball_subset_ball (min_le_left _ _) hz)).differentiableAt.differentiableWithinAt
  · intro z hz hne
    have hgz := hEq ⟨ball_subset_ball (min_le_right _ _) hz, hne⟩
    rw [dslope_of_ne _ hne, slope, smul_eq_mul, hgr, ← hgz]
    simp only [vsub_eq_sub]
    field_simp [sub_ne_zero.mpr hne]
    ring

private theorem analyticReturnCollar {D : FlowDomain} {η : ℝ} (H : FlowFormAt D η)
    (hS : IsClosed D.compactification) (hcaps : D.caps = frontier D.compactification) :
    let S := D.compactification
    let P := flowPoleSet D
    let X := flowCoordinateField D η
    let form := flowCoordinateForm D η
    P ⊆ S ∧ (∀ p ∈ P, X p = 0 ∧ ∃ r, 0 ≤ r.re ∧ SimpleTimePole form p r) ∧
    ∃ U, IsOpen U ∧ S ⊆ U ∧ DifferentiableOn ℂ X U ∧
      DifferentiableOn ℂ form (U \ P) ∧ ∀ z ∈ U \ P, form z * X z = 1 := by
  let S := D.compactification
  let P := flowPoleSet D
  let X := flowCoordinateField D η
  let form := flowCoordinateForm D η
  have hPS : P ⊆ S := by
    rintro _ (⟨z, ⟨hz, _⟩, rfl⟩ | hf)
    · exact Or.inl (Or.inl ⟨z, hz, rfl⟩)
    · exact Or.inr hf
  have hPi : P ⊆ interior S := by
    intro p hp
    by_contra hn
    have hb : p ∈ D.caps := hcaps.symm ▸ (hS.frontier_eq.symm ▸ ⟨hPS hp, hn⟩)
    exact disjoint_left.mp H.2.1 hp hb
  have hpnb (p : ℂ) : ∀ᶠ z in 𝓝 p, z ∉ P \ {p} :=
    (H.1.sdiff.isClosed).compl_mem_nhds (fun h => h.2 rfl)
  have hpform (p : ℂ) (hp : p ∈ P) :
      ∀ᶠ z in 𝓝[≠] p, z ∈ S \ P := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hpnb p),
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hPi hp)),
      self_mem_nhdsWithin] with z hne hz hzp
    exact ⟨hz, fun hp' => hne ⟨hp', hzp⟩⟩
  refine ⟨hPS, ?_, ?_⟩
  · intro p hp
    obtain ⟨r, hPole, hre⟩ := form_poles H hp
    refine ⟨?_, r, hre, simpleTimePole_of_flowSimplePole hPole⟩
    obtain ⟨g, hg, hgr, hr, he⟩ := hPole
    have heq : (fun z => g z * X z) =ᶠ[𝓝[≠] p] fun z => z - p := by
      filter_upwards [he, hpform p hp] with z hz hzS
      change (z - p) * form z = g z at hz
      rw [← hz, mul_assoc, (H.2.2.2.2.1 z hzS).2, mul_one]
    have hval := tendsto_nhds_unique_of_eventuallyEq
      ((hg.continuousAt.mul (H.2.2.1 p (hPS hp)).continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
      (((continuous_id.sub continuous_const).continuousAt (x := p)).tendsto.mono_left nhdsWithin_le_nhds)
      heq
    exact (mul_eq_zero.mp (by simpa [hgr] using hval : r * X p = 0)).resolve_left hr
  · let V := {z | AnalyticAt ℂ X z ∧
        (z ∉ P → AnalyticAt ℂ form z ∧ form z * X z = 1)}
    have hSV : S ⊆ interior V := by
      intro z hz
      rw [mem_interior_iff_mem_nhds]
      have hX := (H.2.2.1 z hz).eventually_analyticAt
      by_cases hp : z ∈ P
      · have hS' := mem_interior_iff_mem_nhds.mp (hPi hp)
        filter_upwards [hX, hS'] with q hq hqS
        exact ⟨hq, fun hqp => ⟨H.2.2.2.1 q ⟨hqS, hqp⟩, (H.2.2.2.2.1 q ⟨hqS, hqp⟩).2⟩⟩
      · obtain ⟨W, hW, hzW, Q, hQ⟩ := H.2.2.2.2.2.2.2 z ⟨hz, hp⟩
        have ha := (H.2.2.2.1 z ⟨hz, hp⟩).eventually_analyticAt
        filter_upwards [hX, ha, hW.mem_nhds hzW] with q hq hqa hqW
        exact ⟨hq, fun _ => ⟨hqa, (hQ q hqW).2⟩⟩
    exact ⟨interior V, isOpen_interior, hSV,
      fun z hz => (interior_subset hz).1.differentiableAt.differentiableWithinAt,
      fun z hz => ((interior_subset hz.1).2 hz.2).1.differentiableAt.differentiableWithinAt,
      fun z hz => ((interior_subset hz.1).2 hz.2).2⟩

private theorem sectionDeriv {D : FlowDomain} {η M : ℝ} {σ : ℂ}
    {p inverse : ℂ → ℂ} {U : Set ℂ}
    (H : FlowInitialSquare D η M σ p U inverse)
    (hInit : InitialTrajectories D η M (flowInitialChart σ inverse)) :
    let Φ := flowInitialChart σ inverse
    let sectionMap := D.project ∘ flowTransversal Φ
    InjOn sectionMap (flowTransversalHeights M) ∧
      ∀ v ∈ flowTransversalHeights M,
        HasDerivAt sectionMap (Complex.I * flowCoordinateField D η (sectionMap v)) v := by
  let Φ := flowInitialChart σ inverse
  have hpoint (v : ℝ) (hv : v ∈ flowTransversalHeights M) : RtFlowDataSpec.flowPoint 0 v ∈ U := by
    apply H.2.2.2.2.2.2.2.1
    refine ⟨by simpa [RtFlowDataSpec.flowPoint] using H.1.le, ?_⟩
    rw [show (RtFlowDataSpec.flowPoint 0 v).im = v by simp [RtFlowDataSpec.flowPoint]]
    exact abs_le.mpr ⟨by linarith [hv.1, H.1], by linarith [hv.2, H.1]⟩
  refine ⟨?_, ?_⟩
  · intro v hv u hu he
    have he' := H.2.2.2.2.2.2.2.2.2.2.2.2.1 (hpoint v hv) (hpoint u hu) he
    simpa [RtFlowDataSpec.flowPoint] using congrArg Complex.im he'
  · intro v hv
    have hp : Differentiable ℂ D.project := by
      cases D with
      | disk W Δ => exact differentiable_id
      | cylinder C =>
        exact Complex.differentiable_exp.comp (differentiable_id.const_mul _)
    have hd : HasDerivAt (D.project ∘ Φ) _ (RtFlowDataSpec.flowPoint 0 v) :=
      hp.differentiableAt.hasDerivAt.comp _
      (H.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (hpoint v hv)).1
    have htime : HasDerivAt (fun t : ℝ => RtFlowDataSpec.flowPoint t v) (1 : ℂ) 0 := by
      simpa [RtFlowDataSpec.flowPoint] using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).add_const
        ((v : ℂ) * Complex.I)
    have hheight : HasDerivAt (RtFlowDataSpec.flowPoint 0) Complex.I v := by
      change HasDerivAt (fun y => RtFlowDataSpec.flowPoint 0 y) Complex.I v
      simpa [RtFlowDataSpec.flowPoint] using (Complex.ofRealCLM.hasDerivAt (x := v)).mul_const Complex.I
    have hvel := (hInit v hv).2.1 0 ⟨by linarith [H.1], H.1⟩
    have he := ((hd.scomp 0 htime).deriv).symm.trans (show
      deriv ((D.project ∘ Φ) ∘ fun t => RtFlowDataSpec.flowPoint t v) 0 =
        flowCoordinateField D η ((D.project ∘ Φ) (RtFlowDataSpec.flowPoint 0 v)) from hvel.2.2.deriv)
    rw [one_smul] at he
    have hd' := hd.scomp v hheight
    rw [smul_eq_mul, he] at hd'
    exact hd'


private theorem equilibrium {F : Field} (hF : F.domain = univ)
    (hC : C1 F) (hTime : ∀ x, (timeInterval F x).carrier = univ)
    {x : ℂ} (hx : velocity F x = 0) (t : ℝ) : flow F t x = x := by
  have hdom : x ∈ F.domain := by simp [hF]
  have ht : ∀ s, s ∈ (timeInterval F x).carrier := by simp [hTime]
  have hc : Trajectory F (timeInterval F x) (fun _ => x) :=
    ⟨contDiffOn_const, fun _ _ => hdom, fun s _ => by
      change HasDerivAt (fun _ : ℝ => x) (velocity F x) s
      rw [hx]
      exact hasDerivAt_const s x⟩
  exact ((YeChenII.FlowExist.maximalTrajectory F hC x hdom).2.2.2 _ _ hc (ht 0) rfl).2 (ht t)

private theorem flowIntervalAt
    (hHeight : firstReturnBeforeCaps_height_le_type)
    {D : FlowDomain} {η M a b : ℝ} {σ : ℂ} {p inverse : ℂ → ℂ}
    {U : Set ℂ} {F : Field}
    (hBox : FlowInitialSquare D η M σ p U inverse)
    (hInit : InitialTrajectories D η M (flowInitialChart σ inverse))
    (hPer : FlowPeriodsAt D η)
    (hGeom : ReturnGeometry D)
    (hF : CompleteExtension D.compactification (flowCoordinateField D η) F)
    (hI : FlowReturnInterval M a b)
    (hmargin : flowBoundaryLength D η < min (a - -(M / 2)) (M / 2 - b))
    (hFree : ∀ c : D.capIndices,
      Disjoint (Icc a b) (firstCapHeights D M (flowInitialChart σ inverse) F c)) :
    ∃ T δ, let Φ := flowInitialChart σ inverse
      let sectionMap := D.project ∘ flowTransversal Φ
      let P := returnMap F sectionMap
      |δ| ≤ flowBoundaryLength D η ∧
      FlowFirstReturn D η M a b T δ Φ (flow F) ∧
      InjOn P (timeStrip (Ico 0 T) (Ioo a b)) ∧
      ∀ w ∈ timeStrip (Icc 0 T) (Ioo a b),
        HasDerivAt P (flowCoordinateField D η (P w)) w := by
  let Φ := flowInitialChart σ inverse
  let S := D.compactification
  let X := flowCoordinateField D η
  let form := flowCoordinateForm D η
  let poles := flowPoleSet D
  let sectionMap := D.project ∘ flowTransversal Φ
  have hM := hBox.1
  have hJ : Icc a b ⊆ flowTransversalHeights M :=
    Icc_subset_Icc (by linarith [hI.1]) hI.2.2.1.le
  obtain ⟨hS, hOpen, hCaps, hDisjoint⟩ := returnRegion D hGeom
  obtain ⟨hPS, hpole, V, hV, hSV, hX, hform, hrec⟩ := analyticReturnCollar hPer.1 hS.isClosed hCaps
  have hComplete := hF
  obtain ⟨hdom, hSmooth, _, ⟨W, _, hSW, hEq⟩, hTime, _⟩ := hComplete
  have hC : C1 F := (hSmooth.of_le (by simp)).contDiffOn
  obtain ⟨hInj, hDeriv⟩ := sectionDeriv hBox hInit
  have hOmega : D.omega ⊆ interior S :=
    interior_maximal (fun _ hz => Or.inl (Or.inl hz)) hOpen
  have hInitFlow (v : ℝ) (hv : v ∈ flowTransversalHeights M) :
      ∀ t ∈ Ioc 0 (M / 2), flow F t (sectionMap v) ∉ D.caps ∧
        flow F t (sectionMap v) ∉ flowTransversalSet D M Φ := by
    exact (initialTrajectories_eq_flow D η M Φ hM hInit F hC v hv
      (by simp [hdom])
      (fun t ht => hEq (hSW (Or.inl (Or.inl ((hInit v hv).2.1 t ht).1))))).2.2
  have hSection : MapsTo sectionMap (flowTransversalHeights M) (interior S \ poles) := by
    intro v hv
    have hi : sectionMap v ∈ interior S :=
      hOmega ((hInit v hv).2.1 0 ⟨by linarith, hM⟩).1
    refine ⟨hi, ?_⟩
    intro hp
    have he := equilibrium hdom hC hTime ((hEq (hSW (interior_subset hi))).trans (hpole _ hp).1) (M / 2)
    apply (hInitFlow v hv _ ⟨by positivity, le_rfl⟩).2
    rw [he]
    exact mem_image_of_mem sectionMap hv
  have hSectionCompact : IsCompact (flowTransversalSet D M Φ) :=
    isCompact_Icc.image_of_continuousOn (fun v hv => (hDeriv v hv).continuousAt.continuousWithinAt)
  obtain ⟨K₀, _, hK₀, _, hkBefore⟩ :=
    preCapCompact S V poles (flowTransversalSet D M Φ) form X F hS hV hSV hPS hPer.1.1
      hSectionCompact (mapsTo_iff_image_subset.mp hSection) hform hrec hpole hF
  have hInOmega {z : ℂ} (hz : z ∈ S \ poles) (hn : z ∉ D.caps) : z ∈ D.omega := by
    rcases hz.1 with (ho | hc) | hf
    · exact ho
    · exact (hn hc).elim
    · exact (hz.2 (Or.inr hf)).elim
  have hFirstCap (v : ℝ) (hv : v ∈ Icc a b) (t : ℝ) (ht : 0 < t)
      (hc : flow F t (sectionMap v) ∈ frontier S)
      (hBefore : ∀ s ∈ Ico 0 t, flow F s (sectionMap v) ∉ frontier S) :
      ∃ s ∈ Ioo 0 t, flow F s (sectionMap v) ∈ flowTransversalSet D M Φ := by
    by_contra hmiss
    have hc' : flow F t (sectionMap v) ∈ D.caps := hCaps.symm ▸ hc
    obtain ⟨cap, hcap⟩ := mem_caps.mp hc'
    have hT : flow F t (sectionMap v) ∉ flowTransversalSet D M Φ := by
      rintro ⟨u, hu, he⟩
      exact disjoint_left.mp disjoint_interior_frontier (he ▸ (hSection hu).1) hc
    apply disjoint_left.mp (hFree cap) hv
    refine ⟨hJ hv, t, ht, ?_, ?_, hcap, hT, ?_⟩
    · intro s hs
      have hn : flow F s (sectionMap v) ∉ D.caps := hCaps ▸ hBefore s hs
      have hks := hkBefore _ (mem_image_of_mem sectionMap (hJ hv)) t ht.le hBefore
        (Ico_subset_Icc_self hs)
      exact ⟨hInOmega (hK₀ hks) hn, hn⟩
    · exact fun s hs h => hmiss ⟨s, hs, h⟩
    · exact fun c' hne hc' => disjoint_left.mp (hDisjoint cap c' hne.symm) hcap hc'
  obtain ⟨K, T, v₀, u₀, _, hK, _, hT, hv₀, hu₀, hret, hNoRet, hNoCap, hMap,
    hInjective, _, hHolomorphic, hTranslate⟩ :=
    Returns.RtFirst.firstReturn S V poles form X F sectionMap (-M / 2) (M / 2) a b (M / 2)
      hS hV hSV hPS hPer.1.1 hX hform hrec hpole hF (by linarith [hI.1]) hI.2.1
      hI.2.2.1.le (by positivity) hSection hInj hDeriv
      (fun v hv t ht => by
        have hh := hInitFlow v (hJ hv) t ⟨ht.1, ht.2.le⟩
        exact ⟨hCaps ▸ hh.1, hh.2⟩) hFirstCap
  have hAvoidCap (v : ℝ) (hv : v ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc 0 T) :
      flow F t (sectionMap v) ∈ D.omega \ D.caps := by
    have hn : flow F t (sectionMap v) ∉ D.caps := hCaps ▸ hNoCap v hv t ht
    exact ⟨hInOmega (hK (hMap (x := (⟨t, v⟩ : ℂ)) ⟨ht, hv⟩)) hn, hn⟩
  let δ := u₀ - v₀
  have hδ : |δ| ≤ flowBoundaryLength D η :=
    hHeight D η M σ p U inverse F hBox hInit hPer hF v₀ u₀ T
      ⟨hJ hv₀, hu₀, (half_pos hM).trans_le hT, hAvoidCap v₀ hv₀, hNoRet v₀ hv₀, hret⟩
  have hδmap : MapsTo (fun v => v + δ) (Icc a b) (flowTransversalHeights M) := by
    intro v hv
    have he := abs_le.mp hδ
    exact ⟨by linarith [hv.1, he.1, hmargin.trans_le (min_le_left _ _)],
      by linarith [hv.2, he.2, hmargin.trans_le (min_le_right _ _)]⟩
  have hReturn := hTranslate δ (by dsimp [δ]; ring) hδmap
  have hResult : FlowFirstReturn D η M a b T δ Φ (flow F) := by
    refine ⟨hI, hT, ?_⟩
    intro v hv
    have hv' := Ioo_subset_Icc_self hv
    obtain ⟨_, hzero, hd⟩ := completeTrajectory F hdom hSmooth hTime (sectionMap v)
    refine ⟨hzero, fun t ht => (hAvoidCap v hv' t ht).1, ?_,
      hNoRet v hv', hδmap hv', hReturn v hv'⟩
    intro t ht
    have hz : flow F t (sectionMap v) ∈ S :=
      (hK (hMap (x := (⟨t, v⟩ : ℂ)) ⟨ht, hv'⟩)).1
    change HasDerivWithinAt (fun s => flow F s (sectionMap v))
      (flowCoordinateField D η (flow F t (sectionMap v))) (Icc 0 T) t
    rw [← hEq (hSW hz)]
    exact (hd t).hasDerivWithinAt
  refine ⟨T, δ, ?_⟩
  dsimp only
  have hStrip : timeStrip (Ico 0 T) (Ioo a b) ⊆ timeStrip (Ico 0 T) (Icc a b) :=
    fun _ hw => ⟨hw.1, Ioo_subset_Icc_self hw.2⟩
  exact ⟨hδ, hResult, InjOn.mono hStrip hInjective, fun w hw => (hHolomorphic w hw).1⟩


universe u

theorem flowInterval_conditional
    (hDiam : firstCapHeights_diam_le_type)
    (hHeight : firstReturnBeforeCaps_height_le_type)
    (hSelect : select_capFreeInterval_type.{u}) : flowInterval_type.{u} := by
  classical
  intro ι l hne D η M σ p inverse U hM hBox hPer hGeom
  let Φ := fun i => flowInitialChart (σ i) (inverse i)
  have hFexists : ∀ᶠ i in l, ∃ F, CompleteExtension (D i).compactification
      (flowCoordinateField (D i) (η i)) F := by
    filter_upwards [hPer.1, hGeom] with i hi hg
    obtain ⟨hS, _, hCaps, _⟩ := returnRegion (D i) hg
    obtain ⟨_, _, V, hV, hSV, hX, _, _⟩ := analyticReturnCollar hi.1 hS.isClosed hCaps
    exact cutoffFlow _ V _ hS hV hSV hX
  obtain ⟨i₀, F₀, _⟩ := hFexists.exists
  have hAllF (i : ι) : ∃ F, (∃ G, CompleteExtension (D i).compactification
      (flowCoordinateField (D i) (η i)) G) → CompleteExtension (D i).compactification
      (flowCoordinateField (D i) (η i)) F := by
    by_cases hi : ∃ G, CompleteExtension (D i).compactification
        (flowCoordinateField (D i) (η i)) G
    · obtain ⟨F, hF⟩ := hi
      exact ⟨F, fun _ => hF⟩
    · exact ⟨F₀, fun h => (hi h).elim⟩
  choose F hF using hAllF
  have hFE : ∀ᶠ i in l, CompleteExtension (D i).compactification
      (flowCoordinateField (D i) (η i)) (F i) := hFexists.mono hF
  have hDiamE : ∀ᶠ i in l, ∀ c : (D i).capIndices,
      diam (firstCapHeights (D i) M (Φ i) (F i) c) ≤ 2 * flowBoundaryLength (D i) (η i) := by
    filter_upwards [hBox, hPer.1, hFE, hGeom] with i hb hp hf hg
    exact hDiam (D i) (η i) M (σ i) (p i) (U i) (inverse i) (F i) hb.1 hb.2 hp hf hg
  have hE := hPer.2.1
  obtain ⟨a, b, hI, hFree⟩ := hSelect l D η M Φ F hM hE hDiamE
  have hmargin : 0 < min (a - -(M / 2)) (M / 2 - b) :=
    lt_min (sub_pos.mpr hI.1) (sub_pos.mpr hI.2.2.1)
  let Returns (i : ι) (T δ : ℝ) : Prop :=
    let sectionMap := (D i).project ∘ flowTransversal (Φ i)
    let P := returnMap (F i) sectionMap
    CompleteExtension (D i).compactification (flowCoordinateField (D i) (η i)) (F i) ∧
    |δ| ≤ flowBoundaryLength (D i) (η i) ∧
    FlowFirstReturn (D i) (η i) M a b T δ (Φ i) (flow (F i)) ∧
    InjOn P (timeStrip (Ico 0 T) (Ioo a b)) ∧
    ∀ w ∈ timeStrip (Icc 0 T) (Ioo a b),
      HasDerivAt P (flowCoordinateField (D i) (η i) (P w)) w
  have hRet : ∃ᶠ i in l, ∃ T δ, Returns i T δ := by
    apply (hFree.and_eventually
      (hBox.and (hPer.1.and (hFE.and (hGeom.and (hE.eventually_lt_const hmargin)))))).mono
    rintro i ⟨hf, hb, hp, hF', hg, he⟩
    obtain ⟨T, δ, h⟩ := flowIntervalAt hHeight hb.1 hb.2 hp hg hF' hI he hf
    exact ⟨T, δ, hF', h⟩
  have hChoice (i : ι) : ∃ T δ, ((∃ t d, Returns i t d) → Returns i T δ) ∧
      |δ| ≤ max (flowBoundaryLength (D i) (η i)) 0 := by
    by_cases hi : ∃ T δ, Returns i T δ
    · obtain ⟨T, δ, hr⟩ := hi
      exact ⟨T, δ, fun _ => hr, hr.2.1.trans (le_max_left _ _)⟩
    · exact ⟨0, 0, fun h => (hi h).elim, by simp⟩
  choose T δ hRet' hAbs using hChoice
  refine ⟨a, b, hI, F, T, δ, ?_, hRet.mono fun i hi => hRet' i hi⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero, Real.norm_eq_abs]
  apply squeeze_zero (fun _ => abs_nonneg _) hAbs
  simpa using hE.max (tendsto_const_nhds (x := (0 : ℝ)))

end YeChenII

universe v8_closure_db6367fac5885e23_u0
theorem _root_.«YeChenII».«flowInterval» : _root_.«YeChenII».«FlowIntervalSpec».«flowInterval_type».{v8_closure_db6367fac5885e23_u0} :=
  @_root_.«YeChenII».«flowInterval_conditional».{v8_closure_db6367fac5885e23_u0} (@_root_.«YeChenII».«firstCapHeights_diam_le») (@_root_.«YeChenII».«firstReturnBeforeCaps_height_le») (@_root_.«YeChenII».«select_capFreeInterval».{v8_closure_db6367fac5885e23_u0})
