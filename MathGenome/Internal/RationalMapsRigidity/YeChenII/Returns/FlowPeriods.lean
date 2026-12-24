import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.FlowPeriods
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.Form
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtPeriodJordan
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Set Metric MeasureTheory D12Complex
open scoped Topology

namespace YeChenII

open RtFlowDataSpec FormSpec FlowPeriodsSpec RtPeriodJordanSpec
open RtCylDataSpec (CylinderData CylinderEnd)
open RtEndChartSpec (height scale chart radius strip)
open private disk_cap_sphere cylinderGeometry cylinder_geometry innerRadius innerRadius_nonneg
  norm_chart' radius_lt_radius' radial_band_lift from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.Form
open private disk_cap_speed cylinder_cap_speed from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtFlowBounds

private theorem simplePole_residue {ω : ℂ → ℂ} {p r : ℂ} (h : FlowSimplePole ω p r) :
    MeromorphicAt ω p ∧ meromorphicOrderAt ω p = (-1 : ℤ) ∧
      D12Complex.Residue.residue ω p = r ∧
      ∃ ρ > 0, AnalyticOnNhd ℂ ω (ball p ρ \ {p}) := by
  obtain ⟨g, hg, hgr, hr, he⟩ := h
  have he' : ω =ᶠ[𝓝[≠] p] (fun z => (z - p)⁻¹ * g z) := by
    filter_upwards [he, self_mem_nhdsWithin] with z hz hz'
    have hn : z - p ≠ 0 := sub_ne_zero.mpr hz'
    apply (mul_left_cancel₀ hn)
    rw [hz, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  have hm : MeromorphicAt ω p :=
    (((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).mul hg.meromorphicAt).congr he'.symm
  have ho : meromorphicOrderAt ω p = (-1 : ℤ) :=
    (meromorphicOrderAt_eq_int_iff hm).2 ⟨g, hg, hgr ▸ hr,
      by
        filter_upwards [he'] with z hz
        simpa only [zpow_neg, zpow_one, smul_eq_mul] using hz⟩
  obtain ⟨ρ, hρ, hρball⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp he'
  obtain ⟨s, hs, hsball⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
  let t := min ρ s
  have ht : 0 < t := lt_min hρ hs
  have hg' : AnalyticOnNhd ℂ g (ball p t) := fun z hz =>
    hsball (ball_subset_ball (min_le_right ρ s) hz)
  have heq : EqOn ω (fun z => (z - p)⁻¹ * g z) (ball p t \ {p}) := fun z hz =>
    hρball ⟨ball_subset_ball (min_le_left ρ s) hz.1, hz.2⟩
  have htopen : IsOpen (ball p t \ {p}) := isOpen_ball.sdiff isClosed_singleton
  refine ⟨hm, ho, ?_, t, ht, ?_⟩
  · unfold D12Complex.Residue.residue
    apply Filter.Tendsto.limUnder_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds ht)] with R hR hRt
    change 0 < R at hR
    have hh : DifferentiableOn ℂ g (closedBall p R) := fun z hz =>
      (hg' z (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hRt))).differentiableAt.differentiableWithinAt
    have hc := hh.circleIntegral_sub_inv_smul (mem_ball_self hR)
    rw [circleIntegral.integral_congr hR.le (fun z hz =>
      heq ⟨mem_ball.mpr ((mem_sphere.mp hz).trans_lt hRt), by
        intro hzp
        have : R = 0 := by simpa [mem_singleton_iff.mp hzp] using (mem_sphere.mp hz).symm
        exact hR.ne' this⟩)]
    rw [show (fun z : ℂ => (z - p)⁻¹ * g z) = (fun z => (z - p)⁻¹ • g z) from rfl,
      hc, hgr]
    simp [smul_eq_mul, ← mul_assoc]
  · intro z hz
    have hn : z - p ≠ 0 := sub_ne_zero.mpr hz.2
    exact (((analyticAt_id.sub analyticAt_const).inv hn).mul (hg' z hz.1)).congr
      (Filter.mem_of_superset (htopen.mem_nhds hz) fun _ hu => (heq hu).symm)

private theorem form_poles {D : RtFlowDataSpec.FlowDomain} {η : ℝ} (H : FlowFormAt D η)
    {p : ℂ} (hp : p ∈ flowPoleSet D) :
    ∃ r : ℂ, FlowSimplePole (flowCoordinateForm D η) p r ∧ 0 ≤ r.re := by
  rcases hp with ⟨z, ⟨hz, hΔ⟩, rfl⟩ | ⟨s, hs, rfl⟩
  · obtain ⟨_, _, hpole, hsign⟩ := H.2.2.2.2.2.1 z hz hΔ
    exact ⟨_, hpole, hsign⟩
  · obtain ⟨A, _, _, _, hpole, hsign, _⟩ := H.2.2.2.2.2.2.1 s hs
    exact ⟨_, hpole, hsign⟩

private theorem planar_flow_periods {D : RtFlowDataSpec.FlowDomain} {η ri ro : ℝ}
    (H : FlowFormAt D η) (hri : 0 ≤ ri) (hr : ri < ro)
    (hregion : closedBall (0 : ℂ) ro \ ball 0 ri = D.compactification)
    (hpoles : ∀ p ∈ flowPoleSet D, ‖p‖ < ro ∧ (ri = 0 ∨ ri < ‖p‖))
    (hbound : ∀ d : PeriodData, d.center = 0 → d.innerRadius = ri → d.outerRadius = ro →
        d.coefficient = flowCoordinateForm D η →
        |d.outerPeriod| + |d.innerPeriod| ≤ RtFlowDataSpec.flowBoundaryLength D η) :
    FlowPeriodsAt D η := by
  classical
  let P := flowPoleSet D
  let ω := flowCoordinateForm D η
  let U := interior ({z | AnalyticAt ℂ ω z} ∪ P)
  have hω : AnalyticOnNhd ℂ ω (U \ P) := fun _ hz =>
    (interior_subset hz.1).resolve_right hz.2
  have hU : D.compactification ⊆ U := by
    intro p hp'
    apply mem_interior_iff_mem_nhds.mpr
    by_cases hP : p ∈ P
    · obtain ⟨r, hsimple, _⟩ := form_poles H hP
      obtain ⟨_, _, _, ρ, hρ, ha⟩ := simplePole_residue hsimple
      apply Filter.mem_of_superset (ball_mem_nhds p hρ)
      intro q hq
      by_cases h : q = p
      · exact Or.inr (h ▸ hP)
      · exact Or.inl (ha q ⟨hq, h⟩)
    · exact ((H.2.2.2.1 p ⟨hp', hP⟩).eventually_analyticAt).mono fun _ h => Or.inl h
  let d : PeriodData :=
    { center := 0
      innerRadius := ri
      outerRadius := ro
      inner_nonneg := hri
      radii_lt := hr
      neighborhood := U
      isOpen_neighborhood := isOpen_interior
      region_subset := by rw [hregion]; exact hU
      poles := H.1.toFinset
      poles_interior := fun p hp => by
        simpa [dist_zero_right, mem_ball] using hpoles p (by simpa using hp)
      coefficient := ω
      holomorphic_off_poles := by
        refine ⟨isOpen_interior.sdiff H.1.toFinset.finite_toSet.isClosed, ?_⟩
        intro z hz
        exact (hω z (by simpa only [Set.Finite.coe_toFinset] using hz)).differentiableAt
      simple_pole := fun a ha => by
        obtain ⟨r, hs, _⟩ := form_poles H (by simpa using ha)
        exact ⟨(simplePole_residue hs).1, (simplePole_residue hs).2.1⟩
      residue_nonneg := fun a ha => by
        obtain ⟨r, hs, hn⟩ := form_poles H (by simpa using ha)
        rwa [(simplePole_residue hs).2.2.1] }
  have hd : d.region = D.compactification := hregion
  have hdP : (d.poles : Set ℂ) = P := Set.Finite.coe_toFinset _
  have hb := hbound d rfl rfl rfl rfl
  refine ⟨H, ⟨d.poles, hdP, d.residue_nonneg, ?_⟩, ?_⟩
  · change 2 * Real.pi * (∑ a ∈ d.poles, (D12Complex.Residue.residue d.coefficient a).re) ≤ _
    rw [boundaryResidueSum d]
    exact (add_le_add (le_abs_self _) (le_abs_self _)).trans hb
  · intro γ hγ hj ht ha
    exact (jordanPeriodBound d γ hγ hj (hd.symm ▸ ht) (hdP.symm ▸ ha)).trans hb

private def radialLength (ω : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi), ‖ω (circleMap 0 r t)‖ * r

private theorem circle_period_le_length {ω : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hω : ContinuousOn ω (sphere 0 r)) :
    |(((Specs.D12Complex.Ch04.DiskCauchyFormula.circlePath_value 0 r).integral ω).im)| ≤
      radialLength ω r := by
  rw [D12Complex.DiskCauchyFormula.integral_eq_circleIntegral 0 r ω hr hω]
  apply (Complex.abs_im_le_norm _).trans
  unfold circleIntegral radialLength
  refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans_eq ?_
  apply intervalIntegral.integral_congr
  intro t _
  simp [deriv_circleMap, abs_of_nonneg hr, mul_comm]

private theorem radialLength_param (ω : ℂ → ℂ) (r : ℝ) :
    radialLength ω r =
      ∫ t : ℝ in (0 : ℝ)..1, ‖ω (circleMap 0 r ((2 * Real.pi) * t))‖ * ((2 * Real.pi) * r) := by
  unfold radialLength
  calc
    _ = (2 * Real.pi) *
        (∫ t : ℝ in (0 : ℝ)..1, ‖ω (circleMap 0 r ((2 * Real.pi) * t))‖ * r) := by
          symm
          simpa [smul_eq_mul] using intervalIntegral.smul_integral_comp_mul_left
            (a := (0 : ℝ)) (b := 1) (fun t : ℝ => ‖ω (circleMap 0 r t)‖ * r) (2 * Real.pi)
    _ = _ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      ring

private theorem radialLength_param_neg (ω : ℂ → ℂ) (r : ℝ) :
    radialLength ω r =
      ∫ t : ℝ in (0 : ℝ)..1, ‖ω (circleMap 0 r (-(2 * Real.pi) * t))‖ * ((2 * Real.pi) * r) := by
  rw [radialLength_param]
  let g : ℝ → ℝ := fun t => ‖ω (circleMap 0 r ((2 * Real.pi) * t))‖ * ((2 * Real.pi) * r)
  have hp : Function.Periodic g 1 := by
    intro t
    dsimp [g]
    rw [mul_add, mul_one, periodic_circleMap 0 r _]
  have hs := hp.intervalIntegral_add_eq (-1) 0
  norm_num at hs
  have hm := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) g (-1 : ℝ)
  simp only [smul_eq_mul, neg_one_mul, mul_zero, mul_one] at hm
  rw [intervalIntegral.integral_symm (a := (-1 : ℝ)) (b := 0)] at hm
  calc
    (∫ t in (0 : ℝ)..1, g t) = ∫ t in (-1 : ℝ)..0, g t := hs.symm
    _ = ∫ t in (0 : ℝ)..1, g (-t) := by linarith
    _ = _ := by simp [g]

private theorem project_cap_mem {D : RtFlowDataSpec.FlowDomain} {c : Option CylinderEnd}
    (hc : c ∈ D.capIndices) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    D.project (D.capLift c t) ∈ D.caps := by
  exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc, t, ht, rfl⟩⟩

private theorem cap_continuous {D : RtFlowDataSpec.FlowDomain} {η r : ℝ}
    (H : FlowFormAt D η) (hs : sphere (0 : ℂ) r ⊆ D.caps) :
    ContinuousOn (flowCoordinateForm D η) (sphere 0 r) := by
  intro z hz
  have hcap := hs hz
  have hnp : z ∉ flowPoleSet D := fun hp => Set.disjoint_left.mp H.2.1 hp hcap
  exact (H.2.2.2.1 z ⟨Or.inl (Or.inr hcap), hnp⟩).continuousAt.continuousWithinAt

local instance : Finite CylinderEnd := Finite.of_injective
  (fun s => match s with | .lower => false | .upper => true)
  (by intro a b h; cases a <;> cases b <;> simp_all)

private theorem sum_cap_lengths_le {D : RtFlowDataSpec.FlowDomain} {η : ℝ} (s : Finset D.capIndices) :
    (∑ c ∈ s, RtFlowDataSpec.flowCapLength (RtFlowDataSpec.flowTimeForm η D.Δ) (D.capLift c.val)) ≤ RtFlowDataSpec.flowBoundaryLength D η := by
  classical
  let : Fintype D.capIndices := Fintype.ofFinite _
  rw [RtFlowDataSpec.flowBoundaryLength, tsum_fintype]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity)

private theorem disk_cap_eq_sphere (W Δ : ℂ → ℂ) :
    (RtFlowDataSpec.FlowDomain.disk W Δ).caps = sphere 0 1 := by
  refine subset_antisymm (fun _ h => disk_cap_sphere W Δ h) ?_
  intro w hw
  have hw' : w ∈ sphere (0 : ℂ) |(1 : ℝ)| := by simpa using hw
  rw [← image_circleMap_Ioc] at hw'
  obtain ⟨θ, hθ, rfl⟩ := hw'
  have hc : none ∈ (RtFlowDataSpec.FlowDomain.disk W Δ).capIndices := by simp [RtFlowDataSpec.FlowDomain.capIndices]
  have hθ' : θ / (2 * Real.pi) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hθ.1.le Real.two_pi_pos.le, (div_le_iff₀ Real.two_pi_pos).mpr (by simpa using hθ.2)⟩
  convert project_cap_mem hc hθ' using 1
  simp only [RtFlowDataSpec.FlowDomain.project, RtFlowDataSpec.FlowDomain.capLift, circleMap, Complex.ofReal_one, zero_add,
    one_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  field_simp

private theorem disk_periods_at {W Δ : ℂ → ℂ} {η : ℝ} (H : FlowFormAt (.disk W Δ) η) :
    FlowPeriodsAt (.disk W Δ) η := by
  let D := RtFlowDataSpec.FlowDomain.disk W Δ
  let ω := flowCoordinateForm D η
  have hb : D.caps = sphere 0 1 := disk_cap_eq_sphere W Δ
  have hΩ : D.omega = ball 0 1 := by
    change id '' ball (0 : ℂ) 1 = ball 0 1
    exact Set.image_id _
  have hfill : D.filledPoints = ∅ := by simp [D, RtFlowDataSpec.FlowDomain.filledPoints, RtFlowDataSpec.FlowDomain.filledEnds]
  have hlength : radialLength ω 1 = RtFlowDataSpec.flowCapLength (RtFlowDataSpec.flowTimeForm η Δ) (D.capLift none) := by
    rw [radialLength_param]
    unfold RtFlowDataSpec.flowCapLength
    apply intervalIntegral.integral_congr
    intro t _
    change ‖RtFlowDataSpec.flowTimeForm η Δ (circleMap 0 1 (2 * Real.pi * t))‖ * (2 * Real.pi * 1) =
      ‖RtFlowDataSpec.flowTimeForm η Δ (D.capLift none t)‖ * ‖deriv (D.capLift none) t‖
    rw [disk_cap_speed W Δ t]
    simp [D, RtFlowDataSpec.FlowDomain.capLift, circleMap, mul_assoc, mul_comm, mul_left_comm]
  refine planar_flow_periods H (ri := 0) (ro := 1) le_rfl zero_lt_one ?_ ?_ ?_
  · change _ = D.omega ∪ D.caps ∪ D.filledPoints
    rw [hb, hΩ, hfill, union_empty, ball_union_sphere, ball_zero, sdiff_empty]
  · intro p hp
    refine ⟨?_, Or.inl rfl⟩
    rcases hp with ⟨z, ⟨hz, _⟩, rfl⟩ | ⟨s, hs, _⟩
    · simpa [RtFlowDataSpec.FlowDomain.omegaLift, RtFlowDataSpec.FlowDomain.project, DiskSpec.unitDisk, DiskSpec.disk,
        mem_ball, dist_zero_right] using hz
    · exact hs.elim
  · intro d hd hri hro hω
    simp only [PeriodData.innerPeriod, hri, ite_true, abs_zero, add_zero,
      PeriodData.outerPeriod, hd, hro, hω]
    have hcap : sphere (0 : ℂ) 1 ⊆ D.caps := hb.ge
    have hc : none ∈ D.capIndices := by simp [D, RtFlowDataSpec.FlowDomain.capIndices]
    have hE := sum_cap_lengths_le (η := η) ({⟨none, hc⟩} : Finset D.capIndices)
    exact (circle_period_le_length zero_le_one (cap_continuous H hcap)).trans
      (hlength.trans_le (by simpa [D, RtFlowDataSpec.FlowDomain.Δ] using hE))

theorem diskFlowPeriods : FlowPeriodsSpec.diskFlowPeriods_type := by
  intro ι l f h W Δ η H
  obtain ⟨hform, hasympt⟩ := diskTimeForm l f h W Δ η H
  exact ⟨hform.mono fun _ hi => disk_periods_at hi, hasympt⟩

open private open_directed_strip from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.Form
open private cylinder_ball_subset cylinder_cap_collar from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtFlowBounds
open private periodic_int_translations from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtEndChart

private theorem chart_log_lift (upper : Bool) {w : ℂ} (hw : w ≠ 0) :
    chart upper (Complex.log w / scale upper) = w := by
  have hk : scale upper ≠ 0 := by cases upper <;> simp [scale, Real.pi_ne_zero]
  rw [chart, ← mul_div_assoc, mul_comm (scale upper), mul_div_cancel_right₀ _ hk,
    Complex.exp_log hw]

private theorem chart_horizontal_circle (upper : Bool) (y t : ℝ) :
    chart upper ((t : ℂ) + (y : ℂ) * Complex.I) =
      circleMap 0 (radius (if upper then y else -y))
        ((if upper then 2 * Real.pi else -(2 * Real.pi)) * t) := by
  let a : ℝ := if upper then 2 * Real.pi else -(2 * Real.pi)
  have h1 : scale upper = (a : ℂ) * Complex.I := by cases upper <;> simp [a, scale]
  have h2 : -a * y = -(2 * Real.pi) * (if upper then y else -y) := by
    cases upper <;> simp [a]
  unfold chart radius circleMap
  rw [h1, ← h2, Complex.ofReal_exp, zero_add, ← Complex.exp_add]
  congr 1
  change (a : ℂ) * Complex.I * ((t : ℂ) + (y : ℂ) * Complex.I) =
    ((-a * y : ℝ) : ℂ) + ((a * t : ℝ) : ℂ) * Complex.I
  push_cast
  linear_combination ((a : ℂ) * (y : ℂ)) * Complex.I_mul_I

private theorem chart_cap_image {C : CylinderData} {upper : Bool}
    (hq : (RtFlowDataSpec.FlowDomain.cylinder C).project = chart upper) (s : CylinderEnd) :
    ((RtFlowDataSpec.FlowDomain.cylinder C).project ∘ (RtFlowDataSpec.FlowDomain.cylinder C).capLift (some s)) ''
      Icc (0 : ℝ) 1 = sphere 0 (radius (if upper then C.capHeight s else -C.capHeight s)) := by
  let y := C.capHeight s
  let k := radius (if upper then y else -y)
  change _ = sphere 0 k
  rw [hq]
  refine subset_antisymm ?_ ?_
  · rintro w ⟨t, _, rfl⟩
    change chart upper ((t : ℂ) + (y : ℂ) * Complex.I) ∈ sphere 0 k
    rw [mem_sphere, dist_zero_right, norm_chart']
    simp [k, height, Complex.mul_im]
  · intro w hw
    have hn : ‖w‖ = k := by simpa [mem_sphere, dist_zero_right] using hw
    have hk : 0 < k := Real.exp_pos _
    have hw₀ : w ≠ 0 := norm_pos_iff.mp (hn ▸ hk)
    let z := Complex.log w / scale upper
    have hz := chart_log_lift upper hw₀
    have hheight : height upper z = if upper then y else -y := by
      apply (show Function.Injective radius from fun a b he =>
        le_antisymm
          (le_of_not_gt fun h => (radius_lt_radius'.mpr h).ne he)
          (le_of_not_gt fun h => (radius_lt_radius'.mpr h).ne he.symm))
      rw [← norm_chart', hz, hn]
    have him : z.im = y := by cases upper <;> simpa [height] using hheight
    let j : ℤ := ⌊z.re⌋
    let t : ℝ := z.re - (j : ℝ)
    refine ⟨t, ⟨sub_nonneg.mpr (Int.floor_le _), by
      have h := Int.lt_floor_add_one z.re
      change z.re - (⌊z.re⌋ : ℝ) ≤ 1
      linarith⟩, ?_⟩
    change chart upper ((t : ℂ) + (y : ℂ) * Complex.I) = w
    rw [← hz]
    apply ((stripExponential upper 0 none).2.2.2.2 _ _).mpr
    refine ⟨j, ?_⟩
    change z = (t : ℂ) + (y : ℂ) * Complex.I + (j : ℂ)
    calc
      z = (z.re : ℂ) + (y : ℂ) * Complex.I := by rw [← him, Complex.re_add_im]
      _ = _ := by dsimp [t]; push_cast; ring

private theorem periodic_time_form {Δ : ℂ → ℂ} {U : Set ℂ} {η : ℝ}
    (hU : IsOpen U) (hp : RtEndChartSpec.UnitPeriodicOn U Δ) :
    RtEndChartSpec.UnitPeriodicOn U (RtFlowDataSpec.flowTimeForm η Δ) := by
  have he : EqOn (fun z => Δ (z + 1)) Δ U := hp
  have h1 (z : ℂ) (hz : z ∈ U) : deriv Δ (z + 1) = deriv Δ z := by
    simpa only [deriv_comp_add_const] using he.deriv hU hz
  have h2 (z : ℂ) (hz : z ∈ U) : iteratedDeriv 2 Δ (z + 1) = iteratedDeriv 2 Δ z := by
    simpa only [iteratedDeriv_comp_add_const] using he.iteratedDeriv_of_isOpen hU 2 hz
  intro z hz
  unfold RtFlowDataSpec.flowTimeForm
  rw [hp z hz, h1 z hz, h2 z hz]

private theorem chart_form_pullback {C : CylinderData} {η : ℝ}
    {upper : Bool} {a : ℝ} {b : Option ℝ}
    (hs : (RtFlowDataSpec.FlowDomain.cylinder C).exponentialFactor = scale upper)
    (hp : RtEndChartSpec.UnitPeriodicOn (strip upper a b) (RtFlowDataSpec.flowTimeForm η C.Δ))
    {z : ℂ} (hz : z ∈ strip upper a b) :
    flowCoordinateForm (.cylinder C) η (chart upper z) * (chart upper z * scale upper) =
      RtFlowDataSpec.flowTimeForm η C.Δ z := by
  let D := RtFlowDataSpec.FlowDomain.cylinder C
  let w := chart upper z
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hq := chart_log_lift upper hw
  have hk : scale upper ≠ 0 := by cases upper <;> simp [scale, Real.pi_ne_zero]
  obtain ⟨j, hj⟩ := ((stripExponential upper a b).2.2.2.2 z (Complex.log w / scale upper)).mp hq.symm
  change RtFlowDataSpec.flowTimeForm η C.Δ (Complex.log w / D.exponentialFactor) /
    (D.exponentialFactor * w) * (w * scale upper) = _
  rw [hs, hj, periodic_int_translations hp hz, mul_comm w (scale upper),
    div_mul_cancel₀ _ (mul_ne_zero hk hw)]

private theorem chart_cap_length {C : CylinderData} {η : ℝ}
    {upper : Bool} {a : ℝ} {b : Option ℝ}
    (hs : (RtFlowDataSpec.FlowDomain.cylinder C).exponentialFactor = scale upper)
    (hp : RtEndChartSpec.UnitPeriodicOn (strip upper a b) (RtFlowDataSpec.flowTimeForm η C.Δ))
    (s : CylinderEnd)
    (hcap : ∀ t : ℝ, (RtFlowDataSpec.FlowDomain.cylinder C).capLift (some s) t ∈ strip upper a b) :
    radialLength (flowCoordinateForm (.cylinder C) η)
      (radius (if upper then C.capHeight s else -C.capHeight s)) =
      RtFlowDataSpec.flowCapLength (RtFlowDataSpec.flowTimeForm η C.Δ) ((RtFlowDataSpec.FlowDomain.cylinder C).capLift (some s)) := by
  let D := RtFlowDataSpec.FlowDomain.cylinder C
  let k := radius (if upper then C.capHeight s else -C.capHeight s)
  let ω := flowCoordinateForm D η
  let a' : ℝ := if upper then 2 * Real.pi else -(2 * Real.pi)
  have hnorm : ‖scale upper‖ = 2 * Real.pi := by
    cases upper <;> simp [scale, abs_of_pos Real.pi_pos]
  have hrad : radialLength ω k =
      ∫ t : ℝ in (0 : ℝ)..1, ‖ω (circleMap 0 k (a' * t))‖ * ((2 * Real.pi) * k) := by
    cases upper
    · exact radialLength_param_neg _ _
    · exact radialLength_param _ _
  change radialLength ω k = _
  rw [hrad]
  unfold RtFlowDataSpec.flowCapLength
  apply intervalIntegral.integral_congr
  intro t _
  let z := D.capLift (some s) t
  have hq : chart upper z = circleMap 0 k (a' * t) := chart_horizontal_circle upper _ _
  have hw : ‖chart upper z‖ = k := by
    rw [hq, norm_circleMap_zero, abs_of_nonneg (show 0 ≤ k from (Real.exp_pos _).le)]
  have hpull : ‖ω (chart upper z) * (chart upper z * scale upper)‖ =
      ‖RtFlowDataSpec.flowTimeForm η C.Δ z‖ := congrArg norm (chart_form_pullback hs hp (hcap t))
  simp only [norm_mul, hnorm, hw] at hpull
  change ‖ω (circleMap 0 k (a' * t))‖ * (2 * Real.pi * k) =
    ‖RtFlowDataSpec.flowTimeForm η C.Δ z‖ * ‖deriv (D.capLift (some s)) t‖
  rw [← hq, cylinder_cap_speed C s t, mul_one, mul_comm (2 * Real.pi) k]
  exact hpull

private theorem directed_height_point (upper : Bool) (y : ℝ) :
    height upper (((if upper then y else -y) : ℂ) * Complex.I) = y := by
  cases upper <;> simp [height, Complex.mul_im]

private theorem cylinder_periods_at {C : CylinderData} {η m : ℝ}
    (H : FlowFormAt (.cylinder C) η)
    (hzero : C.truncatedHeights.lower < ((0 : ℝ) : EReal) ∧
      ((0 : ℝ) : EReal) < C.truncatedHeights.upper)
    (hlo : C.heights.lower ≠ ⊤) (hhi : C.heights.upper ≠ ⊥)
    (hcap : ∃ s : CylinderEnd, ∃ y : ℝ, C.heights.endpoint s = (y : EReal))
    (hc : RtCylDataSpec.CylinderCaps C m) (hL : RtCylDataSpec.CylinderLiftOnStrip C) :
    FlowPeriodsAt (.cylinder C) η := by
  classical
  let D := RtFlowDataSpec.FlowDomain.cylinder C
  let ω := flowCoordinateForm D η
  obtain ⟨upper, a, b, hs, hΩ, hU, hEnd, hEnd', hbdy, hbdy'⟩ := cylinder_geometry hlo hhi hcap
  have hab : ∀ t ∈ b, a < t := by
    have hz : (0 : ℂ) ∈ D.omegaLift := by
      change C.truncatedHeights.lower < ((Complex.im 0 + 0 : ℝ) : EReal) ∧
        ((Complex.im 0 - 0 : ℝ) : EReal) < C.truncatedHeights.upper
      simpa using hzero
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
  have hcap_height {y : ℝ} (hy : y = a ∨ y ∈ b) : ∃ s ∈ D.finiteEnds,
      (if upper then C.capHeight s else -C.capHeight s) = y := by
    let z : ℂ := ((if upper then y else -y) : ℂ) * Complex.I
    have hz : height upper z = y := directed_height_point upper y
    obtain ⟨s, hse, hsi⟩ := hbdy z (by rw [hz]; exact hy)
    refine ⟨s, hse, ?_⟩
    simpa [height, hsi] using hz
  have hcap_image (s : CylinderEnd) :
      (D.project ∘ D.capLift (some s)) '' Icc (0 : ℝ) 1 =
        sphere 0 (radius (if upper then C.capHeight s else -C.capHeight s)) :=
    chart_cap_image hq s
  have hsphere (s : CylinderEnd) (hse : s ∈ D.finiteEnds) :
      sphere 0 (radius (if upper then C.capHeight s else -C.capHeight s)) ⊆ D.caps := by
    rw [← hcap_image s]
    rintro p ⟨t, ht, rfl⟩
    exact project_cap_mem (D := D) (c := some s) ⟨s, hse, rfl⟩ ht
  have hband : closedBall (0 : ℂ) (radius a) \ ball 0 (innerRadius b) = D.compactification := by
    ext w
    simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, RtFlowDataSpec.FlowDomain.compactification]
    constructor
    · rintro ⟨ho, hi⟩
      by_cases h0 : w = 0
      · subst w
        have hb : b = none := by
          cases b with
          | none => rfl
          | some t => exact (hi (by
              rw [norm_zero]
              exact (Real.exp_pos _ : 0 < innerRadius (some t)))).elim
        obtain ⟨s, hse, _⟩ := hEnd' hb
        exact Or.inr ⟨s, hse, rfl⟩
      · let z := Complex.log w / scale upper
        have hz : chart upper z = w := chart_log_lift upper h0
        have hrad : innerRadius b ≤ ‖chart upper z‖ ∧ ‖chart upper z‖ ≤ radius a :=
          by rw [hz]; exact ⟨le_of_not_gt hi, ho⟩
        rcases radial_band_lift hrad with hzs | hzs
        · exact Or.inl (Or.inl ⟨z, hΩ.symm ▸ hzs, hq.symm ▸ hz⟩)
        · obtain ⟨s, hse, hsmall⟩ := hcap_height hzs
          refine Or.inl (Or.inr (hsphere s hse ?_))
          rw [mem_sphere, dist_zero_right, hsmall, ← hz, norm_chart']
    · rintro ((⟨z, hz, rfl⟩ | hcap') | ⟨s, hs', rfl⟩)
      · have hh := (stripExponential upper a b).1 (hΩ ▸ hz)
        rw [hq]
        exact ⟨hh.2.le, not_lt_of_ge hh.1.le⟩
      · obtain ⟨c, hz⟩ := mem_iUnion.mp hcap'
        obtain ⟨hc', t, ht, rfl⟩ := mem_iUnion.mp hz
        obtain ⟨s, hse, rfl⟩ := hc'
        let y := if upper then C.capHeight s else -C.capHeight s
        have hcap_norm : ‖D.project (D.capLift (some s) t)‖ = radius y := by
          have hh := hcap_image s ▸ (show (D.project ∘ D.capLift (some s)) t ∈
              (D.project ∘ D.capLift (some s)) '' Icc 0 1 from ⟨t, ht, rfl⟩)
          simpa only [mem_sphere, dist_zero_right, Function.comp_apply] using hh
        have hy : y = a ∨ y ∈ b := by
          have h := hbdy' s hse (D.capLift (some s) t)
            (by simp [D, RtFlowDataSpec.FlowDomain.capLift, Complex.mul_im])
          simpa [D, RtFlowDataSpec.FlowDomain.capLift, y, height, Complex.mul_im] using h
        simp only [Function.comp_apply]
        rw [hcap_norm]
        rcases hy with h | h
        · rw [h]
          exact ⟨le_rfl, not_lt_of_ge hr.le⟩
        · cases b with
          | none => simp at h
          | some v =>
            have h' : y = v := (Option.mem_some_iff.mp h).symm
            rw [h']
            exact ⟨(radius_lt_radius'.mpr (hab v (by simp))).le, by simp [innerRadius]⟩
      · have hb := (hEnd s hs').1
        simp [innerRadius, hb, (Real.exp_pos _).le, radius]
  have hp (p : ℂ) (hp : p ∈ flowPoleSet D) :
      ‖p‖ < radius a ∧ (innerRadius b = 0 ∨ innerRadius b < ‖p‖) := by
    rcases hp with ⟨z, ⟨hz, _⟩, rfl⟩ | ⟨s, hs', rfl⟩
    · have hh := (stripExponential upper a b).1 (hΩ ▸ hz)
      rw [hq]
      exact ⟨hh.2, Or.inr hh.1⟩
    · simp [innerRadius, (hEnd s hs').1, radius, Real.exp_pos]
  let U := strip upper (a - 1 / 4) (b.map fun t => t + 1 / 4)
  have hpform : RtEndChartSpec.UnitPeriodicOn U (RtFlowDataSpec.flowTimeForm η C.Δ) := by
    apply periodic_time_form (open_directed_strip _ _ _)
    intro z hz
    have hball := cylinder_ball_subset hlo hhi hc (hU.symm ▸ hz)
    exact hL.2.1 z (hball (mem_closedBall_self (by linarith [infDist_nonneg (x := z.im) (s := D.capHeights)])))
  let length : D.capIndices → ℝ := fun c => RtFlowDataSpec.flowCapLength (RtFlowDataSpec.flowTimeForm η D.Δ) (D.capLift c.val)
  have hlen (s : CylinderEnd) (hse : s ∈ D.finiteEnds) :
      radialLength ω (radius (if upper then C.capHeight s else -C.capHeight s)) =
        length ⟨some s, s, hse, rfl⟩ := by
    apply chart_cap_length hs hpform
    intro t
    rw [← hU]
    exact cylinder_cap_collar hzero ⟨s, hse, rfl⟩ t
  refine planar_flow_periods H (innerRadius_nonneg b) hr hband hp ?_
  intro d hd hi ho hω
  obtain ⟨s, hse, hsa⟩ := hcap_height (y := a) (Or.inl rfl)
  let co : D.capIndices := ⟨some s, s, hse, rfl⟩
  have hout : |d.outerPeriod| ≤ length co := by
    rw [PeriodData.outerPeriod, hd, ho, hω, ← hsa]
    exact (circle_period_le_length (Real.exp_pos _).le
      (cap_continuous H (hsphere s hse))).trans_eq (hlen s hse)
  cases hb : b with
  | none =>
    have h0 : d.innerRadius = 0 := by simp [hi, innerRadius, hb]
    simp only [PeriodData.innerPeriod, h0, ite_true, abs_zero, add_zero]
    exact hout.trans (by simpa [length] using sum_cap_lengths_le (η := η) ({co} : Finset D.capIndices))
  | some v =>
    have hsv : v ∈ b := by simp [hb]
    obtain ⟨s', hse', hsb⟩ := hcap_height (Or.inr hsv)
    let ci : D.capIndices := ⟨some s', s', hse', rfl⟩
    have hne : co ≠ ci := by
      intro h
      have hss : s = s' := Option.some.inj (congrArg Subtype.val h)
      apply (hab v hsv).ne
      rw [← hsa, ← hsb, hss]
    have hir : d.innerRadius = radius v := by simp [hi, innerRadius, hb]
    have hin : |d.innerPeriod| ≤ length ci := by
      have hirNe : d.innerRadius ≠ 0 := hir ▸ (Real.exp_pos _).ne'
      rw [PeriodData.innerPeriod, ite_eq_right hirNe, abs_neg, hd, hir, hω]
      rw [← hsb]
      exact (circle_period_le_length (Real.exp_pos _).le
        (cap_continuous H (hsphere s' hse'))).trans_eq (hlen s' hse')
    exact (add_le_add hout hin).trans (by
      simpa [hne, length] using sum_cap_lengths_le (η := η) ({co, ci} : Finset D.capIndices))

private theorem cylinder_periods_along {ι : Type*} {l : Filter ι}
    {r : ι → RtCylDataSpec.CylinderReturn} {C : ι → CylinderData} {η : ι → ℝ}
    {mStar : ℝ → ℝ} (H : CylinderFlowInput l r C η mStar)
    (hForm : (∀ᶠ i in l, FlowFormAt (.cylinder (C i)) (η i)) ∧
      FlowFormAsymptotics l (fun i => .cylinder (C i)) η) :
    FlowPeriodsAlong l (fun i => .cylinder (C i)) η := by
  obtain ⟨_, hl, hu⟩ := cylinderFlowBounds l r C η mStar H
  have hl' := hl.eventually_lt_const (EReal.bot_lt_coe (0 : ℝ))
  have hu' := hu.eventually_const_lt ((EReal.coe_lt_top (0 : ℝ)))
  have hlo := H.2.1.2.2.1.eventually_lt_const ((bot_lt_top : (⊥ : EReal) < ⊤))
  have hhi := H.2.1.2.2.2.1.eventually_const_lt ((bot_lt_top : (⊥ : EReal) < ⊤))
  refine ⟨?_, hForm.2⟩
  filter_upwards [hForm.1, H.2.1.1, H.2.2.1, hl', hu', hlo, hhi] with i hF hOne hTwo hl hu hlo hhi
  exact cylinder_periods_at hF ⟨hl, hu⟩ hlo.ne hhi.ne' hTwo.1 hTwo.2.1 hOne.2.2.2.2.1

theorem fixedCylinderFlowPeriods : FlowPeriodsSpec.fixedCylinderFlowPeriods_type := by
  intro f u r C η mStar H
  exact cylinder_periods_along H.2.2.2 (fixedCylinderTimeForm f u r C η mStar H)

theorem successiveCylinderFlowPeriods : FlowPeriodsSpec.successiveCylinderFlowPeriods_type := by
  intro f outer inner r C η mStar H
  exact cylinder_periods_along H.2.2.2 (successiveCylinderTimeForm f outer inner r C η mStar H)

end YeChenII
