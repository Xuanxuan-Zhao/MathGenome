import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.CylIntegral
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.CylPrimitive
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.FlowPeriods
import Mathlib.Analysis.Calculus.MeanValue

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.CylPrimitive
noncomputable section

open Filter Set Metric MeasureTheory D12Complex
open scoped Topology

namespace YeChenII

open LimitSpec RtTwoSpec RtCylDataSpec RtFlowDataSpec CylIntegralSpec
open FlowPeriodsSpec FormSpec
open private cylinder_geometry cylinderGeometry from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.Form
open private periodic_time_form chart_form_pullback from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.FlowPeriods
open private periodic_int_translations from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtEndChart

private abbrev unitSegment : Set ℝ := Icc 0 1

private theorem tendsto_on_segment {ι : Type*} {l : Filter ι} {g : ι × ℝ → ℂ}
    {v : ℂ} :
    Tendsto g (l ×ˢ 𝓟 unitSegment) (𝓝 v) ↔
      ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ unitSegment, ‖g (i, t) - v‖ < ε := by
  simp only [Metric.tendsto_nhds, eventually_prod_principal_iff, dist_eq_norm]

private def normalizedWindow (r : CylinderReturn) (C : CylinderData) (z : ℂ) : ℂ :=
  (C.W z - r.p) / r.displacement r.p

private def windowSecant (r : CylinderReturn) (C : CylinderData) (z : ℂ) : ℂ :=
  if C.Δ z = 0 then 1 else
    (normalizedWindow r C (C.lift z) - normalizedWindow r C z) / C.Δ z

private theorem windowSecant_mul (r : CylinderReturn) (C : CylinderData) (z : ℂ) :
    windowSecant r C z * C.Δ z =
      normalizedWindow r C (C.lift z) - normalizedWindow r C z := by
  by_cases hz : C.Δ z = 0
  · simp [windowSecant, CylinderData.lift, hz]
  · simp [windowSecant, hz]

-- Apply the mean value estimate to the normalized chart minus the identity.
private theorem windowSecant_bound {r : CylinderReturn} {C : CylinderData} {z : ℂ}
    {ε : ℝ} (hε : 0 ≤ ε) (hW : CylinderWindowsOn C 8) (hgraph : C.graph 0 = 0)
    (hzero : 0 ∈ C.heights.withEnds)
    (hder : ∀ w ∈ closedBall (0 : ℂ) 2, ‖deriv (normalizedWindow r C) w - 1‖ ≤ ε)
    (hz : z ∈ closedBall (0 : ℂ) 2) (hLz : C.lift z ∈ closedBall (0 : ℂ) 2) :
    ‖windowSecant r C z - 1‖ ≤ ε := by
  by_cases hd : C.Δ z = 0
  · simpa [windowSecant, hd] using hε
  let e : ℂ → ℂ := fun w => normalizedWindow r C w - w
  have hW' : closedBall (0 : ℂ) 2 ⊆ C.windowDomain := by
    have h := (hW.2 0 hzero).1
    rw [hgraph] at h
    exact (closedBall_subset_closedBall (by norm_num)).trans h
  have hdW (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 2) :
      DifferentiableAt ℂ (normalizedWindow r C) w :=
    (((hW.1.2) w (hW' hw)).sub (differentiableAt_const _)).div_const _
  have he (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 2) :
      HasDerivAt e (deriv (normalizedWindow r C) w - 1) w :=
    (hdW w hw).hasDerivAt.sub (hasDerivAt_id w)
  have h := (convex_closedBall (0 : ℂ) 2).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (he w hw).differentiableAt)
    (fun w hw => by rw [(he w hw).deriv]; exact hder w hw) hz hLz
  have heq : e (C.lift z) - e z =
      (normalizedWindow r C (C.lift z) - normalizedWindow r C z) - C.Δ z := by
    simp only [e, CylinderData.lift]
    ring
  rw [heq, CylinderData.lift, add_sub_cancel_left] at h
  rw [windowSecant, ite_eq_right hd, div_sub_one hd, norm_div, div_le_iff₀ (norm_pos_iff.mpr hd)]
  exact h

private theorem displacement_tendsto {ι : Type*} {l : Filter ι} {r : ι → CylinderReturn}
    {C : ι → CylinderData} {η : ι → ℝ} {v : ℂ}
    (hinput : CylinderInput l r) (hOne : CylinderPartOne l r C)
    (hsmall : SmallLongReturn l r η v) :
    Tendsto (fun p : ι × ℝ => (C p.1).Δ (p.2 : ℂ) / (η p.1 : ℂ))
      (l ×ˢ 𝓟 unitSegment) (𝓝 v) := by
  obtain ⟨hdata, hτ, _, _, _, _, _, _, _, _, _, _, hconv⟩ := hOne
  let a : ι × ℝ → ℂ := fun p => normalizedWindow (r p.1) (C p.1) (p.2 : ℂ)
  let s : ι × ℝ → ℂ := fun p => windowSecant (r p.1) (C p.1) (p.2 : ℂ)
  let q : ι × ℝ → ℂ := fun p => (C p.1).Δ (p.2 : ℂ) / (η p.1 : ℂ)
  let n : ι × ℝ → ℂ := fun p =>
    (RtTwoSpec.normalizedReturn (r p.1).affineMap.map.val (r p.1).h (r p.1).p
      (RtTwoSpec.returnStep (r p.1).affineMap.map.val (r p.1).k (r p.1).p) (a p) - a p) /
      (η p.1 : ℂ)
  have hgeom : ∀ᶠ i in l,
      (C i).graph 0 = 0 ∧ 0 ∈ (C i).heights.withEnds ∧
      ∀ t ∈ unitSegment, (t : ℂ) ∈ ball (0 : ℂ) 4 ∧
        (t : ℂ) ∈ closedBall (0 : ℂ) 1 ∧ (C i).lift (t : ℂ) ∈ closedBall (0 : ℂ) 2 := by
    filter_upwards [hdata, hτ.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with i hi ht
    have hg : (C i).graph 0 = 0 := by simp [CylinderData.graph, hi.2.1.2.2.1]
    have hy := hi.2.1.2.1
    have hy' : 0 ∈ (C i).heights.withEnds := ⟨hy.1.le, hy.2.le⟩
    refine ⟨hg, hy', ?_⟩
    intro t ht'
    have htn : ‖(t : ℂ)‖ ≤ 1 := by simpa [abs_of_nonneg ht'.1] using ht'.2
    have htb : (t : ℂ) ∈ ball (0 : ℂ) 4 := by
      rw [mem_ball, dist_zero_right]
      linarith
    have hstrip := (hi.2.2.2.2.2.2 0 hy' (t : ℂ) (hg.symm ▸ htb)).1
    have hΔ := hi.2.2.2.2.1.2.2 _ hstrip
    refine ⟨htb, by simpa [mem_closedBall, dist_zero_right] using htn, ?_⟩
    rw [mem_closedBall, dist_zero_right, CylinderData.lift]
    exact (norm_add_le _ _).trans (by linarith)
  have ha : ∀ᶠ i in l, ∀ t ∈ unitSegment, a (i, t) ∈ closedBall (0 : ℂ) 2 := by
    filter_upwards [hgeom, hconv 0 le_rfl 0 1 (by norm_num) 1 one_pos] with i hg hc t ht
    have he : ‖a (i, t) - (t : ℂ)‖ < 1 := by
      simpa [a, normalizedWindow] using hc 0 hg.2.1 (by simp) (t : ℂ) (hg.1.symm ▸ (hg.2.2 t ht).2.1)
    have htn : ‖(t : ℂ)‖ ≤ 1 := by simpa [abs_of_nonneg ht.1] using ht.2
    rw [mem_closedBall, dist_zero_right]
    exact (norm_le_norm_sub_add _ _).trans (by linarith)
  have hn : Tendsto n (l ×ˢ 𝓟 unitSegment) (𝓝 v) := by
    rw [tendsto_on_segment]
    intro ε hε
    filter_upwards [ha, hsmall _ (isCompact_closedBall (0 : ℂ) 2) ε hε] with i hi hs t ht
    exact hs _ (hi t ht)
  have hs : Tendsto s (l ×ˢ 𝓟 unitSegment) (𝓝 1) := by
    rw [tendsto_on_segment]
    intro ε hε
    filter_upwards [hdata, hgeom, hconv 0 le_rfl 1 2 (by norm_num) (ε / 2) (by positivity)] with
      i hi hg hc t ht
    have hder (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 2) :
        ‖deriv (normalizedWindow (r i) (C i)) w - 1‖ ≤ ε / 2 := by
      have h := hc 0 hg.2.1 (by simp) w (hg.1.symm ▸ hw)
      change ‖iteratedDeriv 1 (normalizedWindow (r i) (C i)) w -
        iteratedDeriv 1 (id : ℂ → ℂ) w‖ < ε / 2 at h
      simpa only [iteratedDeriv_one, deriv_id] using h.le
    exact (windowSecant_bound (by positivity) hi.2.2.1 hg.1 hg.2.1 hder
      (closedBall_subset_closedBall (by norm_num) (hg.2.2 t ht).2.1)
      (hg.2.2 t ht).2.2).trans_lt (by linarith)
  -- The conjugacy writes the normalized long step as a secant times the lift step.
  have heq : ∀ᶠ p in l ×ˢ 𝓟 unitSegment, n p = s p * q p := by
    rw [eventually_prod_principal_iff]
    filter_upwards [hdata, hgeom, hinput.2] with i hi hg he t ht
    obtain ⟨w, hw, _⟩ := he (r i).k (r i).times.1 (r i).times.2
    let d := (r i).displacement (r i).p
    have hd : RtTwoSpec.returnStep (r i).affineMap.map.val (r i).k (r i).p = d := by
      dsimp only [d, RtTwoSpec.returnStep, CylinderReturn.displacement, CylinderReturn.finiteIterate,
        CylinderReturn.iterate]
      rw [hw]
      rfl
    have hd' : d ≠ 0 := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcenter, hstep⟩ := hi.2.1
      have hh := (hstep 0 hg.2.1).2.2
      rwa [CylinderData.step, hcenter] at hh
    have hA : (r i).p + d * a (i, t) = (C i).W (t : ℂ) := by
      change (r i).p + d * (((C i).W (t : ℂ) - (r i).p) / d) = _
      rw [mul_div_cancel₀ _ hd', add_sub_cancel]
    have hF := (hi.2.2.2.2.2.2 0 hg.2.1 (t : ℂ) (hg.1.symm ▸ (hg.2.2 t ht).1)).2.2.2.1
    change n (i, t) = s (i, t) * q (i, t)
    dsimp only [n, s, q, RtTwoSpec.normalizedReturn, RtTwoSpec.returnChart]
    rw [hd, hA]
    change ((DiskSpec.finiteChart ((r i).iterate (r i).h ((C i).W (t : ℂ))) - (r i).p) / d -
      a (i, t)) / (η i : ℂ) = _
    rw [hF]
    change (normalizedWindow (r i) (C i) ((C i).lift (t : ℂ)) - a (i, t)) / (η i : ℂ) = _
    rw [← windowSecant_mul, mul_div_assoc]
  have hquot := hn.div hs one_ne_zero
  rw [div_one] at hquot
  apply hquot.congr'
  filter_upwards [heq, hs.eventually_ne (show (1 : ℂ) ≠ 0 from one_ne_zero)] with p hp hp'
  change n p / s p = q p
  rw [hp, mul_comm, mul_div_cancel_right₀ _ hp']


open RtEndChartSpec (chart scale strip)
open private truncated_heights_tendsto cylinder_ball_subset from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtFlowBounds

private def horizontalPath (upper : Bool) : PiecewiseC1Path := by
  have h : ContDiff ℝ 1 (fun t : ℝ => chart upper (t : ℂ)) := by
    unfold chart
    fun_prop
  let p : ComplexPath := ⟨0, 1, zero_le_one, _, h.continuous.continuousOn⟩
  exact ⟨p, ⟨C1Partition.single p h.contDiffOn⟩⟩

private theorem horizontalPath_closed (upper : Bool) : (horizontalPath upper).IsClosed := by
  change chart upper (1 : ℂ) = chart upper (0 : ℂ)
  apply ((stripExponential upper 0 none).2.2.2.2 _ _).mpr
  exact ⟨-1, by simp⟩

private theorem horizontalPath_jordan (upper : Bool) :
    SimpleIndexSpec.IsJordanLoop
      (WindingSpec.contourLoop (horizontalPath upper) (horizontalPath_closed upper)) := by
  intro s t hst
  change chart upper (((0 + (1 - 0) * (s : ℝ)) : ℝ) : ℂ) =
    chart upper (((0 + (1 - 0) * (t : ℝ)) : ℝ) : ℂ) at hst
  simp only [sub_zero, one_mul, zero_add] at hst
  obtain ⟨j, hj⟩ := ((stripExponential upper 0 none).2.2.2.2 _ _).mp hst.symm
  have h : (s : ℝ) = (t : ℝ) + (j : ℝ) := by
    simpa using congrArg Complex.re hj
  have hlo : (-1 : ℤ) ≤ j := by
    exact_mod_cast (show (-1 : ℝ) ≤ (j : ℝ) by linarith [s.property.1, t.property.2])
  have hhi : j ≤ (1 : ℤ) := by
    exact_mod_cast (show (j : ℝ) ≤ 1 by linarith [s.property.2, t.property.1])
  have hj' : j = -1 ∨ j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl | rfl
  · right
    left
    norm_num at h
    exact ⟨Subtype.ext (by change (s : ℝ) = 0; linarith [s.property.1, t.property.2]),
      Subtype.ext (by change (t : ℝ) = 1; linarith [s.property.1, t.property.2])⟩
  · exact Or.inl (Subtype.ext (by simpa using h))
  · right
    right
    norm_num at h
    exact ⟨Subtype.ext (by change (s : ℝ) = 1; linarith [s.property.2, t.property.1]),
      Subtype.ext (by change (t : ℝ) = 0; linarith [s.property.2, t.property.1])⟩

private def horizontalIntegral (C : CylinderData) (η : ℝ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, RtFlowDataSpec.flowTimeForm η C.Δ (t : ℂ)

private theorem horizontal_period {C : CylinderData} {η m : ℝ}
    (H : FlowPeriodsAt (.cylinder C) η)
    (hzero : C.truncatedHeights.lower < ((0 : ℝ) : EReal) ∧
      ((0 : ℝ) : EReal) < C.truncatedHeights.upper)
    (hlo : C.heights.lower ≠ ⊤) (hhi : C.heights.upper ≠ ⊥)
    (hcap : ∃ s : CylinderEnd, ∃ y : ℝ, C.heights.endpoint s = (y : EReal))
    (hc : CylinderCaps C m) (hL : CylinderLiftOnStrip C)
    (hΔ : ∀ t ∈ unitSegment, C.Δ (t : ℂ) ≠ 0) :
    IntervalIntegrable (fun t : ℝ => RtFlowDataSpec.flowTimeForm η C.Δ (t : ℂ)) volume 0 1 ∧
      |(horizontalIntegral C η).im| ≤ flowBoundaryLength (.cylinder C) η := by
  let D := RtFlowDataSpec.FlowDomain.cylinder C
  let ω := flowCoordinateForm D η
  obtain ⟨upper, a, b, hgeom⟩ := cylinder_geometry hlo hhi hcap
  obtain ⟨hs, hΩ, _, _, _, _, _⟩ := hgeom
  have hproject : D.project = chart upper := by
    funext z
    change Complex.exp (D.exponentialFactor * z) = _
    rw [hs, chart]
  have hmem (t : ℝ) : (t : ℂ) ∈ D.omegaLift := by
    simpa [D, RtFlowDataSpec.FlowDomain.omegaLift, CylinderInterval.strip] using hzero
  have hcollar : D.omegaLift ⊆ RtFlowBoundsSpec.flowCollar D := by
    intro z hz
    change C.truncatedHeights.lower < ((z.im + 0 : ℝ) : EReal) ∧
      ((z.im - 0 : ℝ) : EReal) < C.truncatedHeights.upper at hz
    change C.truncatedHeights.lower < ((z.im + 1 / 4 : ℝ) : EReal) ∧
      ((z.im - 1 / 4 : ℝ) : EReal) < C.truncatedHeights.upper
    exact ⟨hz.1.trans_le (EReal.coe_le_coe_iff.mpr (by linarith)),
      (EReal.coe_le_coe_iff.mpr (by linarith)).trans_lt hz.2⟩
  have hdomain : D.omegaLift ⊆ C.heights.strip 4 := by
    intro z hz
    exact cylinder_ball_subset hlo hhi hc (hcollar hz)
      (mem_closedBall_self (by linarith [infDist_nonneg (x := z.im) (s := D.capHeights)]))
  have hperiod := periodic_time_form (η := η) hL.1.1 hL.2.1
  have hΔperiod : RtEndChartSpec.UnitPeriodicOn (strip upper a b) C.Δ :=
    fun z hz => hL.2.1 z (hdomain (hΩ.symm ▸ hz))
  have hpull (t : ℝ) : ω (chart upper (t : ℂ)) * (chart upper (t : ℂ) * scale upper) =
      RtFlowDataSpec.flowTimeForm η C.Δ (t : ℂ) :=
    chart_form_pullback hs (fun z hz => hperiod z (hdomain (hΩ.symm ▸ hz))) (hΩ ▸ hmem t)
  let γ := horizontalPath upper
  have htrace : γ.trace ⊆ D.compactification := by
    rintro _ ⟨t, _, rfl⟩
    exact Or.inl (Or.inl ⟨(t : ℂ), hmem t, congrFun hproject _⟩)
  -- Any other lift of a point on the circle differs by an integer.
  have hpoles : Disjoint γ.trace (flowPoleSet D) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hp
    change chart upper (t : ℂ) ∈ flowPoleSet D at hp
    rcases hp with ⟨z, ⟨hz, hzd⟩, he⟩ | ⟨_, _, he⟩
    · rw [hproject] at he
      obtain ⟨j, hj⟩ := ((stripExponential upper a b).2.2.2.2 _ _).mp he.symm
      change C.Δ z = 0 at hzd
      rw [hj, periodic_int_translations hΔperiod (hΩ ▸ hmem t)] at hzd
      exact hΔ t ht hzd
    · exact Complex.exp_ne_zero _ he.symm
  have hregular : γ.trace ⊆ D.compactification \ flowPoleSet D :=
    fun _ hx => ⟨htrace hx, fun hp => Set.disjoint_left.mp hpoles hx hp⟩
  have hcont : ContinuousOn ω γ.trace := H.1.2.2.2.1.continuousOn.mono hregular
  have hder (t : ℝ) : deriv γ t = chart upper (t : ℂ) * scale upper := by
    exact (((stripExponential upper a b).2.2.2.1 (t : ℂ)).1.hasDerivAt.comp_ofReal).deriv
  have hint : γ.integral ω = horizontalIntegral C η := by
    rw [PiecewiseC1Path.integral, C1Partition.integral_eq_intervalIntegral _ _ _ hcont]
    change (∫ t : ℝ in (0 : ℝ)..1, ω (γ t) * deriv γ t) = _
    simp_rw [hder]
    exact congrArg (fun f : ℝ → ℂ => ∫ t in (0 : ℝ)..1, f t) (funext hpull)
  refine ⟨?_, ?_⟩
  · have h := C1Partition.parameter_integrable γ.path γ.partition ω hcont
    change IntervalIntegrable (fun t => ω (γ t) * deriv γ t) volume 0 1 at h
    simpa only [hder, show ∀ t : ℝ, γ t = chart upper (t : ℂ) from fun _ => rfl, hpull] using h
  · rw [← hint]
    exact H.2.2 γ (horizontalPath_closed upper) (horizontalPath_jordan upper) htrace hpoles


private theorem direction_of_step {ι : Type*} {l : Filter ι} [l.NeBot]
    {r : ι → CylinderReturn} {C : ι → CylinderData} {η : ι → ℝ} {mStar : ℝ → ℝ} {v : ℂ}
    (hinput : CylinderInput l r) (hout : CylinderOutput l r η mStar C)
    (hperiods : FlowPeriodsAlong l (fun i => .cylinder (C i)) η)
    (hsmall : SmallLongReturn l r η v) (hv : v ≠ 0) :
    (1 / v).im = 0 := by
  let D (i : ι) := RtFlowDataSpec.FlowDomain.cylinder (C i)
  let q (p : ι × ℝ) := (C p.1).Δ (p.2 : ℂ) / (η p.1 : ℂ)
  let g (p : ι × ℝ) := RtFlowDataSpec.flowTimeForm (η p.1) (C p.1).Δ (p.2 : ℂ)
  let L := l ×ˢ 𝓟 unitSegment
  have hq : Tendsto q L (𝓝 v) := displacement_tendsto hinput hout.1 hsmall
  have hne := hq.eventually_ne hv
  have hnonzero : ∀ᶠ i in l, ∀ t ∈ unitSegment, (C i).Δ (t : ℂ) ≠ 0 := by
    rw [eventually_prod_principal_iff] at hne
    exact hne.mono fun i hi t ht hz => hi t ht (by simp [q, hz])
  obtain ⟨hdata, hτ, hlo, hhi, _⟩ := hout.1
  have hcaps := hout.2.1.mono fun _ hi => hi.2.1
  obtain ⟨hl, hu⟩ := truncated_heights_tendsto hcaps hlo hhi
  have hzero : ∀ᶠ i in l, (C i).truncatedHeights.lower < ((0 : ℝ) : EReal) ∧
      ((0 : ℝ) : EReal) < (C i).truncatedHeights.upper :=
    (hl.eventually_lt_const (EReal.bot_lt_coe _)).and (hu.eventually_const_lt (EReal.coe_lt_top _))
  obtain ⟨hE, K, hK, hbound⟩ := hperiods.2
  -- The time form multiplied by the scaled displacement tends uniformly to one.
  have hgq : Tendsto (fun p => g p * q p) L (𝓝 1) := by
    rw [tendsto_on_segment]
    intro ε hε
    have hτ' : ∀ᶠ i in l, K * (C i).τ < ε :=
      (hτ.const_mul K).eventually_lt_const (by simpa)
    rw [eventually_prod_principal_iff] at hne
    filter_upwards [hbound, hnonzero, hne, hzero, hτ'] with i hb hn hq₀ hz hτi t ht
    have hz' : (t : ℂ) ∈ RtFlowBoundsSpec.flowCollar (D i) := by
      change (C i).truncatedHeights.lower < ((Complex.im (t : ℂ) + 1 / 4 : ℝ) : EReal) ∧
        ((Complex.im (t : ℂ) - 1 / 4 : ℝ) : EReal) < (C i).truncatedHeights.upper
      rw [Complex.ofReal_im]
      exact ⟨hz.1.trans_le (EReal.coe_le_coe_iff.mpr (by norm_num)),
        (EReal.coe_le_coe_iff.mpr (by norm_num)).trans_lt hz.2⟩
    obtain ⟨e, he, heq⟩ := (hb (t : ℂ) hz').2 (hn t ht)
    have hg : g (i, t) = (1 + e) * (q (i, t))⁻¹ := by
      simpa [D, RtFlowDataSpec.FlowDomain.Δ, g, q, inv_div] using heq
    rw [hg, mul_assoc, inv_mul_cancel₀ (hq₀ t ht), mul_one, add_sub_cancel_left]
    exact he.trans_lt hτi
  have hg : Tendsto g L (𝓝 (1 / v)) := by
    apply (hgq.div hq hv).congr'
    filter_upwards [hne] with p hp
    exact mul_div_cancel_right₀ _ hp
  have hper : ∀ᶠ i in l,
      IntervalIntegrable (fun t : ℝ => g (i, t)) volume 0 1 ∧
        |(horizontalIntegral (C i) (η i)).im| ≤ flowBoundaryLength (D i) (η i) := by
    filter_upwards [hperiods.1, hdata, hout.2.1, hzero, hnonzero,
      hlo.eventually_lt_const (show (⊥ : EReal) < ⊤ from bot_lt_top),
      hhi.eventually_const_lt (show (⊥ : EReal) < ⊤ from bot_lt_top)] with i H hd hc hz hn hl hu
    exact horizontal_period H hz hl.ne hu.ne' hc.1 hc.2.1 hd.2.2.2.2.1 hn
  have hint : Tendsto (fun i => horizontalIntegral (C i) (η i)) l (𝓝 (1 / v)) := by
    rw [tendsto_on_segment] at hg
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hper, hg (ε / 2) (by positivity)] with i hi hgi
    have heq : horizontalIntegral (C i) (η i) - 1 / v =
        ∫ t : ℝ in (0 : ℝ)..1, (g (i, t) - 1 / v) := by
      rw [intervalIntegral.integral_sub hi.1 intervalIntegrable_const]
      simp [g, horizontalIntegral]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => g (i, t) - 1 / v) (a := (0 : ℝ)) (b := 1) (C := ε / 2)
      (fun t ht => (hgi t (Ioc_subset_Icc_self (by simpa using ht))).le)
    rw [dist_eq_norm, heq]
    exact hle.trans_lt (by simpa using (show ε / 2 < ε by linarith))
  have him := (Complex.continuous_im.tendsto (1 / v)).comp hint
  have hlim : Tendsto (fun i => |(horizontalIntegral (C i) (η i)).im|) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
      (Eventually.of_forall fun _ => abs_nonneg _) (hper.mono fun _ hi => hi.2)
  exact abs_eq_zero.mp (tendsto_nhds_unique
    ((continuous_abs.tendsto _).comp him) hlim)

private instance freeFilterNeBot (u : FreeUltrafilter) : (freeFilter u).NeBot :=
  u.val.neBot

private theorem fixedReturnFilter_neBot (u : Option FreeUltrafilter) :
    (RtTwoSpec.fixedReturnFilter u).NeBot := by
  cases u with
  | none => exact (inferInstance : (atTop : Filter ℕ).NeBot)
  | some u => exact freeFilterNeBot u

private theorem successiveReturnFilter_neBot (outer inner : FreeUltrafilter) :
    (RtTwoSpec.successiveReturnFilter outer inner).NeBot := by
  apply Filter.neBot_iff.2
  intro hb
  have h := eventually_false_iff_eq_bot.mpr hb
  change ∀ᶠ i in freeFilter outer, ∀ᶠ j in freeFilter inner, False at h
  obtain ⟨_, hi⟩ := h.exists
  exact hi.exists.choose_spec

/-- Fixed-map direction, conditional on the fixed-map cylinder proposition. -/
theorem cylIntegralFixed_conditional :
    CylPrimitiveSpec.cylPrimitiveFixed_type → CylIntegralSpec.cylIntegralFixed_type := by
  intro primitive f u r η v hmap hsetup hinput hpos hη hsmall hv
  let _ := fixedReturnFilter_neBot u
  obtain ⟨mStar, C, hC, _⟩ := primitive f u r η hmap hsetup hinput hpos hη
  have hperiods := fixedCylinderFlowPeriods f u r C η mStar
    ⟨hmap, hsetup, hinput, ⟨hpos, hη⟩, hC⟩
  exact direction_of_step hinput hC hperiods hsmall hv

/-- Successive-limit direction, conditional on the successive-limit cylinder
proposition. -/
theorem cylIntegral_conditional :
    CylPrimitiveSpec.cylPrimitive_type → CylIntegralSpec.cylIntegral_type := by
  intro primitive f outer inner r η v hmap hsetup hinput hpos hη hsmall hv
  let _ := successiveReturnFilter_neBot outer inner
  obtain ⟨mStar, C, hC, _⟩ := primitive f outer inner r η hmap hsetup hinput hpos hη
  have hperiods := successiveCylinderFlowPeriods f outer inner r C η mStar
    ⟨hmap, hsetup, hinput, ⟨hpos, hη⟩, hC⟩
  exact direction_of_step hinput hC hperiods hsmall hv

end YeChenII

theorem _root_.«YeChenII».«cylIntegral» : _root_.«YeChenII».«CylIntegralSpec».«cylIntegral_type» :=
  @_root_.«YeChenII».«cylIntegral_conditional» (@_root_.«YeChenII».«cylPrimitive»)
theorem _root_.«YeChenII».«cylIntegralFixed» : _root_.«YeChenII».«CylIntegralSpec».«cylIntegralFixed_type» :=
  @_root_.«YeChenII».«cylIntegralFixed_conditional» (@_root_.«YeChenII».«cylPrimitiveFixed»)
