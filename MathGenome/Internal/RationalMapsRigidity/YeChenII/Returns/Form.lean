import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.Form
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtFlowBounds
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCoeff
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.CylEnd
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtFlat
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section

open Filter Set Metric MeasureTheory Asymptotics
open scoped Topology

namespace YeChenII

local notation "FlowDomain" => RtFlowDataSpec.FlowDomain
open RtCylDataSpec (CylinderData CylinderEnd)

local notation "flowTimeForm" => RtFlowDataSpec.flowTimeForm
local notation "flowField" => RtFlowDataSpec.flowField
local notation "flowCapLength" => RtFlowDataSpec.flowCapLength
local notation "displacementCapIntegral" => RtFlowBoundsSpec.displacementCapIntegral

abbrev flowPoleSet := FormSpec.flowPoleSet
abbrev FlowSimplePole := FormSpec.FlowSimplePole
abbrev FlowFormAt := FormSpec.FlowFormAt
abbrev FlowFormAsymptotics := @FormSpec.FlowFormAsymptotics

private def timeFactor (Δ : ℂ → ℂ) (z : ℂ) : ℂ :=
  flowPhi (deriv Δ z) + Δ z * (flowPsi (deriv Δ z) * iteratedDeriv 2 Δ z)

private theorem timeForm_factor (η : ℝ) (Δ : ℂ → ℂ) (z : ℂ) (hz : Δ z ≠ 0) :
    flowTimeForm η Δ z = timeFactor Δ z * ((η : ℂ) / Δ z) := by
  change (η : ℂ) * (_ / Δ z + _ * _) = _
  unfold timeFactor
  field_simp

private theorem field_factor (η : ℝ) (Δ : ℂ → ℂ) (z : ℂ) :
    flowField η Δ z = (timeFactor Δ z)⁻¹ * (Δ z / (η : ℂ)) := by
  by_cases hz : Δ z = 0
  · simp [RtFlowDataSpec.flowField, hz]
  · rw [show flowField η Δ z = (flowTimeForm η Δ z)⁻¹ by
          simp [RtFlowDataSpec.flowField, hz], timeForm_factor η Δ z hz]
    simp [div_eq_mul_inv, mul_comm]

private theorem coeff_near_zero :
    ∃ b > (0 : ℝ), b < 1 / 2 ∧ ∃ M ≥ (1 : ℝ), ∀ u : ℂ, ‖u‖ < b →
      ‖flowPhi u - 1‖ ≤ M * ‖u‖ ∧ ‖flowPsi u‖ ≤ M := by
  obtain ⟨hp, hq⟩ := flowCoefficientsAnalytic
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 2) := mem_ball_self (by norm_num)
  have hp0 : flowPhi 0 = 1 := by simp [RtFlowDataSpec.flowPhi]
  obtain ⟨K, hK⟩ := (hp 0 hz).differentiableAt.hasDerivAt.isBigO_sub.bound
  have hK' : ∀ᶠ u : ℂ in 𝓝 0, ‖flowPhi u - 1‖ ≤ K * ‖u‖ := by
    simpa [hp0] using hK
  have hQ : ∀ᶠ u : ℂ in 𝓝 0, ‖flowPsi u‖ < ‖flowPsi 0‖ + 1 :=
    (hq 0 hz).continuousAt.norm.eventually_lt_const (by linarith)
  obtain ⟨b, hb, hball⟩ := Metric.mem_nhds_iff.mp ((hK'.and hQ).and
    (ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 4 by norm_num)))
  refine ⟨min b (1 / 4), lt_min hb (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    max 1 (max K (‖flowPsi 0‖ + 1)), le_max_left _ _, ?_⟩
  intro u hu
  have hm : u ∈ ball (0 : ℂ) b := by
    rw [mem_ball, dist_zero_right]
    exact hu.trans_le (min_le_left _ _)
  obtain ⟨⟨h1, h2⟩, _⟩ := hball hm
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right
    ((le_max_left ..).trans (le_max_right ..)) (norm_nonneg _)),
    h2.le.trans ((le_max_right ..).trans (le_max_right ..))⟩

private theorem inverse_factor_estimate {g : ℂ} {a : ℝ}
    (h : ‖g - 1‖ ≤ a) (ha : a < 1 / 2) :
    g ≠ 0 ∧ ‖g‖ ≤ 2 ∧ ‖g⁻¹ - 1‖ ≤ 2 * a := by
  have hlo : 1 - a ≤ ‖g‖ := by
    have he := norm_add_le (1 - g) g
    rw [sub_add_cancel, norm_one, norm_sub_rev] at he
    linarith
  have hg : g ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨hg, ?_, ?_⟩
  · have he := norm_add_le (g - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at he
    linarith
  · have he : g⁻¹ - 1 = (1 - g) / g := by field_simp
    rw [he, norm_div, norm_sub_rev, div_le_iff₀ (norm_pos_iff.mpr hg)]
    exact h.trans (by nlinarith [norm_nonneg (g - 1)])

private theorem timeFactor_bounds {ι : Type*} {l : Filter ι} {D : ι → FlowDomain}
    {η : ι → ℝ} (H : RtFlowBoundsSpec.FlowBounds l D η) :
    ∃ K > (0 : ℝ), ∀ᶠ i in l, ∀ z ∈ flowCollar (D i),
      ‖deriv (D i).Δ z‖ < 1 / 2 ∧
      ‖timeFactor (D i).Δ z - 1‖ ≤ K * (D i).τ ∧ K * (D i).τ < 1 / 2 := by
  obtain ⟨b, hb, hb', M, hM, hcoeff⟩ := coeff_near_zero
  obtain ⟨B, hB, hbounds⟩ := H.2.2
  let K := 2 * M * B
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  have ht := (Metric.tendsto_nhds.mp H.2.1) (min (b / B) (1 / (2 * K))) (by positivity)
  filter_upwards [hbounds, ht] with i hi hti
  intro z hz
  have hτ : (D i).τ < min (b / B) (1 / (2 * K)) := by
    rw [Real.dist_eq, sub_zero] at hti
    exact (le_abs_self _).trans_lt hti
  have hsmall : B * (D i).τ < b := by
    have := (lt_div_iff₀ hB).mp (hτ.trans_le (min_le_left _ _))
    simpa [mul_comm] using this
  have hKsmall : K * (D i).τ < 1 / 2 := by
    have := (lt_div_iff₀ (show 0 < 2 * K by positivity)).mp
      (hτ.trans_le (min_le_right _ _))
    nlinarith
  obtain ⟨_, h1, h2⟩ := hi.2.2.2.1 z hz
  have hBτ : 0 ≤ B * (D i).τ := (by positivity : 0 ≤ ‖(D i).Δ z‖ + ‖deriv (D i).Δ z‖).trans h1
  have hd : ‖deriv (D i).Δ z‖ ≤ B * (D i).τ :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans h1
  have hΔ : ‖(D i).Δ z‖ ≤ B * (D i).τ :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans h1
  have hd2 : ‖iteratedDeriv 2 (D i).Δ z‖ ≤ B * (D i).τ :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans h2).trans
      (mul_le_of_le_one_right hBτ (flowDerivativeWeightComparison (D i) z z 0 (by simp)).2.1)
  obtain ⟨hphi, hpsi⟩ := hcoeff _ (hd.trans_lt hsmall)
  refine ⟨(hd.trans_lt hsmall).trans hb', ?_, hKsmall⟩
  calc
    _ ≤ ‖flowPhi (deriv (D i).Δ z) - 1‖ +
        ‖(D i).Δ z‖ * (‖flowPsi (deriv (D i).Δ z)‖ * ‖iteratedDeriv 2 (D i).Δ z‖) := by
      unfold timeFactor
      rw [add_sub_right_comm, ← norm_mul, ← norm_mul]
      exact norm_add_le _ _
    _ ≤ M * (B * (D i).τ) + 1 * (M * (B * (D i).τ)) := by
      apply add_le_add (hphi.trans (mul_le_mul_of_nonneg_left hd (by linarith)))
      apply mul_le_mul (hΔ.trans (hsmall.trans (hb'.trans (by norm_num))).le)
        (mul_le_mul hpsi hd2 (norm_nonneg _) (by linarith)) (by positivity) (by norm_num)
    _ = _ := by unfold K; ring

private theorem timeFactor_analytic {Δ : ℂ → ℂ} {z : ℂ} (hΔ : AnalyticAt ℂ Δ z)
    (hd : ‖deriv Δ z‖ < 1 / 2) : AnalyticAt ℂ (timeFactor Δ) z := by
  have hm : deriv Δ z ∈ ball (0 : ℂ) (1 / 2) := by simpa [mem_ball, dist_zero_right] using hd
  obtain ⟨hphi, hpsi⟩ := flowCoefficientsAnalytic
  have hd2 : AnalyticAt ℂ (iteratedDeriv 2 Δ) z := by
    simpa [iteratedDeriv_succ] using hΔ.deriv.deriv
  exact ((hphi _ hm).comp hΔ.deriv).add (hΔ.mul (((hpsi _ hm).comp hΔ.deriv).mul hd2))

private theorem timeForm_analytic {η : ℝ} {Δ : ℂ → ℂ} {z : ℂ}
    (hΔ : AnalyticAt ℂ Δ z) (hd : ‖deriv Δ z‖ < 1 / 2) (hz : Δ z ≠ 0) :
    AnalyticAt ℂ (flowTimeForm η Δ) z := by
  apply ((timeFactor_analytic hΔ hd).mul (analyticAt_const.div hΔ hz)).congr
  filter_upwards [hΔ.continuousAt.eventually_ne hz] with w hw
  exact (timeForm_factor η Δ w hw).symm

private theorem field_analytic {η : ℝ} {Δ : ℂ → ℂ} {z : ℂ}
    (hΔ : AnalyticAt ℂ Δ z) (hd : ‖deriv Δ z‖ < 1 / 2) (hF : timeFactor Δ z ≠ 0) :
    AnalyticAt ℂ (flowField η Δ) z :=
  ((timeFactor_analytic hΔ hd).inv hF |>.mul (hΔ.div_const)).congr
    (.of_forall fun w => (field_factor η Δ w).symm)

private theorem timeForm_ne {η : ℝ} {Δ : ℂ → ℂ} {z : ℂ}
    (hη : η ≠ 0) (hz : Δ z ≠ 0) (hF : timeFactor Δ z ≠ 0) :
    flowTimeForm η Δ z ≠ 0 := by
  rw [timeForm_factor η Δ z hz]
  exact mul_ne_zero hF (div_ne_zero (Complex.ofReal_ne_zero.mpr hη) hz)

private theorem cap_speed_continuous (D : FlowDomain) (c : Option CylinderEnd) :
    Continuous (D.capLift c) ∧ Continuous fun t => ‖deriv (D.capLift c) t‖ := by
  cases D with
  | disk W Δ =>
    change Continuous (fun t : ℝ => Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ))) ∧ _
    refine ⟨by fun_prop, ?_⟩
    have hs (t : ℝ) : ‖deriv ((RtFlowDataSpec.FlowDomain.disk W Δ).capLift c) t‖ = 2 * Real.pi := by
      let a : ℂ := 2 * (Real.pi : ℂ) * Complex.I
      have hd := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a).cexp
      change ‖deriv (fun t : ℝ => Complex.exp (a * (t : ℂ))) t‖ = _
      have he := hd.deriv
      simp only [Complex.ofRealCLM_apply] at he
      rw [he]
      simp [a, Complex.norm_exp, Complex.mul_re, abs_of_pos Real.pi_pos]
    simpa only [hs] using (continuous_const : Continuous fun _ : ℝ => 2 * Real.pi)
  | cylinder C =>
    cases c with
    | none =>
      change Continuous (fun _ : ℝ => (0 : ℂ)) ∧ Continuous fun t => ‖deriv (fun _ : ℝ => (0 : ℂ)) t‖
      exact ⟨continuous_const, by simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))⟩
    | some s =>
      change Continuous (fun t : ℝ => (t : ℂ) + _) ∧ _
      refine ⟨by fun_prop, ?_⟩
      have hs (t : ℝ) : ‖deriv ((RtFlowDataSpec.FlowDomain.cylinder C).capLift (some s)) t‖ = 1 := by
        change ‖deriv (fun t : ℝ => (t : ℂ) + (C.capHeight s : ℂ) * Complex.I) t‖ = _
        have he := ((Complex.ofRealCLM.hasDerivAt (x := t)).add_const
          ((C.capHeight s : ℂ) * Complex.I)).deriv
        simp only [Complex.ofRealCLM_apply] at he
        rw [he]
        simp
      simpa only [hs] using (continuous_const : Continuous fun _ : ℝ => (1 : ℝ))

private theorem cap_length_le {D : FlowDomain} {η : ℝ} {c : Option CylinderEnd}
    (hη : 0 < η)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ D.Δ (D.capLift c t))
    (hZ : ∀ t ∈ Icc (0 : ℝ) 1, D.Δ (D.capLift c t) ≠ 0)
    (hsmall : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖deriv D.Δ (D.capLift c t)‖ < 1 / 2 ∧ ‖timeFactor D.Δ (D.capLift c t)‖ ≤ 2)
    (hint : IntervalIntegrable (fun t => (η / ‖D.Δ (D.capLift c t)‖) *
      ‖deriv (D.capLift c) t‖) volume 0 1) :
    0 ≤ flowCapLength (flowTimeForm η D.Δ) (D.capLift c) ∧
    flowCapLength (flowTimeForm η D.Δ) (D.capLift c) ≤ 2 * displacementCapIntegral D η c := by
  obtain ⟨hCap, hSpeed⟩ := cap_speed_continuous D c
  have hcont : ContinuousOn (fun t => flowTimeForm η D.Δ (D.capLift c t)) (Icc 0 1) :=
    fun t ht => ((timeForm_analytic (hA t ht) (hsmall t ht).1 (hZ t ht)).continuousAt.comp
      hCap.continuousAt).continuousWithinAt
  refine ⟨intervalIntegral.integral_nonneg zero_le_one (fun t _ => by positivity), ?_⟩
  unfold RtFlowDataSpec.flowCapLength RtFlowBoundsSpec.displacementCapIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
    ((hcont.norm.mul hSpeed.continuousOn).intervalIntegrable_of_Icc zero_le_one)
    (hint.const_mul 2)
  intro t ht
  simp only [Pi.mul_apply]
  rw [timeForm_factor η D.Δ _ (hZ t ht), norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hη, ← mul_assoc]
  gcongr
  exact (hsmall t ht).2

private theorem form_asymptotics_of_bounds {ι : Type*} {l : Filter ι} {D : ι → FlowDomain}
    {η : ι → ℝ} (H : RtFlowBoundsSpec.FlowBounds l D η)
    (hη : ∀ᶠ i in l, 0 < η i)
    (hA : ∀ᶠ i in l, AnalyticOnNhd ℂ (D i).Δ (flowCollar (D i)))
    (hZ : ∀ᶠ i in l, ∀ c ∈ (D i).capIndices, ∀ t ∈ Icc (0 : ℝ) 1,
      (D i).Δ ((D i).capLift c t) ≠ 0) :
    FlowFormAsymptotics l D η := by
  classical
  obtain ⟨K, hK, hfactor⟩ := timeFactor_bounds H
  refine ⟨?_, 2 * K, by positivity, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨B, _, hB⟩ := H.2.2
    filter_upwards [H.1 (ε / 12) (by positivity), hB, hη, hA, hZ, hfactor] with i hi hbi hei hai hzi hfi
    have hcap (c : (D i).capIndices) :=
      cap_length_le hei (fun t ht => hai _ ((hbi.2.2.1 c c.prop).1 t ht))
        (hzi c c.prop) (fun t ht => by
          obtain ⟨hd, hb, hs⟩ := hfi _ ((hbi.2.2.1 c c.prop).1 t ht)
          exact ⟨hd, (inverse_factor_estimate hb hs).2.1⟩)
        (hbi.2.2.1 c c.prop).2
    let : Finite CylinderEnd := Finite.of_injective
      (fun s => match s with | .lower => false | .upper => true)
      (by intro a b h; cases a <;> cases b <;> simp_all)
    let : Fintype CylinderEnd := Fintype.ofFinite CylinderEnd
    let : Fintype (D i).capIndices := Fintype.ofFinite _
    have hcard₀ : Fintype.card CylinderEnd ≤ Fintype.card Bool :=
      Fintype.card_le_of_injective
        (fun s : CylinderEnd => match s with | .lower => false | .upper => true)
        (by intro a b h; cases a <;> cases b <;> simp_all)
    have hcard : Fintype.card (D i).capIndices ≤ 3 := by
      have hc := Fintype.card_le_of_injective _ (Subtype.val_injective :
        Function.Injective (Subtype.val : (D i).capIndices → Option CylinderEnd))
      change Fintype.card (D i).capIndices ≤ _ at hc
      rw [Fintype.card_option] at hc
      simp at hcard₀
      omega
    change dist (∑' c : (D i).capIndices, _) 0 < ε
    rw [tsum_fintype, Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun c _ => (hcap c).1)]
    calc
      _ ≤ ∑ _c : (D i).capIndices, ε / 6 := Finset.sum_le_sum fun c _ =>
        (hcap c).2.trans (by linarith [(le_abs_self _).trans_lt (hi c c.prop)])
      _ ≤ 3 * (ε / 6) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        gcongr
        exact_mod_cast hcard
      _ < ε := by linarith
  · filter_upwards [hfactor] with i hi
    intro z hz
    obtain ⟨_, hb, hs⟩ := hi z hz
    obtain ⟨_, _, hInv⟩ := inverse_factor_estimate hb hs
    have hτ : 0 ≤ (D i).τ := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hb) hK
    constructor
    · refine ⟨(timeFactor (D i).Δ z)⁻¹ - 1, by simpa [mul_assoc] using hInv, ?_⟩
      rw [field_factor]
      congr 1
      ring
    · intro h
      refine ⟨timeFactor (D i).Δ z - 1, hb.trans ?_, ?_⟩
      · nlinarith
      · rw [timeForm_factor _ _ _ h]
        congr 1
        ring


private theorem analytic_dslope {f : ℂ → ℂ} {p : ℂ} (h : AnalyticAt ℂ f p) :
    AnalyticAt ℂ (dslope f p) p := by
  obtain ⟨q, hq⟩ := h
  exact ⟨_, hq.has_fpower_series_dslope_fslope⟩

private theorem eventually_ne_at_simple_zero {f : ℂ → ℂ} {p : ℂ}
    (hf : AnalyticAt ℂ f p) (hz : f p = 0) (hd : deriv f p ≠ 0) :
    ∀ᶠ w in 𝓝[≠] p, f w ≠ 0 := by
  have hg : dslope f p p ≠ 0 := by rwa [dslope_same]
  have hnear := ((analytic_dslope hf).continuousAt.eventually_ne hg).filter_mono
    (nhdsWithin_le_nhds (s := {p}ᶜ))
  filter_upwards [hnear, self_mem_nhdsWithin (a := p) (s := {p}ᶜ)] with w hw hn
  have hs := sub_smul_dslope f p w
  rw [hz, sub_zero, smul_eq_mul] at hs
  exact hs ▸ mul_ne_zero (sub_ne_zero.mpr hn) hw

private theorem simple_pole_quotient {ω n d : ℂ → ℂ} {p : ℂ}
    (hn : AnalyticAt ℂ n p) (hd : AnalyticAt ℂ d p)
    (h0 : d p = 0) (h1 : deriv d p ≠ 0) (hn0 : n p ≠ 0)
    (hω : ω =ᶠ[𝓝[≠] p] fun u => n u / d u) :
    FlowSimplePole ω p (n p / deriv d p) := by
  have hds : dslope d p p ≠ 0 := by rwa [dslope_same]
  refine ⟨fun u => n u / dslope d p u, hn.div (analytic_dslope hd) hds,
    by simp [dslope_same], div_ne_zero hn0 h1, ?_⟩
  have hnear := ((analytic_dslope hd).continuousAt.eventually_ne hds).filter_mono
    (nhdsWithin_le_nhds (s := {p}ᶜ))
  filter_upwards [hnear, hω, self_mem_nhdsWithin (a := p) (s := {p}ᶜ)] with u hu he hp
  have hs := sub_smul_dslope d p u
  rw [h0, sub_zero, smul_eq_mul] at hs
  rw [he, ← hs]
  have hp' : u - p ≠ 0 := sub_ne_zero.mpr hp
  field_simp

private theorem finite_simple_zeros {S : Set ℂ} {d : ℂ → ℂ} (hS : IsCompact S)
    (hcont : ContinuousOn d S)
    (hd : ∀ p ∈ S, d p = 0 → AnalyticAt ℂ d p ∧ deriv d p ≠ 0) :
    (S ∩ {p | d p = 0}).Finite := by
  have hclosed : IsClosed (S ∩ d ⁻¹' ({0} : Set ℂ)) :=
    hcont.preimage_isClosed_of_isClosed hS.isClosed isClosed_singleton
  apply (hS.of_isClosed_subset hclosed inter_subset_left).finite
  change IsDiscrete (S ∩ {p | d p = 0})
  rw [isDiscrete_iff_nhdsNE]
  intro p hp
  have h := hd p hp.1 hp.2
  have he := (eventually_ne_at_simple_zero h.1 hp.2 h.2).filter_mono
    (inf_le_left : 𝓝[≠] p ⊓ 𝓟 (S ∩ {p | d p = 0}) ≤ 𝓝[≠] p)
  have hs : ∀ᶠ w in 𝓝[≠] p ⊓ 𝓟 (S ∩ {p | d p = 0}), d w = 0 :=
    (eventually_principal.mpr fun w hw => hw.2).filter_mono inf_le_right
  have hf : ∀ᶠ _ in 𝓝[≠] p ⊓ 𝓟 (S ∩ {p | d p = 0}), False := by
    filter_upwards [he, hs] with w hw hzero using hw hzero
  simpa using hf

private theorem local_time_primitive {ω X : ℂ → ℂ} {p : ℂ} (hω : AnalyticAt ℂ ω p)
    (hunit : (fun u => ω u * X u) =ᶠ[𝓝 p] fun _ => 1) :
    ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧
      ∃ Q : ℂ → ℂ, ∀ q ∈ U, HasDerivAt Q (ω q) q ∧ ω q * X q = 1 := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hω.eventually_analyticAt.and hunit)
  have hDiff : DifferentiableOn ℂ ω (ball p r) :=
    fun q hq => (hball hq).1.differentiableAt.differentiableWithinAt
  obtain ⟨Q, hQ⟩ := hDiff.isExactOn_ball
  exact ⟨ball p r, isOpen_ball, mem_ball_self hr, Q, fun q hq => ⟨hQ q hq, (hball hq).2⟩⟩

private theorem multiplier_eq {Δ : ℂ → ℂ} {z : ℂ} (hΔ : DifferentiableAt ℂ Δ z) :
    deriv (RtFlowDataSpec.flowLift Δ) z = 1 + deriv Δ z :=
  ((hasDerivAt_id z).add hΔ.hasDerivAt).deriv

private theorem timeForm_interior_pole {η : ℝ} {Δ : ℂ → ℂ} {z : ℂ}
    (hη : 0 < η) (hΔ : AnalyticAt ℂ Δ z) (hd : ‖deriv Δ z‖ < 1 / 2)
    (hz : Δ z = 0) (hm : deriv (RtFlowDataSpec.flowLift Δ) z ≠ 1)
    (hm' : 1 ≤ ‖deriv (RtFlowDataSpec.flowLift Δ) z‖) :
    FlowSimplePole (flowTimeForm η Δ) z ((η : ℂ) / Complex.log (deriv (RtFlowDataSpec.flowLift Δ) z)) ∧
    0 ≤ ((η : ℂ) / Complex.log (deriv (RtFlowDataSpec.flowLift Δ) z)).re := by
  have ha : deriv Δ z ≠ 0 := by
    intro h
    apply hm
    simp [multiplier_eq hΔ.differentiableAt, h]
  have hmult : deriv (RtFlowDataSpec.flowLift Δ) z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hlog : Complex.log (deriv (RtFlowDataSpec.flowLift Δ) z) ≠ 0 := by
    intro h
    apply hm
    rw [← Complex.exp_log hmult, h, Complex.exp_zero]
  have hn : (η : ℂ) * timeFactor Δ z / deriv Δ z =
      (η : ℂ) / Complex.log (deriv (RtFlowDataSpec.flowLift Δ) z) := by
    simp [timeFactor, hz, RtFlowDataSpec.flowPhi, ha, ← multiplier_eq hΔ.differentiableAt]
    field_simp
  refine ⟨?_, ?_⟩
  · rw [← hn]
    refine simple_pole_quotient (analyticAt_const.mul (timeFactor_analytic hΔ hd)) hΔ hz ha ?_ ?_
    · intro he
      have hne := div_ne_zero (Complex.ofReal_ne_zero.mpr hη.ne') hlog
      apply hne
      rw [← hn]
      change (η : ℂ) * timeFactor Δ z = 0 at he
      rw [he, zero_div]
    · filter_upwards [eventually_ne_at_simple_zero hΔ hz ha] with u hu
      rw [timeForm_factor η Δ u hu]
      change _ = ((η : ℂ) * timeFactor Δ u) / Δ u
      ring
  · simp only [Complex.div_re, Complex.ofReal_re, Complex.log_re, Complex.ofReal_im,
      zero_mul, zero_div, add_zero]
    exact div_nonneg (mul_nonneg hη.le (Real.log_nonneg hm')) (Complex.normSq_nonneg _)


private theorem displacement_analytic {U : Set ℂ} {Δ : ℂ → ℂ}
    (h : DiskSpec.HolomorphicOn U (fun z => z + Δ z)) :
    AnalyticOnNhd ℂ Δ U :=
  by
    apply DifferentiableOn.analyticOnNhd _ h.1
    intro z hz
    have hd := (h.2 z hz).sub (differentiableAt_id (𝕜 := ℂ) (x := z))
    have he : (fun z : ℂ => z + Δ z) - id = Δ := by ext w; simp
    rw [he] at hd
    exact hd.differentiableWithinAt

private theorem disk_boundary_ne {Δ : ℂ → ℂ}
    (hmin : 0 < RtFlowDataSpec.diskFlowCapMinimum Δ) {z : ℂ} (hz : z ∈ sphere 0 1) :
    Δ z ≠ 0 := by
  have hm : RtFlowDataSpec.diskFlowCapMinimum Δ ≤ ‖Δ z‖ := by
    apply csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; positivity⟩
    refine ⟨z, ?_, rfl⟩
    unfold DiskSpec.unitCircle DiskSpec.unitDisk DiskSpec.disk
    rwa [frontier_ball _ one_ne_zero]
  exact norm_pos_iff.mp (hmin.trans_le hm)

private theorem disk_cap_sphere (W Δ : ℂ → ℂ) {z : ℂ}
    (hz : z ∈ (RtFlowDataSpec.FlowDomain.disk W Δ).caps) : z ∈ sphere (0 : ℂ) 1 := by
  simp only [RtFlowDataSpec.FlowDomain.caps, RtFlowDataSpec.FlowDomain.capIndices,
    mem_iUnion, mem_singleton_iff, mem_image] at hz
  obtain ⟨c, _, t, _, rfl⟩ := hz
  rw [mem_sphere, dist_zero_right]
  simp [RtFlowDataSpec.FlowDomain.project, RtFlowDataSpec.FlowDomain.capLift,
    Complex.norm_exp, Complex.mul_re]

private theorem disk_form_at {W Δ : ℂ → ℂ} {η : ℝ} (hη : 0 < η)
    (hA : AnalyticOnNhd ℂ Δ (ball 0 (5 / 4)))
    (hF : ∀ z ∈ ball (0 : ℂ) (5 / 4), ‖deriv Δ z‖ < 1 / 2 ∧ timeFactor Δ z ≠ 0)
    (hmin : 0 < RtFlowDataSpec.diskFlowCapMinimum Δ)
    (hm : ∀ z ∈ DiskSpec.unitDisk, Δ z = 0 →
      deriv (RtFlowDataSpec.flowLift Δ) z ≠ 1 ∧ 1 ≤ ‖deriv (RtFlowDataSpec.flowLift Δ) z‖) :
    FlowFormAt (.disk W Δ) η := by
  let D : FlowDomain := .disk W Δ
  have hS : D.compactification ⊆ closedBall (0 : ℂ) 1 := by
    intro z hz
    change z ∈ D.omega ∪ D.caps ∪ D.filledPoints at hz
    have he : D.omega = ball 0 1 := by
      change id '' ball (0 : ℂ) 1 = ball 0 1
      exact image_id _
    have hf : D.filledPoints = ∅ := by
      simp [D, RtFlowDataSpec.FlowDomain.filledPoints, RtFlowDataSpec.FlowDomain.filledEnds]
    rw [he, hf, union_empty] at hz
    exact hz.elim (fun h => ball_subset_closedBall h)
      (fun h => sphere_subset_closedBall (disk_cap_sphere W Δ h))
  have hP : FormSpec.flowPoleSet D = ball 0 1 ∩ {z | Δ z = 0} := by
    change (id '' (ball (0 : ℂ) 1 ∩ {z | Δ z = 0})) ∪
      ((fun _ : CylinderEnd => (0 : ℂ)) '' ∅) = _
    simp
  have hSB : closedBall (0 : ℂ) 1 ⊆ ball 0 (5 / 4) :=
    closedBall_subset_ball (by norm_num)
  have hZeros (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) (h0 : Δ z = 0) : z ∈ ball 0 1 :=
    mem_ball.mpr ((mem_closedBall.mp hz).lt_of_ne
      (fun h => disk_boundary_ne hmin (mem_sphere.mpr h) h0))
  have hD (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) (h0 : Δ z = 0) : deriv Δ z ≠ 0 := by
    have hn := (hm z (hZeros z hz h0) h0).1
    rw [multiplier_eq (hA z (hSB hz)).differentiableAt] at hn
    exact fun h => hn (by simp [h])
  have hReg (z : ℂ) (hz : z ∈ D.compactification \ FormSpec.flowPoleSet D) : Δ z ≠ 0 :=
    fun h => hz.2 (hP ▸ ⟨hZeros z (hS hz.1) h, h⟩)
  have hUnit {z : ℂ} (hz : z ∈ D.compactification \ FormSpec.flowPoleSet D) :
      flowTimeForm η Δ z ≠ 0 ∧ flowTimeForm η Δ z * flowField η Δ z = 1 := by
    have hn := timeForm_ne hη.ne' (hReg z hz) (hF z (hSB (hS hz.1))).2
    exact ⟨hn, by simp [RtFlowDataSpec.flowField, hReg z hz, hn]⟩
  change FlowFormAt D η
  refine ⟨?_, ?_, ?_, ?_, fun z hz => hUnit hz, ?_, ?_, ?_⟩
  · rw [hP]
    apply (finite_simple_zeros (isCompact_closedBall (0 : ℂ) 1)
      (fun z hz => (hA z (hSB hz)).continuousAt.continuousWithinAt)
      (fun z hz h => ⟨hA z (hSB hz), hD z hz h⟩)).subset
    exact fun z hz => ⟨ball_subset_closedBall hz.1, hz.2⟩
  · apply Set.disjoint_left.mpr
    intro z hz hc
    rw [hP] at hz
    have hh := mem_ball.mp hz.1
    exact (ne_of_lt hh) (mem_sphere.mp (disk_cap_sphere W Δ hc))
  · intro z hz
    exact field_analytic (hA z (hSB (hS hz))) (hF z (hSB (hS hz))).1 (hF z (hSB (hS hz))).2
  · intro z hz
    exact timeForm_analytic (hA z (hSB (hS hz.1))) (hF z (hSB (hS hz.1))).1 (hReg z hz)
  · intro z hz h0
    have h := hm z hz h0
    have hz' := hSB (ball_subset_closedBall hz)
    exact ⟨h.1, h.2, timeForm_interior_pole hη (hA z hz') (hF z hz').1 h0 h.1 h.2⟩
  · intro s hs
    exact False.elim hs
  · intro z hz
    have ha := hA z (hSB (hS hz.1))
    have hb := hF z (hSB (hS hz.1))
    have hr := hReg z hz
    have hω := timeForm_analytic (η := η) ha hb.1 hr
    apply local_time_primitive hω
    filter_upwards [ha.continuousAt.eventually_ne hr,
      hω.continuousAt.eventually_ne (hUnit hz).1] with w hw hf
    change flowTimeForm η Δ w * flowField η Δ w = 1
    simp [RtFlowDataSpec.flowField, hw, hf]

theorem diskTimeForm : FormSpec.diskTimeForm_type := by
  intro ι l f h W Δ η H
  have HB := diskFlowBounds l f h W Δ η H
  obtain ⟨K, hK, hf⟩ := timeFactor_bounds HB
  rcases H with ⟨⟨hη, _⟩, hData, hτ, hmin, hratio⟩
  have hA : ∀ᶠ i in l, AnalyticOnNhd ℂ (Δ i) (ball 0 (5 / 4)) :=
    hData.mono fun i hi => (displacement_analytic hi.2.2.1).mono (ball_subset_ball (by norm_num))
  refine ⟨?_, form_asymptotics_of_bounds HB hη hA ?_⟩
  · filter_upwards [hη, hData, hA, hf, hmin] with i hi hiD hiA hiF hiM
    exact disk_form_at hi hiA (fun z hz => by
      obtain ⟨hd, hb, hs⟩ := hiF z hz
      exact ⟨hd, (inverse_factor_estimate hb hs).1⟩) hiM hiD.2.2.2.2.2
  · filter_upwards [hmin] with i hi
    intro c hc t ht
    apply disk_boundary_ne hi
    apply disk_cap_sphere (W i) (Δ i)
    exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc, ⟨t, ht, rfl⟩⟩⟩


/-- The small relative error and the vanishing cap integrals apply before any
    microscopic assumptions, including on a cylinder with an infinite end. -/
theorem cylinderTimeFormAsymptotics {ι : Type*} {l : Filter ι}
    {r : ι → RtCylDataSpec.CylinderReturn} {C : ι → CylinderData}
    {η : ι → ℝ} {mStar : ℝ → ℝ} (H : RtFlowDataSpec.CylinderFlowInput l r C η mStar) :
    FlowFormAsymptotics l (fun i => .cylinder (C i)) η := by
  have HB := (cylinderFlowBounds l r C η mStar H).1
  obtain ⟨B, _, hB⟩ := HB.2.2
  apply form_asymptotics_of_bounds HB H.1.1
  · filter_upwards [H.2.1.1, hB] with i hi hbi
    have hA := displacement_analytic hi.2.2.2.2.1.1
    intro z hz
    exact hA z ((hbi.2.2.2.1 z hz).1 (mem_closedBall_self (by norm_num)))
  · filter_upwards [H.2.2.1] with i hi
    intro c hc t ht
    obtain ⟨s, ⟨e, he⟩, rfl⟩ := hc
    exact norm_pos_iff.mp (hi.2.1.1.trans_le ((hi.2.1.2 s e he).2.2 t))


private theorem linear_field_expansion {g : ℂ → ℂ} {r : ℂ}
    (hg : AnalyticAt ℂ g 0) (hr : g 0 = r) (hn : r ≠ 0) :
    (fun u : ℂ => u / g u - u / r) =O[𝓝 0] (fun u => u ^ 2) := by
  have ha : AnalyticAt ℂ (fun u => (g u)⁻¹) 0 := hg.inv (hr ▸ hn)
  have hO := ha.differentiableAt.hasDerivAt.isBigO_sub
  have hO' : (fun u => (g u)⁻¹ - r⁻¹) =O[𝓝 0] (fun u : ℂ => u) := by
    simpa [hr] using hO
  have hP := (isBigO_refl (fun u : ℂ => u) (𝓝 0)).mul hO'
  refine hP.congr' (.of_forall fun u => ?_) (.of_forall fun u => (pow_two u).symm)
  dsimp
  ring

private theorem end_residue_nonnegative {η s : ℝ} {A : ℂ} (hη : 0 ≤ η)
    (hs : s * A.im ≤ 0) :
    0 ≤ ((η : ℂ) / ((s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * A)).re := by
  let d : ℂ := (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * A
  have hd : d.re = -(2 * Real.pi) * (s * A.im) := by
    simp [d, Complex.mul_re, Complex.mul_im]
    ring
  change 0 ≤ ((η : ℂ) / d).re
  rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero, hd]
  exact div_nonneg (mul_nonneg hη (mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr (by positivity)) hs)) (Complex.normSq_nonneg _)

/-- Analytic functions in the exponential coordinate associated with the
    lifted coefficient and its first two displacement derivatives. -/
private def cylinderFactor (scale : ℂ) (δ : ℂ → ℂ) (u : ℂ) : ℂ :=
  let δ₁ := fun w => deriv δ w * (w * scale)
  let δ₂ := deriv δ₁ u * (u * scale)
  flowPhi (δ₁ u) + δ u * (flowPsi (δ₁ u) * δ₂)

private theorem cylinderFactor_zero (scale : ℂ) (δ : ℂ → ℂ) :
    cylinderFactor scale δ 0 = 1 := by simp [cylinderFactor, RtFlowDataSpec.flowPhi]

private theorem cylinderFactor_analytic {scale : ℂ} {δ : ℂ → ℂ} {u : ℂ}
    (hδ : AnalyticAt ℂ δ u) (hsmall : ‖deriv δ u * (u * scale)‖ < 1 / 2) :
    AnalyticAt ℂ (cylinderFactor scale δ) u := by
  have hd1 : AnalyticAt ℂ (fun w => deriv δ w * (w * scale)) u :=
    hδ.deriv.mul (analyticAt_id.mul analyticAt_const)
  have hd2 := hd1.deriv.mul (analyticAt_id.mul (analyticAt_const (v := scale)))
  obtain ⟨hp, hq⟩ := flowCoefficientsAnalytic
  have hu : deriv δ u * (u * scale) ∈ ball (0 : ℂ) (1 / 2) := by
    simpa [mem_ball, dist_zero_right] using hsmall
  let d₁ : ℂ → ℂ := fun w => deriv δ w * (w * scale)
  have h₁ : AnalyticAt ℂ d₁ u := hd1
  have hm : d₁ u ∈ ball (0 : ℂ) (1 / 2) := hu
  exact ((hp (d₁ u) hm).comp h₁).add (hδ.mul (((hq (d₁ u) hm).comp h₁).mul hd2))

private theorem cylinder_factor_pullback {upper : Bool} {δ Δ : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hδ : AnalyticOnNhd ℂ δ (RtEndChartSpec.chart upper '' U))
    (hΔ : EqOn (δ ∘ RtEndChartSpec.chart upper) Δ U) {z : ℂ} (hz : z ∈ U) :
    let q := RtEndChartSpec.chart upper
    let a := RtEndChartSpec.scale upper
    HasDerivAt (fun u => a * u * δ u)
      (a * δ (q z) + deriv Δ z) (q z) ∧
    deriv δ (q z) * (q z * a) = deriv Δ z ∧
    cylinderFactor a δ (q z) = timeFactor Δ z := by
  let q := RtEndChartSpec.chart upper
  let a := RtEndChartSpec.scale upper
  let δ₁ : ℂ → ℂ := fun w => deriv δ w * (w * a)
  have hchart (w : ℂ) : HasDerivAt q (q w * a) w := by
    simpa only [q, a, RtEndChartSpec.chart, id_eq, mul_one] using!
      (((hasDerivAt_id w).const_mul a).cexp)
  have h1 (w : ℂ) (hw : w ∈ U) : δ₁ (q w) = deriv Δ w := by
    have h := ((hδ _ ⟨w, hw, rfl⟩).differentiableAt.hasDerivAt.comp w (hchart w)).deriv
    have he : δ ∘ q =ᶠ[𝓝 w] Δ := Filter.Eventually.mono (hU.mem_nhds hw) fun v hv => hΔ hv
    exact h.symm.trans he.deriv_eq
  have h2 : deriv δ₁ (q z) * (q z * a) = iteratedDeriv 2 Δ z := by
    have hd : AnalyticAt ℂ δ₁ (q z) :=
      (hδ _ ⟨z, hz, rfl⟩).deriv.mul (analyticAt_id.mul analyticAt_const)
    have h := (hd.differentiableAt.hasDerivAt.comp z (hchart z)).deriv
    have he : δ₁ ∘ q =ᶠ[𝓝 z] deriv Δ := Filter.Eventually.mono (hU.mem_nhds hz) fun w hw => h1 w hw
    simpa [iteratedDeriv_succ] using h.symm.trans he.deriv_eq
  have hval : δ (q z) = Δ z := hΔ hz
  change HasDerivAt (fun u => a * u * δ u)
      (a * δ (q z) + deriv Δ z) (q z) ∧
    deriv δ (q z) * (q z * a) = deriv Δ z ∧
    cylinderFactor a δ (q z) = timeFactor Δ z
  refine ⟨?_, h1 z hz, ?_⟩
  · have he := ((hasDerivAt_id (q z)).const_mul a).mul
      (hδ _ ⟨z, hz, rfl⟩).differentiableAt.hasDerivAt
    rw [← h1 z hz]
    have heq : a * 1 * δ (q z) + (a * id (q z)) * deriv δ (q z) =
        a * δ (q z) + δ₁ (q z) := by dsimp [δ₁]; ring
    rwa [heq] at he
  · change flowPhi (δ₁ (q z)) + δ (q z) *
      (flowPsi (δ₁ (q z)) * (deriv δ₁ (q z) * (q z * a))) = timeFactor Δ z
    rw [h1 z hz, h2, hval]
    rfl


open RtEndChartSpec (height scale chart radius strip)

private def cylinderGeometry (C : CylinderData) (upper : Bool) (a : ℝ) (b : Option ℝ) : Prop :=
  let D : FlowDomain := .cylinder C
  D.exponentialFactor = scale upper ∧
  D.omegaLift = strip upper a b ∧
  flowCollar D = strip upper (a - 1 / 4) (b.map fun t => t + 1 / 4) ∧
  (∀ s ∈ D.filledEnds, b = none ∧ CylEndSpec.upperEnd s = upper) ∧
  (b = none → (∃ s ∈ D.filledEnds, CylEndSpec.upperEnd s = upper)) ∧
  (∀ z : ℂ, height upper z = a ∨ height upper z ∈ b →
      ∃ s ∈ D.finiteEnds, z.im = C.capHeight s) ∧
  (∀ s ∈ D.finiteEnds, ∀ z : ℂ, z.im = C.capHeight s →
      height upper z = a ∨ height upper z ∈ b)

private theorem cylinder_geometry {C : CylinderData}
    (hlo : C.heights.lower ≠ ⊤) (hhi : C.heights.upper ≠ ⊥)
    (hcap : ∃ s : CylinderEnd, ∃ y : ℝ, C.heights.endpoint s = (y : EReal)) :
    ∃ upper a b, cylinderGeometry C upper a b := by
  cases hl : C.heights.lower using EReal.rec with
  | top => exact (hlo hl).elim
  | bot =>
    cases hu : C.heights.upper using EReal.rec with
    | bot => exact (hhi hu).elim
    | top =>
      obtain ⟨s, e, he⟩ := hcap
      cases s <;> simp [RtCylDataSpec.CylinderInterval.endpoint, hl, hu] at he
    | coe u =>
      refine ⟨false, -C.capHeight .upper, none, ?_⟩
      simp only [cylinderGeometry, RtFlowDataSpec.FlowDomain.exponentialFactor,
        RtFlowDataSpec.FlowDomain.coordinateSign, hl, RtFlowDataSpec.FlowDomain.endSign,
        ite_true, scale, Bool.false_eq_true, ite_false, Complex.ofReal_neg, Complex.ofReal_one,
        neg_mul, one_mul, true_and]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext z
        change _ ∈ C.truncatedHeights.strip 0 ↔ _
        simp [RtCylDataSpec.CylinderInterval.strip, RtCylDataSpec.CylinderData.truncatedHeights,
          hl, hu, strip, height]
      · ext z
        change (_ ∈ C.truncatedHeights.strip (1 / 4)) ↔ _
        simp only [RtCylDataSpec.CylinderInterval.strip, mem_ofPred_eq,
          RtCylDataSpec.CylinderData.truncatedHeights, hl, hu, ite_true, ite_false, EReal.coe_ne_top]
        change (⊥ < ((z.im + 1 / 4 : ℝ) : EReal) ∧
          ((z.im - 1 / 4 : ℝ) : EReal) < (C.capHeight .upper : EReal)) ↔ _
        simp [strip, height, -EReal.coe_add, -EReal.coe_sub]
        constructor <;> intro h <;> linarith
      · intro s hs
        cases s <;> simp_all [RtFlowDataSpec.FlowDomain.filledEnds, RtCylDataSpec.CylinderInterval.infinite,
          CylEndSpec.upperEnd]
      · intro _
        exact ⟨.lower, hl, rfl⟩
      · intro z hz
        simp [height] at hz
        exact ⟨.upper, ⟨u, hu⟩, by linarith⟩
      · intro s hs z hz
        cases s with
        | lower => rcases hs with ⟨e, he⟩; simp [RtCylDataSpec.CylinderInterval.endpoint, hl] at he
        | upper => exact Or.inl (by simp [height, hz])
  | coe l =>
    cases hu : C.heights.upper using EReal.rec with
    | bot => exact (hhi hu).elim
    | top =>
      refine ⟨true, C.capHeight .lower, none, ?_⟩
      simp only [cylinderGeometry, RtFlowDataSpec.FlowDomain.exponentialFactor,
        RtFlowDataSpec.FlowDomain.coordinateSign, hl, RtFlowDataSpec.FlowDomain.endSign,
        EReal.coe_ne_bot, ite_false, scale, ite_true, Complex.ofReal_one, one_mul, true_and]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext z
        change _ ∈ C.truncatedHeights.strip 0 ↔ _
        simp [RtCylDataSpec.CylinderInterval.strip, RtCylDataSpec.CylinderData.truncatedHeights,
          hl, hu, strip, height]
      · ext z
        change (_ ∈ C.truncatedHeights.strip (1 / 4)) ↔ _
        simp only [RtCylDataSpec.CylinderInterval.strip, mem_ofPred_eq,
          RtCylDataSpec.CylinderData.truncatedHeights, hl, hu, ite_true, ite_false, EReal.coe_ne_bot]
        change ((C.capHeight .lower : EReal) < ((z.im + 1 / 4 : ℝ) : EReal) ∧
          ((z.im - 1 / 4 : ℝ) : EReal) < ⊤) ↔ _
        simp [strip, height, -EReal.coe_add, -EReal.coe_sub]
        constructor <;> intro h <;> linarith
      · intro s hs
        cases s <;> simp_all [RtFlowDataSpec.FlowDomain.filledEnds, RtCylDataSpec.CylinderInterval.infinite,
          CylEndSpec.upperEnd]
      · intro _
        exact ⟨.upper, hu, rfl⟩
      · intro z hz
        simp [height] at hz
        exact ⟨.lower, ⟨l, hl⟩, hz⟩
      · intro s hs z hz
        cases s with
        | lower => exact Or.inl (by simpa [height] using hz)
        | upper => rcases hs with ⟨e, he⟩; simp [RtCylDataSpec.CylinderInterval.endpoint, hu] at he
    | coe u =>
      refine ⟨true, C.capHeight .lower, some (C.capHeight .upper), ?_⟩
      simp only [cylinderGeometry, RtFlowDataSpec.FlowDomain.exponentialFactor,
        RtFlowDataSpec.FlowDomain.coordinateSign, hl, RtFlowDataSpec.FlowDomain.endSign,
        EReal.coe_ne_bot, ite_false, scale, ite_true, Complex.ofReal_one, one_mul, true_and]
      refine ⟨?_, ?_, ?_, by simp, ?_, ?_⟩
      · ext z
        change _ ∈ C.truncatedHeights.strip 0 ↔ _
        simp [RtCylDataSpec.CylinderInterval.strip, RtCylDataSpec.CylinderData.truncatedHeights,
          hl, hu, strip, height]
      · ext z
        change (_ ∈ C.truncatedHeights.strip (1 / 4)) ↔ _
        simp only [RtCylDataSpec.CylinderInterval.strip, mem_ofPred_eq,
          RtCylDataSpec.CylinderData.truncatedHeights, hl, hu, ite_false, EReal.coe_ne_bot, EReal.coe_ne_top]
        change ((C.capHeight .lower : EReal) < ((z.im + 1 / 4 : ℝ) : EReal) ∧
          ((z.im - 1 / 4 : ℝ) : EReal) < (C.capHeight .upper : EReal)) ↔ _
        simp [strip, height, -EReal.coe_add, -EReal.coe_sub]
        constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · intro s hs
        cases s <;> simp_all [RtFlowDataSpec.FlowDomain.filledEnds, RtCylDataSpec.CylinderInterval.infinite]
      · intro z hz
        simp [height] at hz
        exact hz.elim (fun h => ⟨.lower, ⟨l, hl⟩, h⟩) (fun h => ⟨.upper, ⟨u, hu⟩, h.symm⟩)
      · intro s hs z hz
        cases s with
        | lower => exact Or.inl (by simpa [height] using hz)
        | upper => exact Or.inr (by simpa [height] using hz.symm)


private def innerRadius (b : Option ℝ) : ℝ := (b.map radius).getD 0

private theorem innerRadius_nonneg (b : Option ℝ) : 0 ≤ innerRadius b := by
  cases b <;> simp [innerRadius, radius, (Real.exp_pos _).le]

private theorem radius_lt_radius' {x y : ℝ} : radius x < radius y ↔ y < x := by
  unfold radius
  rw [Real.exp_lt_exp, mul_lt_mul_left_of_neg (neg_neg_of_pos (by positivity))]

private theorem norm_chart' (upper : Bool) (z : ℂ) :
    ‖chart upper z‖ = radius (height upper z) := by
  rw [chart, Complex.norm_exp, radius]
  congr 1
  cases upper <;> simp [height, scale, Complex.mul_re, Complex.mul_im]

private theorem open_directed_strip (upper : Bool) (a : ℝ) (b : Option ℝ) :
    IsOpen (strip upper a b) := by
  have H : Continuous (height upper) := by
    cases upper
    · exact Complex.continuous_im.neg
    · exact Complex.continuous_im
  cases b with
  | none => simpa [strip] using isOpen_lt continuous_const H
  | some h =>
    have he : strip upper a (some h) =
        {z | a < height upper z} ∩ {z | height upper z < h} := by
      ext z
      simp [strip]
    rw [he]
    exact (isOpen_lt continuous_const H).inter (isOpen_lt H continuous_const)

private theorem open_chart_domain (a : ℝ) (b : Option ℝ) : IsOpen (RtEndChartSpec.chartDomain a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem collar_chart_extension {upper : Bool} {a : ℝ} {b : Option ℝ} {Δ : ℂ → ℂ}
    (hA : AnalyticOnNhd ℂ Δ (strip upper a b))
    (hperiod : RtEndChartSpec.UnitPeriodicOn (strip upper a b) Δ)
    (hbounded : ∃ M : ℝ, ∀ z ∈ strip upper a b, ‖Δ z‖ ≤ M) :
    ∃ δ : ℂ → ℂ, AnalyticOnNhd ℂ δ
        (if b.isNone then ball (0 : ℂ) (radius a) else RtEndChartSpec.chartDomain a b) ∧
      EqOn (δ ∘ chart upper) Δ (strip upper a b) ∧
      (b = none → Tendsto Δ (comap (height upper) atTop) (𝓝 (δ 0))) := by
  have hd : DifferentiableOn ℂ Δ (strip upper a b) := hA.differentiableOn
  cases b with
  | none =>
    obtain ⟨δ, hδ, he, ht, _⟩ := periodicEndRemovable upper a Δ hd hperiod hbounded
    exact ⟨δ, by simpa using hδ.analyticOnNhd isOpen_ball, he, fun _ => ht⟩
  | some b =>
    obtain ⟨δ, hδ, he, _⟩ := periodicStripDescent upper a (some b) Δ hd hperiod
    exact ⟨δ, by simpa using hδ.analyticOnNhd (open_chart_domain a _), he, by simp⟩

private theorem cyl_end_limit_unique {upper : Bool} {Δ : ℂ → ℂ} {A B : ℂ}
    (hA : Tendsto Δ (comap (height upper) atTop) (𝓝 A))
    (hB : Tendsto Δ (comap (height upper) atTop) (𝓝 B)) : A = B := by
  have hs : Function.Surjective (height upper) := by
    intro x
    cases upper
    · exact ⟨(-x : ℝ) * Complex.I, by simp [height, Complex.mul_im]⟩
    · exact ⟨(x : ℂ) * Complex.I, by simp [height, Complex.mul_im]⟩
  let : (comap (height upper) atTop).NeBot := Filter.comap_neBot fun t ht => by
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem ht
    obtain ⟨z, rfl⟩ := hs x
    exact ⟨z, hx⟩
  exact tendsto_nhds_unique hA hB

private theorem residue_at_end {η s : ℝ} {A scale : ℂ} {δ : ℂ → ℂ} {ω X : ℂ → ℂ}
    (hη : 0 < η) (ha : scale ≠ 0) (hA : A ≠ 0) (hs : s * A.im ≤ 0)
    (hscale : scale = (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))
    (hδ : AnalyticAt ℂ δ 0) (hδ0 : δ 0 = A)
    (hform : ω =ᶠ[𝓝[≠] 0] fun u => (η : ℂ) * cylinderFactor scale δ u / (scale * u * δ u))
    (hfield : X =ᶠ[𝓝 0] fun u => (scale * u * δ u) / ((η : ℂ) * cylinderFactor scale δ u)) :
    let r := (η : ℂ) / (scale * A)
    FlowSimplePole ω 0 r ∧ 0 ≤ r.re ∧
    (fun u : ℂ => X u - u / r) =O[𝓝 0] (fun u => u ^ 2) := by
  let g : ℂ → ℂ := fun u => (η : ℂ) * cylinderFactor scale δ u / (scale * δ u)
  have hf : AnalyticAt ℂ (cylinderFactor scale δ) 0 :=
    cylinderFactor_analytic hδ (by norm_num)
  have hden : scale * δ 0 ≠ 0 := mul_ne_zero ha (hδ0 ▸ hA)
  have hg : AnalyticAt ℂ g 0 := (analyticAt_const.mul hf).div (analyticAt_const.mul hδ) hden
  have hval : g 0 = (η : ℂ) / (scale * A) := by simp [g, cylinderFactor_zero, hδ0]
  have hn : (η : ℂ) / (scale * A) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hη.ne') (mul_ne_zero ha hA)
  refine ⟨⟨g, hg, hval, hn, ?_⟩, ?_, ?_⟩
  · have hnear := (hδ.continuousAt.eventually_ne (hδ0 ▸ hA)).filter_mono
      (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    filter_upwards [hform, self_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ), hnear] with u he hu hd
    have hu' : u ≠ 0 := hu
    rw [he, sub_zero]
    unfold g
    field_simp
  · rw [hscale]
    exact end_residue_nonnegative hη.le hs
  · refine (linear_field_expansion hg hval hn).congr' ?_ (.of_forall fun _ => rfl)
    filter_upwards [hfield] with u hu
    rw [hu]
    dsimp [g]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring


private theorem cylinder_omega_height {C : CylinderData} {m : ℝ}
    (hlo : C.heights.lower ≠ ⊤) (hhi : C.heights.upper ≠ ⊥)
    (hc : RtCylDataSpec.CylinderCaps C m) {z : ℂ}
    (hz : z ∈ (RtFlowDataSpec.FlowDomain.cylinder C).omegaLift) :
    z.im ∈ C.heights.interior := by
  change C.truncatedHeights.lower < ((z.im + 0 : ℝ) : EReal) ∧
    ((z.im - 0 : ℝ) : EReal) < C.truncatedHeights.upper at hz
  simp only [add_zero, sub_zero] at hz
  change C.heights.lower < (z.im : EReal) ∧ (z.im : EReal) < C.heights.upper
  constructor
  · cases hl : C.heights.lower using EReal.rec with
    | top => exact (hlo hl).elim
    | bot => exact EReal.bot_lt_coe _
    | coe l =>
      have hcap := (hc.2 .lower l hl).2.1.1
      have ht : C.truncatedHeights.lower = (C.capHeight .lower : EReal) := by
        simp [RtCylDataSpec.CylinderData.truncatedHeights, hl]
      exact (hl ▸ hcap).trans (ht ▸ hz.1)
  · cases hu : C.heights.upper using EReal.rec with
    | bot => exact (hhi hu).elim
    | top => exact EReal.coe_lt_top _
    | coe u =>
      have hcap := (hc.2 .upper u hu).2.1.2
      have ht : C.truncatedHeights.upper = (C.capHeight .upper : EReal) := by
        simp [RtCylDataSpec.CylinderData.truncatedHeights, hu]
      exact (ht ▸ hz.2).trans (hu ▸ hcap)

private theorem compact_radial_band (a : ℝ) (b : Option ℝ) :
    IsCompact {u : ℂ | innerRadius b ≤ ‖u‖ ∧ ‖u‖ ≤ radius a} := by
  apply (isCompact_closedBall (0 : ℂ) (radius a)).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro u hu
    exact mem_closedBall.mpr (by simpa [dist_zero_right] using hu.2)

private theorem radial_band_in_collar {a : ℝ} {b : Option ℝ} {u : ℂ}
    (hu : innerRadius b ≤ ‖u‖ ∧ ‖u‖ ≤ radius a) :
    u ∈ (if (b.map (fun t => t + 1 / 4)).isNone then ball (0 : ℂ) (radius (a - 1 / 4))
          else RtEndChartSpec.chartDomain (a - 1 / 4) (b.map (fun t => t + 1 / 4))) := by
  have htop : ‖u‖ < radius (a - 1 / 4) := hu.2.trans_lt (radius_lt_radius'.mpr (by linarith))
  cases b with
  | none => simpa [mem_ball, dist_zero_right] using htop
  | some b =>
    exact ⟨(radius_lt_radius'.mpr (by linarith : b < b + 1 / 4)).trans_le hu.1, htop⟩

private theorem radial_band_lift {upper : Bool} {a : ℝ} {b : Option ℝ} {z : ℂ}
    (hz : innerRadius b ≤ ‖chart upper z‖ ∧ ‖chart upper z‖ ≤ radius a) :
    z ∈ strip upper a b ∨ height upper z = a ∨ height upper z ∈ b := by
  rw [norm_chart'] at hz
  have hlo : a ≤ height upper z := le_of_not_gt fun h =>
    (not_lt_of_ge hz.2) (radius_lt_radius'.mpr h)
  rcases eq_or_lt_of_le hlo with h | h
  · exact Or.inr (Or.inl h.symm)
  cases b with
  | none => exact Or.inl ⟨h, by simp⟩
  | some b =>
    have hhi : height upper z ≤ b := le_of_not_gt fun h' =>
      (not_lt_of_ge hz.1) (radius_lt_radius'.mpr h')
    rcases eq_or_lt_of_le hhi with h' | h'
    · exact Or.inr (Or.inr (by simp [h']))
    · exact Or.inl ⟨h, by simpa using h'⟩


private theorem omega_strip_subset {C : CylinderData} {upper : Bool} {a : ℝ} {b : Option ℝ}
    (hΩ : (RtFlowDataSpec.FlowDomain.cylinder C).omegaLift = strip upper a b)
    (hU : flowCollar (.cylinder C) = strip upper (a - 1 / 4) (b.map fun t => t + 1 / 4))
    {z : ℂ} (hz : z ∈ (RtFlowDataSpec.FlowDomain.cylinder C).omegaLift) :
    z ∈ strip upper (a - 1 / 4) (b.map fun t => t + 1 / 4) := by
  rw [hΩ] at hz
  refine ⟨by linarith [hz.1], ?_⟩
  cases b with
  | none => simp
  | some b =>
    have h : height upper z < b := hz.2 _ (by simp)
    simpa using (show height upper z < b + 1 / 4 by linarith)

private theorem cylinder_form_at (C : CylinderData) (r : RtCylDataSpec.CylinderReturn)
    (η m : ℝ) (hη : 0 < η)
    (hOmegaNonempty : (RtFlowDataSpec.FlowDomain.cylinder C).omegaLift.Nonempty) (hlo : C.heights.lower ≠ ⊤) (hhi : C.heights.upper ≠ ⊥)
    (hcap : ∃ s : CylinderEnd, ∃ y : ℝ, C.heights.endpoint s = (y : EReal))
    (hc : RtCylDataSpec.CylinderCaps C m) (hm : RtCylDataSpec.CylinderZeros r C)
    (hL : RtCylDataSpec.CylinderLiftOnStrip C)
    (hEnd : ∀ s, C.heights.infinite s → ∃ A : ℂ,
      Tendsto C.Δ (comap (height (CylEndSpec.upperEnd s)) atTop) (𝓝 A) ∧
      A ≠ 0 ∧ RtFlowDataSpec.FlowDomain.endSign s * A.im ≤ 0)
    (hF : ∀ z ∈ flowCollar (.cylinder C), z ∈ C.heights.strip 4 ∧
      ‖deriv C.Δ z‖ < 1 / 2 ∧ timeFactor C.Δ z ≠ 0) :
    FlowFormAt (.cylinder C) η := by
  let D : FlowDomain := .cylinder C
  let ω := RtFlowDataSpec.flowCoordinateForm D η
  let X := RtFlowDataSpec.flowCoordinateField D η
  let P := FormSpec.flowPoleSet D
  obtain ⟨upper, a, b, hscale, hΩ, hU, hS, hS', hbdy, hbdy'⟩ :=
    cylinder_geometry hlo hhi hcap
  let a' := a - 1 / 4
  let b' := b.map (fun t => t + 1 / 4)
  let q := chart upper
  let k := scale upper
  let U := strip upper a' b'
  let V := if b'.isNone then ball (0 : ℂ) (radius a') else RtEndChartSpec.chartDomain a' b'
  let K := {u : ℂ | innerRadius b ≤ ‖u‖ ∧ ‖u‖ ≤ radius a}
  have hU' : flowCollar D = U := hU
  have huOpen : IsOpen U := open_directed_strip _ _ _
  have hvOpen : IsOpen V := by
    dsimp [V]
    split <;> first | exact isOpen_ball | exact open_chart_domain _ _
  have hKV : K ⊆ V := fun _ h => radial_band_in_collar h
  have hk : k ≠ 0 := by cases upper <;> simp [k, scale]
  have hq : D.project = q := by
    funext z
    change Complex.exp (D.exponentialFactor * z) = Complex.exp (k * z)
    rw [hscale]
  obtain ⟨hmap, _, _, _, _⟩ := stripExponential upper a' b'
  have hA := displacement_analytic hL.1
  have hF' (z : ℂ) (hz : z ∈ U) := hF z (hU'.symm ▸ hz)
  obtain ⟨δ, hδ, hδq, hlim⟩ := collar_chart_extension
    (fun z hz => hA z (hF' z hz).1)
    (fun z hz => hL.2.1 z (hF' z hz).1)
    ⟨2 * C.τ, fun z hz => hL.2.2 z (hF' z hz).1⟩
  have hmapV : MapsTo q U V := by
    intro z hz
    have hp := hmap hz
    by_cases h : b' = none
    · simpa [V, h, RtEndChartSpec.chartDomain, mem_ball, dist_zero_right] using hp.2
    · have h' : b'.isNone = false := by cases hb' : b' <;> simp_all
      simpa [V, h'] using hp
  let n : ℂ → ℂ := fun u => (η : ℂ) * cylinderFactor k δ u
  let d : ℂ → ℂ := fun u => k * u * δ u
  have hRep (u : ℂ) (hu : u ∈ V) (h0 : u ≠ 0) : D.representative u ∈ U ∧
      q (D.representative u) = u := by
    have hqr : q (D.representative u) = u := by
      change Complex.exp (k * (Complex.log u / D.exponentialFactor)) = u
      rw [hscale]
      change Complex.exp (k * (Complex.log u / k)) = u
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hk, Complex.exp_log h0]
    have hdom : u ∈ RtEndChartSpec.chartDomain a' b' := by
      by_cases h : b' = none
      · rw [show RtEndChartSpec.chartDomain a' b' = {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < radius a'} by simp [h, RtEndChartSpec.chartDomain]]
        exact ⟨norm_pos_iff.mpr h0, by simpa [V, h, mem_ball, dist_zero_right] using hu⟩
      · have h' : b'.isNone = false := by cases hb' : b' <;> simp_all
        simpa [V, h'] using hu
    refine ⟨?_, hqr⟩
    have hz : q (D.representative u) ∈ RtEndChartSpec.chartDomain a' b' := by rw [hqr]; exact hdom
    change innerRadius b' < ‖q (D.representative u)‖ ∧ _ at hz
    rw [show ‖q (D.representative u)‖ = radius (height upper (D.representative u)) from
      norm_chart' _ _] at hz
    cases hb' : b' with
    | none => exact ⟨radius_lt_radius'.mp hz.2, by simp [hb']⟩
    | some h =>
      exact ⟨radius_lt_radius'.mp hz.2, by
        have hp : radius h < radius (height upper (D.representative u)) := by
          simpa [innerRadius, hb'] using hz.1
        simpa [hb'] using radius_lt_radius'.mp hp⟩
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  have hden : AnalyticOnNhd ℂ d V :=
    fun u hu => ((analyticAt_const.mul analyticAt_id).mul (hδ u hu))
  have hpull (z : ℂ) (hz : z ∈ U) := cylinder_factor_pullback huOpen
    (hδ.mono (image_subset_iff.mpr hmapV)) hδq hz
  have hnum : AnalyticOnNhd ℂ n V := by
    intro u hu
    refine analyticAt_const.mul (cylinderFactor_analytic (hδ u hu) ?_)
    by_cases h0 : u = 0
    · simp [h0]
    · obtain ⟨hz, he⟩ := hRep u hu h0
      rw [← he, (hpull _ hz).2.1]
      exact (hF' _ hz).2.1
  have hnz (u : ℂ) (hu : u ∈ V) : n u ≠ 0 := by
    by_cases h0 : u = 0
    · simp [n, h0, cylinderFactor_zero, hηc]
    · obtain ⟨hz, he⟩ := hRep u hu h0
      change (η : ℂ) * cylinderFactor k δ u ≠ 0
      rw [← he, (hpull _ hz).2.2]
      exact mul_ne_zero hηc (hF' _ hz).2.2
  have hω (u : ℂ) (hu : u ∈ V) (hd : d u ≠ 0) : ω u = n u / d u := by
    have h0 : u ≠ 0 := by intro he; apply hd; simp [d, he]
    obtain ⟨hz, he⟩ := hRep u hu h0
    have hval : δ u = C.Δ (D.representative u) := calc
      δ u = δ (q (D.representative u)) := congrArg δ he.symm
      _ = _ := hδq hz
    have hne : C.Δ (D.representative u) ≠ 0 := by
      intro hn
      apply hd
      simp [d, hval, hn]
    change flowTimeForm η C.Δ (D.representative u) / (D.exponentialFactor * u) = n u / d u
    rw [hscale, timeForm_factor _ _ _ hne]
    have hf : cylinderFactor k δ u = timeFactor C.Δ (D.representative u) := calc
      cylinderFactor k δ u = cylinderFactor k δ (q (D.representative u)) :=
        congrArg (cylinderFactor k δ) he.symm
      _ = _ := (hpull _ hz).2.2
    simp only [n, d, hf, hval]
    ring
  have hX (u : ℂ) (hu : u ∈ V) : X u = d u / n u := by
    by_cases h0 : u = 0
    · subst u
      show D.exponentialFactor * 0 * _ = d 0 / n 0
      simp [d]
    obtain ⟨hz, he⟩ := hRep u hu h0
    have hval : δ u = C.Δ (D.representative u) := calc
      δ u = δ (q (D.representative u)) := congrArg δ he.symm
      _ = _ := hδq hz
    have hf : cylinderFactor k δ u = timeFactor C.Δ (D.representative u) := calc
      cylinderFactor k δ u = cylinderFactor k δ (q (D.representative u)) :=
        congrArg (cylinderFactor k δ) he.symm
      _ = _ := (hpull _ hz).2.2
    change D.exponentialFactor * u * flowField η C.Δ (D.representative u) = _
    rw [hscale, field_factor]
    simp only [d, n, hval, hf]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    ring
  have hBoundary (z : ℂ) (hz : height upper z = a ∨ height upper z ∈ b) : C.Δ z ≠ 0 := by
    obtain ⟨s, ⟨e, he⟩, hIm⟩ := hbdy z hz
    have hrew : (z.re : ℂ) + (C.capHeight s : ℂ) * Complex.I = z := by
      rw [← hIm]
      exact Complex.re_add_im z
    exact norm_pos_iff.mp (hc.1.trans_le (hrew ▸ (hc.2 s e he).2.2 z.re))
  have hab : ∀ t ∈ b, a < t := by
    obtain ⟨x, hx⟩ := hOmegaNonempty
    rw [hΩ] at hx
    exact fun t ht => hx.1.trans (hx.2 _ ht)
  have boundary_strip_subset {z : ℂ} (hz : height upper z = a ∨ height upper z ∈ b) :
      z ∈ U := by
    cases b with
    | none =>
      have he : height upper z = a := by simpa using hz
      exact ⟨by dsimp [a']; linarith, by simp [b']⟩
    | some t =>
      have hlt := hab t (by simp)
      have he : height upper z = a ∨ height upper z = t := by simpa [eq_comm] using hz
      refine ⟨?_, ?_⟩
      · rcases he with he | he <;> dsimp [a'] <;> linarith
      · simp only [b', Option.map_some, Option.mem_some_iff, forall_eq']
        rcases he with he | he <;> linarith
  have hSide (z : ℂ) (hz : height upper z = a ∨ height upper z ∈ b) : q z ∈ K := by
    change innerRadius b ≤ ‖q z‖ ∧ ‖q z‖ ≤ radius a
    rw [norm_chart']
    obtain h | h := hz
    · rw [h]
      cases b with
      | none => exact ⟨innerRadius_nonneg none |>.trans (Real.exp_pos _).le, le_rfl⟩
      | some t => exact ⟨(radius_lt_radius'.mpr (hab t (by simp))).le, le_rfl⟩
    · cases b with
      | none => simp at h
      | some t =>
        have he : height upper z = t := by simpa [eq_comm] using h
        rw [he]
        exact ⟨le_rfl, (radius_lt_radius'.mpr (hab t (by simp))).le⟩
  have hCompact : D.compactification ⊆ K := by
    intro p hp
    rcases hp with (⟨z, hz, rfl⟩ | hp) | ⟨s, hs, rfl⟩
    · rw [hq]
      exact ⟨(stripExponential upper a b).1 (hΩ ▸ hz) |>.1.le,
        (stripExponential upper a b).1 (hΩ ▸ hz) |>.2.le⟩
    · simp only [RtFlowDataSpec.FlowDomain.caps, mem_iUnion, mem_image] at hp
      obtain ⟨c, hc', t, _, rfl⟩ := hp
      obtain ⟨s, hs, rfl⟩ := hc'
      change D.project (D.capLift (some s) t) ∈ K
      rw [hq]
      apply hSide
      exact hbdy' s hs _ (by simp [D, RtFlowDataSpec.FlowDomain.capLift, Complex.mul_im])
    · exact ⟨by simp [innerRadius, (hS s hs).1], by
        have hr : 0 ≤ radius a := (Real.exp_pos _).le
        simpa only [norm_zero] using hr⟩
  have hEndδ (s : CylinderEnd) (hs : s ∈ D.filledEnds) :
      Tendsto C.Δ (comap (height (CylEndSpec.upperEnd s)) atTop) (𝓝 (δ 0)) ∧
      δ 0 ≠ 0 ∧ RtFlowDataSpec.FlowDomain.endSign s * (δ 0).im ≤ 0 := by
    obtain ⟨hb, hsu⟩ := hS s hs
    have ht := hlim (by simp [b', hb])
    obtain ⟨A, hA', hAz, hAs⟩ := hEnd s hs
    rw [hsu] at hA' ⊢
    rw [← cyl_end_limit_unique hA' ht]
    exact ⟨hA', hAz, hAs⟩
  have hAt0 (hu : (0 : ℂ) ∈ K) : ∃ s ∈ D.filledEnds,
      (0 : ℂ) ∈ V ∧ δ 0 ≠ 0 := by
    have hb : b = none := by
      cases hb : b with
      | none => rfl
      | some b =>
        have h : radius b ≤ (0 : ℝ) := by simpa [innerRadius, hb] using hu.1
        exact (not_le_of_gt (Real.exp_pos _) h).elim
    obtain ⟨s, hs, _⟩ := hS' hb
    exact ⟨s, hs, hKV hu, (hEndδ s hs).2.1⟩
  have hZeroLift {u : ℂ} (hu : u ∈ K) (hu0 : u ≠ 0) (hd : d u = 0) :
      ∃ z ∈ D.omegaLift, q z = u ∧ C.Δ z = 0 := by
    obtain ⟨hz, he⟩ := hRep u (hKV hu) hu0
    have hval : δ u = C.Δ (D.representative u) := calc
      δ u = δ (q (D.representative u)) := congrArg δ he.symm
      _ = _ := hδq hz
    have hz0 : C.Δ (D.representative u) = 0 := by
      rw [← hval]
      exact (mul_eq_zero.mp hd).resolve_left (mul_ne_zero hk hu0)
    have ht : q (D.representative u) ∈ K := by rw [he]; exact hu
    have hi := (radial_band_lift ht).resolve_right (fun hh => hBoundary _ hh hz0)
    exact ⟨D.representative u, hΩ.symm ▸ hi, he, hz0⟩
  have hZero (u : ℂ) (hu : u ∈ K) (hd : d u = 0) :
      u ∈ P ∧ deriv d u ≠ 0 := by
    by_cases hu0 : u = 0
    · subst u
      obtain ⟨s, hs, hv, hδ0⟩ := hAt0 hu
      refine ⟨Or.inr ⟨s, hs, rfl⟩, ?_⟩
      have he := (((hasDerivAt_id (0 : ℂ)).const_mul k).mul
        (hδ 0 hv).differentiableAt.hasDerivAt).deriv
      change deriv d 0 = _ at he
      rw [he]
      simpa using mul_ne_zero hk hδ0
    · obtain ⟨z, hz, he, hz0⟩ := hZeroLift hu hu0 hd
      refine ⟨Or.inl ⟨z, ⟨hz, hz0⟩, hq.symm ▸ he⟩, ?_⟩
      have ht : z ∈ U := omega_strip_subset hΩ hU' hz
      have hdz := (hpull z ht).1.deriv
      change deriv d (q z) = _ at hdz
      have hval : δ (q z) = C.Δ z := hδq ht
      rw [hval, hz0, mul_zero, zero_add] at hdz
      rw [← he, hdz]
      have hn := (hm z (cylinder_omega_height hlo hhi hc hz) hz0).1
      rw [show C.lift = RtFlowDataSpec.flowLift C.Δ from rfl,
        multiplier_eq (hA z (hF' z ht).1).differentiableAt] at hn
      exact fun h => hn (by simp [h])
  have hPoleZero : P ⊆ K ∩ {u | d u = 0} := by
    intro u hu
    rcases hu with ⟨z, ⟨hz, hz0⟩, rfl⟩ | ⟨s, hs, rfl⟩
    · change C.Δ z = 0 at hz0
      have hv := hCompact (show D.project z ∈ D.compactification from Or.inl (Or.inl ⟨z, hz, rfl⟩))
      refine ⟨hv, ?_⟩
      have ht : z ∈ U := omega_strip_subset hΩ hU' hz
      have hval : δ (q z) = C.Δ z := hδq ht
      show d (D.project z) = 0
      rw [hq]
      simp [d, hval, hz0]
    · exact ⟨hCompact (show (0 : ℂ) ∈ D.compactification from Or.inr ⟨s, hs, rfl⟩), by simp [d]⟩
  have hReg (u : ℂ) (hu : u ∈ D.compactification \ P) : d u ≠ 0 :=
    fun he => hu.2 (hZero u (hCompact hu.1) he).1
  have hPair {u : ℂ} (hu : u ∈ V) (hd : d u ≠ 0) : ω u ≠ 0 ∧ ω u * X u = 1 := by
    rw [hω u hu hd, hX u hu]
    refine ⟨div_ne_zero (hnz u hu) hd, ?_⟩
    field_simp [hnz u hu]
  have hωa {u : ℂ} (hu : u ∈ V) (hd : d u ≠ 0) : AnalyticAt ℂ ω u := by
    apply ((hnum u hu).div (hden u hu) hd).congr
    filter_upwards [hvOpen.mem_nhds hu, (hden u hu).continuousAt.eventually_ne hd] with w hw hd'
    exact (hω w hw hd').symm
  change FlowFormAt D η
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (finite_simple_zeros (compact_radial_band a b)
      (fun u hu => (hden u (hKV hu)).continuousAt.continuousWithinAt)
      (fun u hu hd => ⟨hden u (hKV hu), (hZero u hu hd).2⟩)).subset hPoleZero
  · apply disjoint_left.mpr
    intro u hu hc'
    have hd := (hPoleZero hu).2
    simp only [RtFlowDataSpec.FlowDomain.caps, mem_iUnion, mem_image] at hc'
    obtain ⟨c, hc', t, _, rfl⟩ := hc'
    obtain ⟨s, hs, rfl⟩ := hc'
    let z := D.capLift (some s) t
    have hz : height upper z = a ∨ height upper z ∈ b :=
      hbdy' s hs z (by simp [z, D, RtFlowDataSpec.FlowDomain.capLift, Complex.mul_im])
    have hzu : z ∈ U := boundary_strip_subset hz
    have hval : δ (q z) = C.Δ z := hδq hzu
    change d (D.project z) = 0 at hd
    rw [hq] at hd
    exact (mul_ne_zero (mul_ne_zero hk (Complex.exp_ne_zero _))
      (hval ▸ hBoundary z hz)) hd
  · intro u hu
    have huv := hKV (hCompact hu)
    apply ((hden u huv).div (hnum u huv) (hnz u huv)).congr
    filter_upwards [hvOpen.mem_nhds huv] with w hw
    exact (hX w hw).symm
  · exact fun u hu => hωa (hKV (hCompact hu.1)) (hReg u hu)
  · exact fun u hu => hPair (hKV (hCompact hu.1)) (hReg u hu)
  · intro z hz hz0
    change C.Δ z = 0 at hz0
    obtain ⟨h1, h2, _⟩ := hm z (cylinder_omega_height hlo hhi hc hz) hz0
    refine ⟨h1, h2, ?_, ?_⟩
    · have ht : z ∈ U := omega_strip_subset hΩ hU' hz
      have hv := hmapV ht
      have hval : δ (q z) = C.Δ z := hδq ht
      have hd0 : d (q z) = 0 := by simp [d, hval, hz0]
      have hdz := (hpull z ht).1.deriv
      change deriv d (q z) = _ at hdz
      rw [hval, hz0, mul_zero, zero_add] at hdz
      have hM := multiplier_eq (hA z (hF' z ht).1).differentiableAt
      have hdiff : deriv C.Δ z ≠ 0 :=
        fun he => h1 (by change deriv (RtFlowDataSpec.flowLift C.Δ) z = 1; rw [hM, he, add_zero])
      have hres : n (q z) / deriv d (q z) = (η : ℂ) / Complex.log (deriv D.lift z) := by
        change n (q z) / deriv d (q z) = (η : ℂ) /
          Complex.log (deriv (RtFlowDataSpec.flowLift C.Δ) z)
        rw [hM, hdz]
        change (η : ℂ) * cylinderFactor k δ (q z) / deriv C.Δ z = _
        rw [show cylinderFactor k δ (q z) = timeFactor C.Δ z from (hpull z ht).2.2]
        simp [timeFactor, RtFlowDataSpec.flowPhi, hdiff, hz0]
        field_simp
      rw [hq, ← hres]
      apply simple_pole_quotient (hnum _ hv) (hden _ hv) hd0 (hdz ▸ hdiff) (hnz _ hv)
      filter_upwards [(Filter.Eventually.filter_mono nhdsWithin_le_nhds (hvOpen.mem_nhds hv : ∀ᶠ u in 𝓝 (q z), u ∈ V)), eventually_ne_at_simple_zero (hden _ hv) hd0 (hdz ▸ hdiff)] with u hu hdu
      exact hω u hu hdu
    · exact (timeForm_interior_pole hη (hA z (hF' z (omega_strip_subset hΩ hU' hz)).1)
        (hF' z (omega_strip_subset hΩ hU' hz)).2.1 hz0 h1 h2).2
  · intro s hs
    obtain ⟨hlt, hδ0, hsign⟩ := hEndδ s hs
    refine ⟨δ 0, hlt, hδ0, hsign, ?_⟩
    have hv : (0 : ℂ) ∈ V := hKV (hCompact (Or.inr ⟨s, hs, rfl⟩))
    have hsc : k = (RtFlowDataSpec.FlowDomain.endSign s : ℂ) *
        (2 * (Real.pi : ℂ) * Complex.I) := by
      change scale upper = _
      rw [← (hS s hs).2]
      cases s <;> simp [scale, CylEndSpec.upperEnd, RtFlowDataSpec.FlowDomain.endSign]
    have hff : X =ᶠ[𝓝 0] fun u => d u / n u :=
      Filter.Eventually.mono (hvOpen.mem_nhds hv) fun u hu => hX u hu
    have hfo : ω =ᶠ[𝓝[≠] 0] fun u => n u / d u := by
      have he := ((hδ 0 hv).continuousAt.eventually_ne hδ0).filter_mono
        (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
      filter_upwards [(Filter.Eventually.filter_mono nhdsWithin_le_nhds (hvOpen.mem_nhds hv : ∀ᶠ u in 𝓝 0, u ∈ V)), self_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ), he] with u hu hu0 hdu
      exact hω u hu (mul_ne_zero (mul_ne_zero hk hu0) hdu)
    simpa only [← hsc] using residue_at_end hη hk hδ0 hsign hsc (hδ 0 hv) rfl hfo hff
  · intro u hu
    have hv := hKV (hCompact hu.1)
    have hd := hReg u hu
    apply local_time_primitive (hωa hv hd)
    filter_upwards [hvOpen.mem_nhds hv, (hden u hv).continuousAt.eventually_ne hd] with w hw hd'
    exact (hPair hw hd').2


private theorem cylinder_form_of_end_displacements {ι : Type*} {l : Filter ι}
    {r : ι → RtCylDataSpec.CylinderReturn} {C : ι → CylinderData}
    {η : ι → ℝ} {mStar : ℝ → ℝ} (H : RtFlowDataSpec.CylinderFlowInput l r C η mStar)
    (Hend : CylEndSpec.InfiniteEndDisplacement l r C) :
    (∀ᶠ i in l, FlowFormAt (.cylinder (C i)) (η i)) ∧
      FlowFormAsymptotics l (fun i => .cylinder (C i)) η := by
  obtain ⟨HB, hl, hu⟩ := cylinderFlowBounds l r C η mStar H
  obtain ⟨B, _, hB⟩ := HB.2.2
  obtain ⟨K, _, hF⟩ := timeFactor_bounds HB
  refine ⟨?_, cylinderTimeFormAsymptotics H⟩
  have hl' := hl.eventually_lt_const (EReal.bot_lt_coe (0 : ℝ))
  have hu' := hu.eventually_const_lt (EReal.coe_lt_top (0 : ℝ))
  have hlo := H.2.1.2.2.1.eventually_lt_const ((bot_lt_top : (⊥ : EReal) < ⊤))
  have hhi := H.2.1.2.2.2.1.eventually_const_lt ((bot_lt_top : (⊥ : EReal) < ⊤))
  filter_upwards [H.1.1, H.2.1.1, H.2.2.1, hl', hu', hlo, hhi, hB, hF, Hend]
    with i hη hOne hTwo hLower hUpper hLo hHi hb hf he
  refine cylinder_form_at (C i) (r i) (η i) (mStar (C i).τ) hη
    ⟨0, ?_⟩ hLo.ne hHi.ne' hTwo.1 hTwo.2.1 hTwo.2.2.2 hOne.2.2.2.2.1 ?_ ?_
  · change (C i).truncatedHeights.lower < ((Complex.im 0 + 0 : ℝ) : EReal) ∧
      ((Complex.im 0 - 0 : ℝ) : EReal) < (C i).truncatedHeights.upper
    simpa using And.intro hLower hUpper
  · intro s hs
    obtain ⟨a, ha, _, hne, hsign⟩ := he s hs
    exact ⟨a, ha, hne, by cases s <;> exact hsign⟩
  · intro z hz
    obtain ⟨hd, hh, hs⟩ := hf z hz
    exact ⟨((hb.2.2.2.1 z hz).1 (mem_closedBall_self (by norm_num))),
      hd, (inverse_factor_estimate hh hs).1⟩

theorem fixedCylinderTimeForm : FormSpec.fixedCylinderTimeForm_type := by
  intro f u r C η mStar H
  exact cylinder_form_of_end_displacements H.2.2.2
    (fixed_infinite_end_displacement f u r η mStar C H.1 H.2.1 H.2.2.2.2)

theorem successiveCylinderTimeForm : FormSpec.successiveCylinderTimeForm_type := by
  intro f outer inner r C η mStar H
  exact cylinder_form_of_end_displacements H.2.2.2
    (successive_infinite_end_displacement f outer inner r η mStar C H.1 H.2.1 H.2.2.2.2)

end YeChenII
