import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Oscillatory.PowerEndpointAsymptotic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Set MeasureTheory Filter Complex
open scoped ContDiff Topology

namespace FourierAN06.Oscillatory

private theorem integrable_rpow_exp {p c : ℝ} (hp : -1 < p) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x ^ p * Real.exp (-(c * x))) (Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_rpow hp zero_lt_one hc

private theorem laplace_differentiable {β : ℝ} (hβ : 0 ≤ β) :
    DifferentiableOn ℂ
      (fun z : ℂ => ∫ x in Ioi (0 : ℝ), ((x ^ β : ℝ) : ℂ) * exp (-z * (x : ℂ)))
      {z : ℂ | 0 < z.re} := by
  intro z hz
  let F (w : ℂ) (x : ℝ) := ((x ^ β : ℝ) : ℂ) * exp (-w * (x : ℂ))
  let D (w : ℂ) (x : ℝ) := ((x ^ β : ℝ) : ℂ) * (exp (-w * (x : ℂ)) * (-(x : ℂ)))
  change 0 < z.re at hz
  have hFn (w : ℂ) : Measurable (F w) := by dsimp [F]; fun_prop
  have hDn (w : ℂ) : Measurable (D w) := by dsimp [D]; fun_prop
  apply DifferentiableAt.differentiableWithinAt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := {w : ℂ | z.re / 2 < w.re}) (F := F) (F' := D)
    (bound := fun x : ℝ => x ^ (β + 1) * Real.exp (-(z.re / 2 * x)))
    ((isOpen_re_gt _).mem_nhds (by change z.re / 2 < z.re; linarith))
    (.of_forall fun w => (hFn w).aestronglyMeasurable) ?_
    (hDn z).aestronglyMeasurable ?_
    (integrable_rpow_exp (by linarith) (by positivity)) ?_).2.differentiableAt
  · refine (integrable_rpow_exp (by linarith : -1 < β) hz).mono' (hFn z).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    simp [F, norm_exp, mul_re, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with x hx
    intro w hw
    have hx0 : 0 < x := hx
    change z.re / 2 < w.re at hw
    simp only [D, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg
      (Real.rpow_nonneg hx0.le _), norm_exp, neg_mul, neg_re, mul_re, ofReal_re,
      ofReal_im, mul_zero, sub_zero, norm_neg, abs_of_pos hx0]
    rw [Real.rpow_add hx0, Real.rpow_one]
    calc
      _ = x ^ β * x * Real.exp (-(w.re * x)) := by ring
      _ ≤ _ := by gcongr
  · refine .of_forall fun x w _ => ?_
    have h : HasDerivAt (fun w : ℂ => -w * (x : ℂ)) (-(x : ℂ)) w := by
      simpa using (hasDerivAt_id w).neg.mul_const (x : ℂ)
    exact h.cexp.const_mul _

theorem powerEndpoint_laplace : PowerEndpointSpec.laplace := by
  intro β z hβ hz
  let F (w : ℂ) := ∫ u in Ioi (0 : ℝ), ((u ^ β : ℝ) : ℂ) * exp (-w * (u : ℂ))
  let G (w : ℂ) := (Real.Gamma (β + 1) : ℂ) * w ^ ((-β - 1 : ℝ) : ℂ)
  let U := {w : ℂ | 0 < w.re}
  have hU : IsOpen U := isOpen_re_gt 0
  have hG : DifferentiableOn ℂ G U := by
    apply DifferentiableOn.const_mul
    exact differentiableOn_id.cpow_const fun w hw => Complex.mem_slitPlane_iff.mpr (Or.inl hw)
  have hpre : IsPreconnected U := by
    have hconv : Convex ℝ U := (convex_Ioi 0).linear_preimage reCLM.toLinearMap
    exact hconv.isPreconnected
  have hreal (r : ℝ) (hr : 0 < r) : F (r : ℂ) = G (r : ℂ) := by
    dsimp [F, G]
    simp only [← ofReal_neg, ← ofReal_mul, ← ofReal_exp, neg_mul]
    rw [integral_complex_ofReal (f := fun u : ℝ => u ^ β * Real.exp (-(r * u)))
      (μ := volume.restrict (Ioi (0 : ℝ)))]
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := β + 1) (by linarith) hr
    rw [add_sub_cancel_right] at h
    rw [h, ← ofReal_cpow hr.le, one_div, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le,
      mul_comm]
    rw [show -(β + 1) = -β - 1 by ring, ofReal_mul]
  have hf : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
      simpa using hr.ne'
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), F w = G w := by
    apply hf.frequently
    exact (Filter.Eventually.frequently (by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
      exact hreal r (by linarith)))
  exact ((laplace_differentiable hβ).analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq
    (hG.analyticOnNhd hU) hpre (show (1 : ℂ) ∈ U by simp [U]) hfreq hz


private def HasPowerBounds (γ : ℝ) (f : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ f (Ioi 0) ∧
    ∀ (n : ℕ) (s : ℝ), s ≤ γ - n →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ‖iteratedDeriv n f x‖ ≤ C * x ^ s

private theorem HasPowerBounds.bound {γ : ℝ} {f : ℝ → ℂ}
    (h : HasPowerBounds γ f) {s : ℝ} (hs : s ≤ γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ‖f x‖ ≤ C * x ^ s := by
  simpa using h.2 0 s (by simpa using hs)

private theorem HasPowerBounds.deriv {γ : ℝ} {f : ℝ → ℂ}
    (h : HasPowerBounds γ f) : HasPowerBounds (γ - 1) (deriv f) := by
  refine ⟨((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp h.1).2, ?_⟩
  intro n s hs
  rw [← iteratedDeriv_succ']
  exact h.2 (n + 1) s (by push_cast; linarith)

private noncomputable def phase (R x : ℝ) : ℂ := exp (-(R : ℂ) * I * (x : ℂ))

private theorem powerEndpointIntegral_eq (β : ℝ) (b : ℝ → ℂ) (R : ℝ) :
    powerEndpointIntegral β b R =
      ∫ x in Ioi (0 : ℝ), phase R x * (((x ^ β : ℝ) : ℂ) * b x) := by
  unfold powerEndpointIntegral
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ _ => mul_assoc _ _ _)

private theorem norm_phase (R x : ℝ) : ‖phase R x‖ = 1 := by
  simp [phase, norm_exp, mul_re, mul_im]

private theorem continuous_phase (R : ℝ) : Continuous (phase R) := by
  unfold phase
  fun_prop

private theorem phase_hasDerivAt (R x : ℝ) :
    HasDerivAt (phase R) (-(R : ℂ) * I * phase R x) x := by
  have h : HasDerivAt (fun z : ℂ => (-(R : ℂ) * I) * z) (-(R : ℂ) * I) (x : ℂ) :=
    hasDerivAt_const_mul _
  unfold phase
  rw [mul_comm (-(R : ℂ) * I)]
  exact h.cexp.comp_ofReal

private theorem integrable_phase_of_bound {f : ℝ → ℂ} {S : Set ℝ} {R C s : ℝ}
    (hf : ContinuousOn f S) (hS : MeasurableSet S) (hpos : S ⊆ Ioi 0)
    (h : ∀ x : ℝ, 0 < x → ‖f x‖ ≤ C * x ^ s)
    (hint : IntegrableOn (fun x : ℝ => x ^ s) S) :
    IntegrableOn (fun x => phase R x * f x) S := by
  apply (hint.const_mul C).mono'
    (((continuous_phase R).continuousOn.mul hf).aestronglyMeasurable hS)
  filter_upwards [ae_restrict_mem (μ := volume) hS] with x hx
  simpa [norm_mul, norm_phase] using h x (hpos hx)

private theorem norm_integral_phase_le {f : ℝ → ℂ} {S : Set ℝ} {R C s : ℝ}
    (hf : ContinuousOn f S) (hS : MeasurableSet S) (hpos : S ⊆ Ioi 0)
    (h : ∀ x : ℝ, 0 < x → ‖f x‖ ≤ C * x ^ s)
    (hint : IntegrableOn (fun x : ℝ => x ^ s) S) :
    ‖∫ x in S, phase R x * f x‖ ≤ C * ∫ x in S, x ^ s := by
  have hi := integrable_phase_of_bound (R := R) hf hS hpos h hint
  calc
    _ ≤ ∫ x in S, ‖phase R x * f x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in S, C * x ^ s := by
      refine setIntegral_mono_on hi.norm (hint.const_mul C) hS (fun x hx => ?_)
      simpa [norm_mul, norm_phase] using h x (hpos hx)
    _ = _ := integral_const_mul _ _

private theorem HasPowerBounds.integrable_tail {γ a : ℝ} {f : ℝ → ℂ}
    (h : HasPowerBounds γ f) (ha : 0 < a) (R : ℝ) :
    IntegrableOn (fun x => phase R x * f x) (Ioi a) := by
  let s := min (-2) γ
  obtain ⟨C, _, hC⟩ := h.bound (min_le_right (-2) γ)
  have hs : s < -1 := (min_le_left (-2) γ).trans_lt (by norm_num)
  exact integrable_phase_of_bound (h.1.continuousOn.mono (Ioi_subset_Ioi ha.le))
    measurableSet_Ioi (Ioi_subset_Ioi ha.le) hC (integrableOn_Ioi_rpow_of_lt hs ha)

private theorem integrate_phase_by_parts {γ a R : ℝ} {f : ℝ → ℂ}
    (h : HasPowerBounds γ f) (ha : 0 < a) (hR : 0 < R) :
    ‖∫ x in Ioi a, phase R x * f x‖ ≤ R⁻¹ *
      (‖f a‖ + ‖∫ x in Ioi a, phase R x * deriv f x‖) := by
  let c := -(R : ℂ) * I
  have hnorm : ‖c‖ = R := by simp [c, abs_of_pos hR]
  have hD (x : ℝ) (hx : x ∈ Ioi a) : HasDerivAt f (deriv f x) x :=
    ((h.1.differentiableOn (by simp) x (ha.trans hx)).differentiableAt
      (isOpen_Ioi.mem_nhds (ha.trans hx))).hasDerivAt
  have hcont : ContinuousAt (fun x => f x * phase R x) a :=
    ((h.1.continuousOn a ha).continuousAt (isOpen_Ioi.mem_nhds ha)).mul
      (continuous_phase R).continuousAt
  have hlim : Tendsto (f * phase R) atTop (𝓝 (0 : ℂ)) := by
    let s := min (-2) γ
    obtain ⟨C, _, hC⟩ := h.bound (min_le_right (-2) γ)
    have hs : s < 0 := (min_le_left (-2) γ).trans_lt (by norm_num)
    apply squeeze_zero_norm' (a := fun x : ℝ => C * x ^ s)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simpa [Pi.mul_apply, norm_mul, norm_phase] using hC x hx
    · simpa using (tendsto_rpow_neg_atTop (y := -s) (by linarith)).const_mul C
  have hi : IntegrableOn (f * (fun x => c * phase R x)) (Ioi a) := by
    have heq : f * (fun x => c * phase R x) = fun x => c * (phase R x * f x) := by
      funext x
      simp only [Pi.mul_apply]
      ring
    rw [heq]
    exact (h.integrable_tail ha R).const_mul c
  have hdi : IntegrableOn (deriv f * phase R) (Ioi a) := by
    simpa [Pi.mul_def, mul_comm] using h.deriv.integrable_tail ha R
  have heq := integral_Ioi_mul_deriv_eq_deriv_mul hD (fun x _ => phase_hasDerivAt R x)
    hi hdi (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlim
  have heq' : c * (∫ x in Ioi a, phase R x * f x) =
      -(f a * phase R a) - ∫ x in Ioi a, phase R x * deriv f x := by
    rw [← integral_const_mul]
    convert heq using 1
    · congr 1
      funext x
      change c * (phase R x * f x) = f x * (c * phase R x)
      ring
    · simp only [zero_sub]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioi (fun _ _ => mul_comm _ _)
  have hnormeq := congrArg norm heq'
  rw [norm_mul, hnorm] at hnormeq
  rw [← div_eq_inv_mul, le_div_iff₀ hR, mul_comm _ R, hnormeq]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_neg, norm_mul, norm_phase, mul_one])

/-- The boundary term and differentiated tail have the same scaling at the split point. -/
private theorem decay_tail (N : ℕ) {γ : ℝ} {f : ℝ → ℂ}
    (h : HasPowerBounds γ f) (hN : γ + 1 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ‖∫ x in Ioi R⁻¹, phase R x * f x‖ ≤ C * R ^ (-γ - 1) := by
  induction N generalizing γ f with
  | zero =>
    have hγ : γ < -1 := by push_cast at hN; linarith
    obtain ⟨B, hB, hb⟩ := h.bound (s := γ) le_rfl
    refine ⟨B / (-(γ + 1)), div_nonneg hB (by linarith), fun R hR => ?_⟩
    have ha : 0 < R⁻¹ := inv_pos.mpr hR
    calc
      _ ≤ B * ∫ x in Ioi R⁻¹, x ^ γ :=
        norm_integral_phase_le (h.1.continuousOn.mono (Ioi_subset_Ioi ha.le))
          measurableSet_Ioi (Ioi_subset_Ioi ha.le) hb (integrableOn_Ioi_rpow_of_lt hγ ha)
      _ = _ := by
        rw [integral_Ioi_rpow_of_lt hγ ha, Real.inv_rpow hR.le, ← Real.rpow_neg hR.le]
        rw [show -(γ + 1) = -γ - 1 by ring]
        rw [show -γ - 1 = -(γ + 1) by ring, div_neg, neg_div]
        ring
  | succ N ih =>
    obtain ⟨A, hA, ha⟩ := ih h.deriv (by push_cast at hN; linarith)
    obtain ⟨B, hB, hb⟩ := h.bound (s := γ) le_rfl
    refine ⟨B + A, by positivity, fun R hR => ?_⟩
    calc
      _ ≤ R⁻¹ * (‖f R⁻¹‖ + ‖∫ x in Ioi R⁻¹, phase R x * deriv f x‖) :=
        integrate_phase_by_parts h (inv_pos.mpr hR) hR
      _ ≤ R⁻¹ * (B * R⁻¹ ^ γ + A * R ^ (-(γ - 1) - 1)) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (hb _ (inv_pos.mpr hR)) (ha R hR))
          (inv_nonneg.mpr hR.le)
      _ = _ := by
        rw [show -(γ - 1) - 1 = -γ by ring, Real.inv_rpow hR.le, ← Real.rpow_neg hR.le,
          ← add_mul, mul_comm R⁻¹, mul_assoc, ← Real.rpow_neg_one R, ← Real.rpow_add hR, sub_eq_add_neg]

private theorem integrable_rpow_Ioc {a s : ℝ} (ha : 0 ≤ a) (hs : -1 < s) :
    IntegrableOn (fun x : ℝ => x ^ s) (Ioc 0 a) := by
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) hs
  rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le ha] at hi

private theorem HasPowerBounds.integrable {γ : ℝ} {f : ℝ → ℂ}
    (h : HasPowerBounds γ f) (hγ : -1 < γ) (R : ℝ) :
    IntegrableOn (fun x => phase R x * f x) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) zero_le_one]
  obtain ⟨B, _, hb⟩ := h.bound le_rfl
  have hs : Ioc (0 : ℝ) 1 ⊆ Ioi 0 := fun _ hx => hx.1
  exact (integrable_phase_of_bound (h.1.continuousOn.mono hs) measurableSet_Ioc hs hb
    (integrable_rpow_Ioc zero_le_one hγ)).union (h.integrable_tail zero_lt_one R)

private theorem decay_of_power_bounds {γ : ℝ} {f : ℝ → ℂ}
    (h : HasPowerBounds γ f) (hγ : -1 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ‖∫ x in Ioi (0 : ℝ), phase R x * f x‖ ≤ C * R ^ (-γ - 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (γ + 1)
  obtain ⟨A, hA, htail⟩ := decay_tail N h hN
  obtain ⟨B, hB, hb⟩ := h.bound le_rfl
  have hγ' : 0 < γ + 1 := by linarith
  refine ⟨B / (γ + 1) + A, by positivity, fun R hR => ?_⟩
  let a := R⁻¹
  have ha : 0 < a := inv_pos.mpr hR
  have hs : Ioc (0 : ℝ) a ⊆ Ioi 0 := fun _ hx => hx.1
  have hi := h.integrable hγ R
  have hshort :
      ‖∫ x in Ioc 0 a, phase R x * f x‖ ≤ (B / (γ + 1)) * R ^ (-γ - 1) := by
    calc
      _ ≤ B * ∫ x in Ioc 0 a, x ^ γ :=
        norm_integral_phase_le (h.1.continuousOn.mono hs) measurableSet_Ioc hs hb
          (integrable_rpow_Ioc ha.le hγ)
      _ = _ := by
        rw [← intervalIntegral.integral_of_le ha.le, integral_rpow (Or.inl hγ),
          Real.zero_rpow hγ'.ne', sub_zero]
        dsimp [a]
        rw [Real.inv_rpow hR.le, ← Real.rpow_neg hR.le, show -(γ + 1) = -γ - 1 by ring]
        ring
  have hsplit :
      (∫ x in Ioi (0 : ℝ), phase R x * f x) =
        (∫ x in Ioc 0 a, phase R x * f x) + ∫ x in Ioi a, phase R x * f x := by
    rw [← Ioc_union_Ioi_eq_Ioi ha.le]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hi.mono_set hs)
      (hi.mono_set (Ioi_subset_Ioi ha.le))
  rw [hsplit, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hshort (htail R hR))

private theorem contDiffOn_realPower (β : ℝ) :
    ContDiffOn ℝ ∞ (fun x : ℝ => ((x ^ β : ℝ) : ℂ)) (Ioi 0) := by
  intro x hx
  have hx' : 0 < x := hx
  have hd : ContDiffAt ℝ ∞ (fun y : ℝ => y ^ β) x :=
    contDiffAt_id.rpow_const_of_ne hx'.ne'
  exact (ofRealCLM.contDiff.contDiffAt.comp x hd).contDiffWithinAt

private theorem iteratedDeriv_realPower (β : ℝ) (n : ℕ) :
    ∃ a : ℂ, ∀ x : ℝ, 0 < x →
      iteratedDeriv n (fun y : ℝ => ((y ^ β : ℝ) : ℂ)) x =
        a * ((x ^ (β - n) : ℝ) : ℂ) := by
  induction n with
  | zero => exact ⟨1, fun x _ => by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a * ((β - n : ℝ) : ℂ), fun x hx => ?_⟩
    have heq : (iteratedDeriv n (fun y : ℝ => ((y ^ β : ℝ) : ℂ))) =ᶠ[𝓝 x]
        (fun y : ℝ => a * ((y ^ (β - n) : ℝ) : ℂ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact ha y hy
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hd := ((Real.hasDerivAt_rpow_const (p := β - n) (Or.inl hx.ne')).ofReal_comp).const_mul a
    rw [hd.deriv, ofReal_mul, mul_assoc, Nat.cast_succ]
    congr 4
    ring

private theorem HasPowerBounds.realPower_mul {f : ℝ → ℂ} {e : ℝ}
    (hf : HasPowerBounds e f) (β : ℝ) :
    HasPowerBounds (β + e) (fun x => ((x ^ β : ℝ) : ℂ) * f x) := by
  refine ⟨(contDiffOn_realPower β).mul hf.1, ?_⟩
  intro n s hs
  choose a ha using iteratedDeriv_realPower β
  choose C hC hCbound using fun i : Fin (n + 1) =>
    hf.2 (n - (i : ℕ)) (s - (β - (i : ℕ))) (by
      rw [Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
      linarith)
  let K (i : Fin (n + 1)) := (n.choose (i : ℕ) : ℝ) * ‖a i‖ * C i
  refine ⟨∑ i : Fin (n + 1), K i, Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (hC i), ?_⟩
  intro x hx
  have hxmem : x ∈ Ioi (0 : ℝ) := hx
  have hnh := isOpen_Ioi.mem_nhds hxmem
  have hp := ((contDiffOn_realPower β) x hxmem).contDiffAt hnh
  have hfx := (hf.1 x hxmem).contDiffAt hnh
  rw [iteratedDeriv_fun_mul (hp.of_le (by simp)) (hfx.of_le (by simp)), ← Fin.sum_univ_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ha i x hx]
  simp only [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx.le _), K]
  calc
    _ ≤ (n.choose (i : ℕ) : ℝ) * ‖a i‖ * x ^ (β - (i : ℕ)) *
        (C i * x ^ (s - (β - (i : ℕ)))) := by
      rw [mul_assoc (n.choose (i : ℕ) : ℝ) ‖a i‖ _]
      exact mul_le_mul_of_nonneg_left (hCbound i x hx)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (norm_nonneg (a i)) (Real.rpow_nonneg hx.le _)))
    _ = _ := by
      rw [show (n.choose (i : ℕ) : ℝ) * ‖a i‖ * x ^ (β - (i : ℕ)) *
          (C i * x ^ (s - (β - (i : ℕ)))) =
          (n.choose (i : ℕ) : ℝ) * ‖a i‖ * C i *
          (x ^ (β - (i : ℕ)) * x ^ (s - (β - (i : ℕ)))) by ring,
        ← Real.rpow_add hx, add_sub_cancel]

/-- Smooth on the closed half-line, with derivatives decreasing faster than every power at infinity. -/
private def RapidAmplitude (b : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ b (Ici 0) ∧
    ∀ (n : ℕ) (s : ℝ), s ≤ 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ‖iteratedDeriv n b x‖ ≤ C * x ^ s

private theorem IsEndpointAmplitude.rapid {b : ℝ → ℂ} (hb : IsEndpointAmplitude b) :
    RapidAmplitude b := by
  obtain ⟨hd, L, hL⟩ := hb
  refine ⟨hd, fun n s hs => ?_⟩
  let M := max 1 L
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hc := hd.continuousOn_iteratedDerivWithin (n := ∞) (m := n) (by simp)
    (uniqueDiffOn_Ici 0)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.mono (show Icc (0 : ℝ) M ⊆ Ici 0 from fun _ hx => hx.1))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hM.le⟩)
  have hr : 0 < M ^ s := Real.rpow_pos_of_pos hM _
  refine ⟨B / M ^ s, div_nonneg hB0 hr.le, fun x hx => ?_⟩
  by_cases hxM : x ≤ M
  · have hd' := (hd x hx.le).contDiffAt (Ici_mem_nhds hx)
    have he := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      (hd'.of_le (by simp)) hx.le (n := n)
    calc
      _ ≤ B := he ▸ hB x ⟨hx.le, hxM⟩
      _ = B / M ^ s * M ^ s := by rw [div_mul_cancel₀ _ hr.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxM hs)
        (div_nonneg hB0 hr.le)
  · have he : EqOn b (fun _ => 0) (Ioi L) := fun x hx => hL x hx
    rw [he.iteratedDeriv_of_isOpen isOpen_Ioi n ((le_max_right _ _).trans_lt (lt_of_not_ge hxM))]
    simpa [iteratedDeriv_const] using
      mul_nonneg (div_nonneg hB0 hr.le) (Real.rpow_nonneg hx.le s)

private theorem RapidAmplitude.sub {b c : ℝ → ℂ} (hb : RapidAmplitude b)
    (hc : RapidAmplitude c) : RapidAmplitude (fun x => b x - c x) := by
  refine ⟨hb.1.sub hc.1, fun n s hs => ?_⟩
  obtain ⟨B, hB, hb'⟩ := hb.2 n s hs
  obtain ⟨C, hC, hc'⟩ := hc.2 n s hs
  refine ⟨B + C, add_nonneg hB hC, fun x hx => ?_⟩
  have hbn := (hb.1 x hx.le).contDiffAt (Ici_mem_nhds hx)
  have hcn := (hc.1 x hx.le).contDiffAt (Ici_mem_nhds hx)
  rw [iteratedDeriv_fun_sub (hbn.of_le (by simp)) (hcn.of_le (by simp)), add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb' x hx) (hc' x hx))

private theorem RapidAmplitude.powerBounds {b : ℝ → ℂ} (hb : RapidAmplitude b) :
    HasPowerBounds 0 b :=
  ⟨hb.1.mono Ioi_subset_Ici_self, fun n s hs => hb.2 n s (by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith)⟩

private theorem RapidAmplitude.powerBounds_of_zero {b : ℝ → ℂ} (hb : RapidAmplitude b)
    (hb0 : b 0 = 0) : HasPowerBounds 1 b := by
  refine ⟨hb.1.mono Ioi_subset_Ici_self, fun n s hs => ?_⟩
  by_cases hs0 : s ≤ 0
  · exact hb.2 n s hs0
  have hn : n = 0 := by
    by_contra hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    linarith
  subst n
  simp only [Nat.cast_zero, sub_zero] at hs
  obtain ⟨B, hB, hbound⟩ := hb.2 0 0 le_rfl
  have hcont := ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hb.1).2.continuousOn
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.mono (show Icc (0 : ℝ) 1 ⊆ Ici 0 from fun _ hx => hx.1))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨B + D, add_nonneg hB hD0, fun x hx => ?_⟩
  simp only [iteratedDeriv_zero]
  by_cases hx1 : x ≤ 1
  · have hd := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := b) (f' := derivWithin b (Ici 0))
      (fun y hy => ((hb.1.differentiableOn (by simp) y hy.1).hasDerivWithinAt).mono
        (fun _ hz => hz.1)) hD (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
      (show x ∈ Icc 0 1 from ⟨hx.le, hx1⟩)
    simp only [hb0, sub_zero, Real.norm_eq_abs, abs_of_pos hx] at hd
    have hpow : x ≤ x ^ s := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hx hx1 hs
    exact hd.trans ((mul_le_mul_of_nonneg_left hpow hD0).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx.le _)))
  · have hpow : 1 ≤ x ^ s := Real.one_le_rpow (le_of_not_ge hx1) (le_of_not_ge hs0)
    have hb' : ‖b x‖ ≤ B := by simpa using hbound x hx
    exact hb'.trans <| calc
      B = B * 1 := (mul_one _).symm
      _ ≤ B * x ^ s := mul_le_mul_of_nonneg_left hpow hB
      _ ≤ (B + D) * x ^ s := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx.le _)

private theorem exp_neg_bound {s : ℝ} (hs : s ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → Real.exp (-x) ≤ C * x ^ s := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-s)
  have hfact : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine ⟨(n.factorial : ℝ) + 1, by positivity, fun x hx => ?_⟩
  by_cases hx1 : x ≤ 1
  · have hp := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx1 hs
    have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)
    exact he.trans <| (le_add_of_nonneg_left hfact.le).trans <|
      le_mul_of_one_le_right (by positivity) hp
  · have hp := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx1) hn.le
    rw [Real.rpow_natCast] at hp
    have he := (div_le_iff₀ hfact).mp (Real.pow_div_factorial_le_exp (x := x) hx.le n)
    have hp' : 0 < x ^ (-s) := Real.rpow_pos_of_pos hx _
    rw [Real.exp_neg, show x ^ s = (x ^ (-s))⁻¹ by rw [← Real.rpow_neg hx.le, neg_neg],
      ← div_eq_mul_inv, le_div_iff₀ hp', inv_mul_le_iff₀ (Real.exp_pos x)]
    exact (hp.trans he).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right zero_le_one) (Real.exp_pos x).le)

private noncomputable def model (c : ℂ) (x : ℝ) : ℂ := c * (Real.exp (-x) : ℂ)

private theorem model_deriv (c : ℂ) :
    deriv (model c) = model (-c) := by
  funext x
  have hd : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * -1) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  have he : deriv (model c) x = c * ((Real.exp (-x) * -1 : ℝ) : ℂ) :=
    (hd.ofReal_comp.const_mul c).deriv
  rw [he, model]
  push_cast
  ring

private theorem model_iteratedDeriv (c : ℂ) (n : ℕ) :
    iteratedDeriv n (model c) = model ((-1) ^ n * c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, model_deriv, pow_succ]
    congr 1
    ring

private theorem model_rapid (c : ℂ) : RapidAmplitude (model c) := by
  have hd : ContDiff ℝ ∞ (model c) := by
    have he : ContDiff ℝ ∞ (fun x : ℝ => (Real.exp (-x) : ℂ)) :=
      ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_id.neg)
    exact contDiff_const.mul he
  refine ⟨hd.contDiffOn, fun n s hs => ?_⟩
  obtain ⟨A, hA, hAb⟩ := exp_neg_bound hs
  refine ⟨‖c‖ * A, by positivity, fun x hx => ?_⟩
  rw [model_iteratedDeriv]
  simp only [model, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hAb x hx) (norm_nonneg _)

theorem powerEndpoint_decay : PowerEndpointSpec.decay := by
  intro γ b hγ hb
  let f (x : ℝ) := ((x ^ γ : ℝ) : ℂ) * b x
  have hf : HasPowerBounds γ f := by
    simpa [f] using hb.rapid.powerBounds.realPower_mul γ
  have hg : -1 < γ := by linarith
  obtain ⟨A, hA, hdecay⟩ := decay_of_power_bounds hf hg
  let B := ∫ x in Ioi (0 : ℝ), ‖phase 0 x * f x‖
  have hB : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  refine ⟨(A+B) * 2 ^ (γ + 1), by positivity, fun R hR => ?_⟩
  rw [powerEndpointIntegral_eq]
  change ‖∫ x in Ioi (0 : ℝ), phase R x * f x‖ ≤ _
  by_cases hR1 : 1 ≤ R
  · have hRp : 0 < R := zero_lt_one.trans_le hR1
    have hpow : R ^ (-γ - 1) ≤ 2 ^ (γ + 1) * (1 + R) ^ (-γ - 1) := by
      have h := Real.rpow_le_rpow_of_nonpos (show 0 < 1 + R by positivity)
        (show 1 + R ≤ 2 * R by linarith) (show -γ - 1 ≤ 0 by linarith)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR,
        show -γ - 1 = -(γ + 1) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h
      rw [← div_eq_inv_mul, div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _),
        mul_comm] at h
      simpa only [show -(γ + 1) = -γ - 1 by ring] using h
    exact (hdecay R hRp).trans <| (mul_le_mul_of_nonneg_left hpow hA).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hpow := Real.rpow_le_rpow_of_nonpos (show 0 < 1 + R by positivity)
      (show 1 + R ≤ 2 by linarith) (show -γ - 1 ≤ 0 by linarith)
    have hpow' : 1 ≤ 2 ^ (γ + 1) * (1 + R) ^ (-γ - 1) := by
      rw [show -γ - 1 = -(γ + 1) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        inv_eq_one_div] at hpow
      have h := (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (γ + 1))).mp hpow
      simpa only [show -(γ + 1) = -γ - 1 by ring, mul_comm] using h
    have hb' : ‖∫ x in Ioi (0 : ℝ), phase R x * f x‖ ≤ B := by
      simpa [B, norm_mul, norm_phase] using
        (norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0 : ℝ))) (fun x => phase R x * f x))
    apply hb'.trans
    rw [mul_assoc]
    exact (le_add_of_nonneg_left hA).trans (le_mul_of_one_le_right (by positivity) hpow')


private theorem norm_real_cpow {z : ℂ} (hz : z ≠ 0) (s : ℝ) :
    ‖z ^ (s : ℂ)‖ = ‖z‖ ^ s := by
  rw [cpow_def_of_ne_zero hz, norm_exp, Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
  simp [mul_re, log_re]

private theorem cpow_add_real_error {s : ℝ} (hs : s ≤ 0) (x : ℝ) :
    ‖(I + (x : ℂ)) ^ (s : ℂ) - I ^ (s : ℂ)‖ ≤ |s| * |x| := by
  let f (y : ℝ) := (I + (y : ℂ)) ^ (s : ℂ)
  have hD (y : ℝ) : HasDerivAt f ((s : ℂ) * (I + (y : ℂ)) ^ ((s : ℂ) - 1)) y := by
    have h : HasDerivAt (fun z : ℂ => I + z) 1 (y : ℂ) := (hasDerivAt_id _).const_add I
    have hslit : I + (y : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simp))
    simpa only [f, mul_one] using (h.cpow_const (c := (s : ℂ)) hslit).comp_ofReal
  have hbound (y : ℝ) : ‖deriv f y‖ ≤ |s| := by
    have hnorm : 1 ≤ ‖I + (y : ℂ)‖ := by simpa using im_le_norm (I + (y : ℂ))
    have hn : I + (y : ℂ) ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hnorm
      norm_num at hnorm
    rw [(hD y).deriv, norm_mul, norm_real, Real.norm_eq_abs, ← ofReal_one, ← ofReal_sub,
      norm_real_cpow hn]
    have hp := Real.rpow_le_one_of_one_le_of_nonpos hnorm (show s - 1 ≤ 0 by linarith)
    simpa using mul_le_mul_of_nonneg_left hp (abs_nonneg s)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y (_ : y ∈ (univ : Set ℝ)) => (hD y).differentiableAt)
    (fun y _ => hbound y) convex_univ (mem_univ (0 : ℝ)) (mem_univ x)
  simpa [f, Real.norm_eq_abs] using h

private theorem cpow_scale {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : z ≠ 0) (s : ℝ) :
    ((R : ℂ) * z) ^ (s : ℂ) = ((R ^ s : ℝ) : ℂ) * z ^ (s : ℂ) := by
  have hR0 := ofReal_ne_zero.mpr hR.ne'
  rw [ofReal_cpow hR.le, cpow_def_of_ne_zero (mul_ne_zero hR0 hz), log_ofReal_mul hR hz,
    ofReal_log hR.le, add_mul, exp_add, ← cpow_def_of_ne_zero hR0, ← cpow_def_of_ne_zero hz]

private theorem model_power_error {β R : ℝ} (hβ : 0 ≤ β) (hR : 0 < R) :
    ‖(1 + (R : ℂ) * I) ^ ((-β - 1 : ℝ) : ℂ) -
      exp (-((Real.pi * (β + 1) / 2 : ℝ) : ℂ) * I) * ((R ^ (-β - 1) : ℝ) : ℂ)‖ ≤
      (β + 1) * R ^ (-β - 2) := by
  let s : ℝ := -β - 1
  change ‖(1 + (R : ℂ) * I) ^ (s : ℂ) -
    exp (-((Real.pi * (β + 1) / 2 : ℝ) : ℂ) * I) * ((R ^ s : ℝ) : ℂ)‖ ≤ _
  have hs : s ≤ 0 := by dsimp [s]; linarith
  have hz : I + ((R⁻¹ : ℝ) : ℂ) ≠ 0 := by
    intro hz
    have h := congrArg Complex.im hz
    simp at h
  have he : (1 + (R : ℂ) * I) = (R : ℂ) * (I + ((R⁻¹ : ℝ) : ℂ)) := by
    rw [ofReal_inv, mul_add, mul_inv_cancel₀ (ofReal_ne_zero.mpr hR.ne'), add_comm]
  have hI : I ^ (s : ℂ) = exp (-((Real.pi * (β + 1) / 2 : ℝ) : ℂ) * I) := by
    rw [cpow_def_of_ne_zero I_ne_zero, log_I]
    congr 1
    dsimp [s]
    push_cast
    ring
  rw [he, cpow_scale hR hz, ← hI, mul_comm (I ^ (s : ℂ)), ← mul_sub, norm_mul, norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hR.le _)]
  calc
    _ ≤ R ^ s * (|s| * |R⁻¹|) :=
      mul_le_mul_of_nonneg_left (cpow_add_real_error hs R⁻¹) (Real.rpow_nonneg hR.le _)
    _ = _ := by
      rw [abs_of_nonpos hs, abs_of_pos (inv_pos.mpr hR), mul_left_comm, ← Real.rpow_neg_one R,
        ← Real.rpow_add hR]
      dsimp [s]
      rw [show -(-β - 1) = β + 1 by ring, show -β - 1 + -1 = -β - 2 by ring]

private theorem integrate_model {β : ℝ} (hβ : 0 ≤ β) (c : ℂ) (R : ℝ) :
    powerEndpointIntegral β (model c) R =
      c * (Real.Gamma (β + 1) : ℂ) * (1 + (R : ℂ) * I) ^ ((-β - 1 : ℝ) : ℂ) := by
  let z := 1 + (R : ℂ) * I
  have hz : 0 < z.re := by simp [z, mul_re]
  rw [powerEndpointIntegral_eq, mul_assoc, ← powerEndpoint_laplace β z hβ hz, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  simp only [model, phase, ofReal_exp, ofReal_neg]
  calc
    _ = c * ((x ^ β : ℝ) : ℂ) * (exp (-(R : ℂ) * I * (x : ℂ)) * exp (-(x : ℂ))) := by ring
    _ = _ := by
      rw [← exp_add]
      have he : -(R : ℂ) * I * (x : ℂ) + -(x : ℂ) = -z * (x : ℂ) := by
        dsimp [z]
        ring
      rw [he, mul_assoc]

theorem powerEndpoint_asymptotic : PowerEndpointSpec.asymptotic := by
  intro β b hβ hb
  let f (x : ℝ) := ((x ^ β : ℝ) : ℂ) * (b x - model (b 0) x)
  have hr := hb.rapid.sub (model_rapid (b 0))
  have hr0 : b 0 - model (b 0) 0 = 0 := by simp [model]
  have hf : HasPowerBounds (β + 1) f := (hr.powerBounds_of_zero hr0).realPower_mul β
  obtain ⟨A, hA, ha⟩ := decay_of_power_bounds hf (by linarith)
  let c := b 0 * (Real.Gamma (β + 1) : ℂ)
  have hmodel : HasPowerBounds β (fun x => ((x ^ β : ℝ) : ℂ) * model (b 0) x) := by
    simpa using (model_rapid (b 0)).powerBounds.realPower_mul β
  refine ⟨A + ‖c‖ * (β + 1), by positivity, fun R hR => ?_⟩
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hi := hf.integrable (by linarith) R
  have him := hmodel.integrable (by linarith) R
  have hsplit : powerEndpointIntegral β b R =
      (∫ x in Ioi (0 : ℝ), phase R x * f x) + powerEndpointIntegral β (model (b 0)) R := by
    rw [powerEndpointIntegral_eq, powerEndpointIntegral_eq, ← integral_add hi him]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    dsimp [f, phase]
    ring
  have hrem := ha R hRp
  rw [show -(β + 1) - 1 = -β - 2 by ring] at hrem
  rw [hsplit, integrate_model hβ, add_mul]
  change ‖(∫ x in Ioi (0 : ℝ), phase R x * f x) +
    c * (1 + (R : ℂ) * I) ^ ((-β - 1 : ℝ) : ℂ) -
    c * exp (-((Real.pi * (β + 1) / 2 : ℝ) : ℂ) * I) * ((R ^ (-β - 1) : ℝ) : ℂ)‖ ≤ _
  rw [mul_assoc c (exp _) _, add_sub_assoc, ← mul_sub]
  refine (norm_add_le _ _).trans (add_le_add hrem ?_)
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (model_power_error hβ hRp) (norm_nonneg _)

end FourierAN06.Oscillatory
