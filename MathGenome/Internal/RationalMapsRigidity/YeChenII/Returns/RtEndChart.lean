import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtEndChart
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.CauchyIntegral

open Set Filter Complex
open scoped Topology

noncomputable section

namespace YeChenII

open RtEndChartSpec

private theorem isOpen_strip (upper : Bool) (a : ℝ) (b : Option ℝ) :
    IsOpen (strip upper a b) := by
  have hc : Continuous (height upper) := by
    cases upper
    · exact continuous_im.neg
    · exact continuous_im
  cases b with
  | none =>
    simpa [strip] using isOpen_lt continuous_const hc
  | some b =>
    have he : strip upper a (some b) = {z | a < height upper z} ∩ {z | height upper z < b} := by
      ext z
      simp [strip]
    rw [he]
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

private theorem scale_ne_zero (upper : Bool) : scale upper ≠ 0 := by
  cases upper <;> simp [scale]

private theorem chart_derivative (upper : Bool) (z : ℂ) :
    HasStrictDerivAt (chart upper) (chart upper z * scale upper) z := by
  simpa only [chart, id_eq, mul_one] using!
    (((hasStrictDerivAt_id z).const_mul (scale upper)).cexp)

private theorem chart_ne_zero (upper : Bool) (z : ℂ) : chart upper z ≠ 0 :=
  exp_ne_zero _

private theorem norm_chart (upper : Bool) (z : ℂ) :
    ‖chart upper z‖ = radius (height upper z) := by
  rw [chart, norm_exp, radius]
  congr 1
  cases upper <;> simp [height, scale, mul_re, mul_im]

private theorem radius_lt_radius (t u : ℝ) : radius t < radius u ↔ u < t := by
  rw [radius, radius, Real.exp_lt_exp, mul_lt_mul_left_of_neg (show -(2 * Real.pi) < 0 from neg_neg_of_pos (by positivity))]

private theorem mem_chartDomain_iff {upper : Bool} {a : ℝ} {b : Option ℝ} {z : ℂ} :
    chart upper z ∈ chartDomain a b ↔ z ∈ strip upper a b := by
  change ((b.map radius).getD 0 < ‖chart upper z‖ ∧ ‖chart upper z‖ < radius a) ↔ _
  rw [norm_chart, radius_lt_radius]
  cases b with
  | none => simp [strip, radius, Real.exp_pos]
  | some b => simp [strip, radius_lt_radius, and_comm]

private theorem chart_fibers (upper : Bool) (z w : ℂ) :
    chart upper z = chart upper w ↔ ∃ j : ℤ, w = z + (j : ℂ) := by
  rw [eq_comm, chart, chart, exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨j, hj⟩
    cases upper with
    | true =>
      refine ⟨j, mul_left_cancel₀ (scale_ne_zero true) ?_⟩
      rw [hj]
      simp only [scale, ite_true]
      ring
    | false =>
      refine ⟨-j, mul_left_cancel₀ (scale_ne_zero false) ?_⟩
      rw [hj]
      simp only [scale, Bool.false_eq_true, ite_false, Int.cast_neg]
      ring
  · rintro ⟨j, rfl⟩
    cases upper with
    | true => exact ⟨j, by simp only [scale, ite_true]; ring⟩
    | false => exact ⟨-j, by simp only [scale, Bool.false_eq_true, ite_false, Int.cast_neg]; ring⟩

theorem stripExponential_conditional : stripExponential_type := by
  intro upper a b
  have hne z := mul_ne_zero (chart_ne_zero upper z) (scale_ne_zero upper)
  refine ⟨fun _ hz => mem_chartDomain_iff.mpr hz, ?_, ?_,
    fun z => ⟨chart_derivative upper z, hne z⟩, chart_fibers upper⟩
  · intro w hw
    have hw₀ : w ≠ 0 := by
      intro he
      subst w
      have hr : 0 ≤ (b.map radius).getD 0 := by
        cases b <;> simp [radius, le_of_lt (Real.exp_pos _)]
      exact (not_lt_of_ge hr) (by simpa [chartDomain] using hw.1)
    let z := log w / scale upper
    have hz : chart upper z = w := by
      rw [chart, mul_comm]
      dsimp [z]
      rw [div_mul_cancel₀ _ (scale_ne_zero upper), exp_log hw₀]
    exact ⟨z, mem_chartDomain_iff.mp (hz ▸ hw), hz⟩
  · exact (isOpenMap_of_hasStrictDerivAt (chart_derivative upper) hne).comp
      ((isOpen_strip upper a b).isOpenEmbedding_subtypeVal.isOpenMap)

private theorem periodic_int_translations {upper : Bool} {a : ℝ} {b : Option ℝ}
    {f : ℂ → ℂ} (hf : UnitPeriodicOn (strip upper a b) f)
    {z : ℂ} (hz : z ∈ strip upper a b) (j : ℤ) :
    f (z + (j : ℂ)) = f z := by
  classical
  let U := strip upper a b
  have hmem (w : ℂ) (j : ℤ) : w + (j : ℂ) ∈ U ↔ w ∈ U := by
    change _ ∈ strip upper a b ↔ w ∈ strip upper a b
    simp [strip, height, add_im]
  let F : ℂ → ℂ := fun w => if w ∈ U then f w else 0
  have hF : Function.Periodic F 1 := by
    intro w
    have he : w + 1 ∈ U ↔ w ∈ U := by simpa using hmem w 1
    by_cases h : w ∈ U
    · simpa [F, h, he.mpr h] using hf w h
    · simp [F, h, mt he.mp h]
  have hzU : z ∈ U := hz
  have h := hF.int_mul j z
  simpa [F, hzU, (hmem z j).mpr hzU, add_comm] using h

theorem periodicStripDescent_conditional : periodicStripDescent_type := by
  classical
  intro upper a b f hf hp
  let q := chart upper
  let U := strip upper a b
  let V := chartDomain a b
  obtain ⟨hm, hs, _, hd, hker⟩ := stripExponential_conditional upper a b
  let rep (w : ℂ) : ℂ := if hw : w ∈ V then (hs hw).choose else 0
  have hrep {w : ℂ} (hw : w ∈ V) : rep w ∈ U ∧ q (rep w) = w := by
    simpa [rep, hw] using (hs hw).choose_spec
  let g := f ∘ rep
  have hg : EqOn (g ∘ q) f U := by
    intro z hz
    obtain ⟨j, hj⟩ := (hker z (rep (q z))).mp (hrep (hm hz)).2.symm
    change f (rep (q z)) = f z
    rw [hj]
    exact periodic_int_translations hp hz j
  refine ⟨g, ?_, hg, ?_⟩
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := hs hw
    have hD := (hd z).1
    have hn := (hd z).2
    let L := hD.localInverse q _ z hn
    have hright : q ∘ L =ᶠ[𝓝 (q z)] id :=
      (hD.hasStrictFDerivAt_equiv hn).eventually_right_inverse
    have hleft : L (q z) = z :=
      EventuallyEq.eq_of_nhds (hD.hasStrictFDerivAt_equiv hn).eventually_left_inverse
    have hL : DifferentiableAt ℂ L (q z) :=
      (hD.to_localInverse hn).hasStrictFDerivAt.differentiableAt
    have hLzU : L (q z) ∈ U := by rwa [hleft]
    have hLU : ∀ᶠ v in 𝓝 (q z), L v ∈ U :=
      hL.continuousAt ((isOpen_strip upper a b).mem_nhds hLzU)
    have he : (f ∘ L) =ᶠ[𝓝 (q z)] g := by
      filter_upwards [hright, hLU] with v hv hvU
      have hh := hg hvU
      change q (L v) = v at hv
      change g (q (L v)) = f (L v) at hh
      simpa [Function.comp_def, hv] using hh.symm
    have hfz := hf.differentiableAt ((isOpen_strip upper a b).mem_nhds hz)
    rw [← hleft] at hfz
    exact ((hfz.comp (q z) hL).congr_of_eventuallyEq he.symm).differentiableWithinAt
  · intro g' hg' w hw
    obtain ⟨z, hz, rfl⟩ := hs hw
    exact (hg' hz).trans (hg hz).symm


/-- Differentiation in the lifted coordinate acts on a function of the
exponential coordinate by the Euler operator, scaled by the period factor. -/
private def liftDerivative (upper : Bool) (g : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => g
  | n + 1 => fun w => deriv (liftDerivative upper g n) w * (w * scale upper)

private theorem analytic_liftDerivative {upper : Bool} {g : ℂ → ℂ} {V : Set ℂ}
    (hg : AnalyticOnNhd ℂ g V) (n : ℕ) :
    AnalyticOnNhd ℂ (liftDerivative upper g n) V := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    intro w hw
    exact (ih.deriv w hw).mul (analyticAt_id.mul analyticAt_const)

private theorem iteratedDeriv_eq_liftDerivative {upper : Bool} {a : ℝ}
    {f g : ℂ → ℂ} {V : Set ℂ}
    (hm : MapsTo (chart upper) (strip upper a none) V)
    (ha : AnalyticOnNhd ℂ g V)
    (hg : EqOn (g ∘ chart upper) f (strip upper a none)) (n : ℕ) :
    EqOn (liftDerivative upper g n ∘ chart upper) (iteratedDeriv n f) (strip upper a none) := by
  induction n with
  | zero => simpa [liftDerivative] using hg
  | succ n ih =>
    intro z hz
    have he : (liftDerivative upper g n ∘ chart upper) =ᶠ[𝓝 z] iteratedDeriv n f :=
      Filter.Eventually.mono ((isOpen_strip upper a none).mem_nhds hz) fun _ h => ih h
    have hdiff := (analytic_liftDerivative (upper := upper) ha n _ (hm hz)).differentiableAt
    have hchain := hdiff.hasDerivAt.comp z (chart_derivative upper z).hasDerivAt
    rw [iteratedDeriv_succ]
    exact hchain.deriv.symm.trans (Filter.EventuallyEq.deriv_eq he)

private theorem chart_tendsto_end (upper : Bool) :
    Tendsto (chart upper) (comap (height upper) atTop) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_chart]
  have hr : Tendsto radius atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (show -(2 * Real.pi) < 0 by
        exact neg_neg_of_pos (by positivity)))
  exact hr.comp tendsto_comap

theorem periodicEndRemovable_conditional : periodicEndRemovable_type := by
  intro upper a f hf hp hb
  obtain ⟨g₀, hg₀, he₀, _⟩ := periodicStripDescent_conditional upper a none f hf hp
  obtain ⟨hm, hs, _⟩ := stripExponential_conditional upper a none
  let V := Metric.ball (0 : ℂ) (radius a)
  have hV₀ : (0 : ℂ) ∈ V := Metric.mem_ball_self (Real.exp_pos _)
  have hV : chartDomain a none = V \ {0} := by
    ext w
    simp [chartDomain, V, Metric.mem_ball, and_comm, norm_pos_iff]
  obtain ⟨M, hM⟩ := hb
  have hg₀b : BddAbove ((norm ∘ g₀) '' (V \ {0})) := by
    use M
    rintro _ ⟨w, hw, rfl⟩
    rw [← hV] at hw
    obtain ⟨z, hz, rfl⟩ := hs hw
    change ‖g₀ (chart upper z)‖ ≤ M
    rw [show g₀ (chart upper z) = f z from he₀ hz]
    exact hM z hz
  let g := Function.update g₀ 0 (limUnder (𝓝[≠] (0 : ℂ)) g₀)
  have hg : DifferentiableOn ℂ g V :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.isOpen_ball.mem_nhds hV₀)
      (hV ▸ hg₀) hg₀b
  have he : EqOn (g ∘ chart upper) f (strip upper a none) := by
    intro z hz
    change g (chart upper z) = f z
    change Function.update g₀ 0 _ (chart upper z) = f z
    rw [Function.update_of_ne (chart_ne_zero upper z)]
    exact he₀ hz
  have htail : ∀ᶠ z in comap (height upper) atTop, z ∈ strip upper a none := by
    simpa [strip] using (tendsto_comap (f := height upper) (x := atTop)).eventually_gt_atTop a
  refine ⟨g, hg, he, ?_, ?_⟩
  · exact (((hg.differentiableAt (Metric.isOpen_ball.mem_nhds hV₀)).continuousAt.tendsto).comp
        (chart_tendsto_end upper)).congr' (htail.mono fun _ hz => he hz)
  · intro n hn
    have ha := hg.analyticOnNhd Metric.isOpen_ball
    have hmap : MapsTo (chart upper) (strip upper a none) V := by
      intro z hz
      have hw := hm hz
      rw [hV] at hw
      exact hw.1
    have hid := iteratedDeriv_eq_liftDerivative hmap ha he n
    have hnz : liftDerivative upper g n 0 = 0 := by
      cases n with
      | zero => omega
      | succ n => simp [liftDerivative]
    have hlim := ((analytic_liftDerivative (upper := upper) ha n _ hV₀).continuousAt.tendsto).comp
        (chart_tendsto_end upper)
    rw [hnz] at hlim
    exact hlim.congr' (htail.mono fun _ hz => hid hz)

end YeChenII

theorem _root_.«YeChenII».«periodicEndRemovable» : _root_.«YeChenII».«RtEndChartSpec».«periodicEndRemovable_type» :=
  @_root_.«YeChenII».«periodicEndRemovable_conditional»
theorem _root_.«YeChenII».«periodicStripDescent» : _root_.«YeChenII».«RtEndChartSpec».«periodicStripDescent_type» :=
  @_root_.«YeChenII».«periodicStripDescent_conditional»
theorem _root_.«YeChenII».«stripExponential» : _root_.«YeChenII».«RtEndChartSpec».«stripExponential_type» :=
  @_root_.«YeChenII».«stripExponential_conditional»
