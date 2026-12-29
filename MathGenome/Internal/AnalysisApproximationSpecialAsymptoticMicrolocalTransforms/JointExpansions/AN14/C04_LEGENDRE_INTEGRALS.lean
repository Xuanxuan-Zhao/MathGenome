import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.EllipticData
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Real Filter Topology MeasureTheory Set
namespace JointExpansions.AN14.Legendre
local notation "p" => (π / 2)
private lemma rad {m : ℝ} (h : m < 1) (t : ℝ) : 0 < 1 - m * sin t ^ 2 := by
  have := sin_sq_add_cos_sq t
  nlinarith [sq_nonneg (cos t), mul_nonneg (sub_nonneg.mpr h.le) (sq_nonneg (sin t)),
    mul_nonneg (show 0 ≤ max m 0 by simp) (sq_nonneg (cos t)),
    mul_nonpos_of_nonpos_of_nonneg (show m - max m 0 ≤ 0 by simp) (sq_nonneg (sin t)),
    max_lt h zero_lt_one]

private lemma pos {m : ℝ} (h : m < 1) (t : ℝ) : 0 < weight m t :=
  Real.sqrt_pos.2 (rad h t)

private lemma wc (m : ℝ) : Continuous (weight m) := by
  unfold weight Specs.JointExpansions.AN14.Legendre.weight
  fun_prop

private lemma ic {m : ℝ} (h : m < 1) : Continuous (fun t => 1 / weight m t) :=
  continuous_const.div (wc m) fun t => (pos h t).ne'

theorem regular : ∀ (φ m n : ℝ), 0 < m → m < 1 → n < 1 →
  (∀ t, 0 < weight m t) ∧
  IntervalIntegrable (fun t => 1 / weight m t) volume 0 φ ∧
  IntervalIntegrable (weight m) volume 0 φ ∧
  IntervalIntegrable (fun t => 1 / ((1 - n * sin t ^ 2) * weight m t)) volume 0 φ := by
  intro φ m n _ h hn
  refine ⟨pos h, (ic h).intervalIntegrable .., (wc m).intervalIntegrable .., ?_⟩
  exact (continuous_const.div ((continuous_const.sub (continuous_const.mul
    (continuous_sin.pow 2))).mul (wc m)) fun t =>
      (mul_pos (rad hn t) (pos h t)).ne').intervalIntegrable ..

open intervalIntegral

private lemma sqw {m : ℝ} (h : m < 1) (t : ℝ) :
    weight m t ^ 2 = 1 - m * sin t ^ 2 := Real.sq_sqrt (rad h t).le

private lemma dw {m : ℝ} (h : m < 1) (t : ℝ) :
    HasDerivAt (fun x => weight x t) (-(sin t ^ 2) / (2 * weight m t)) m := by
  simpa [weight, Specs.JointExpansions.AN14.Legendre.weight] using
    (((hasDerivAt_id' m).mul_const (sin t ^ 2)).const_sub 1).sqrt (rad h t).ne'

private lemma param {m : ℝ} (hm : 0 < m) (h : m < 1) (f d : ℝ → ℝ → ℝ)
    (cf : ∀ x, 0 < x → x < 1 → Continuous (f x))
    (cd : ContinuousOn (Function.uncurry d) (Ioo (0:ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hd : ∀ x, 0 < x → x < 1 → ∀ t, HasDerivAt (fun y => f y t) (d x t) x) :
    HasDerivAt (fun x => ∫ t in (0:ℝ)..p, f x t) (∫ t in (0:ℝ)..p, d m t) m := by
  let s := Icc (m/2) ((m+1)/2)
  have hs : s ∈ 𝓝 m := Icc_mem_nhds (by linarith) (by linarith)
  have sub : s ⊆ Ioo (0:ℝ) 1 := fun x hx => by
    change m/2 ≤ x ∧ x ≤ (m+1)/2 at hx
    constructor <;> linarith
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_uIcc (a := (0:ℝ)) (b := p))).exists_bound_of_continuousOn
    (cd.mono (Set.prod_mono sub (subset_univ _)))
  have cm : Continuous (d m) :=
    cd.comp_continuous (continuous_const.prodMk continuous_id) fun t => ⟨⟨hm,h⟩,mem_univ t⟩
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := d) (bound := fun _ => C) hs ?_ ((cf m hm h).intervalIntegrable ..)
    cm.aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hs] with x hx using (cf x (sub hx).1 (sub hx).2).aestronglyMeasurable
  · exact ae_of_all _ fun t ht x hx => hC (x,t) ⟨hx, uIoc_subset_uIcc ht⟩
  · exact ae_of_all _ fun t _ x hx => hd x (sub hx).1 (sub hx).2 t

private lemma diag {m : ℝ} (hm : 0 < m) (h : m < 1) :
    completePi m m = completeE m / (1-m) := by
  have hi := (regular p m m hm h h).2.2.2
  let d := fun t => weight m t - (1-m) * (1 / ((1-m*sin t^2)*weight m t))
  have hd : IntervalIntegrable d volume 0 p :=
    ((wc m).intervalIntegrable ..).sub (hi.const_mul _)
  have he : (∫ t in (0:ℝ)..p, d t) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun t => m * (sin t * cos t / weight m t)) _ hd]
    · simp
    intro t _
    have wt : HasDerivAt (weight m)
        (-(m * (2 * sin t * cos t)) / (2 * weight m t)) t := by
      simpa [weight, Specs.JointExpansions.AN14.Legendre.weight, mul_assoc] using!
        ((((Real.hasDerivAt_sin t).pow 2).const_mul m).const_sub 1).sqrt (rad h t).ne'
    have w := (pos h t).ne'
    convert ((((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).div wt w).const_mul m) using 1
    dsimp [d]
    rw [← sqw h t]
    field_simp
    ring_nf
    simp only [show weight m t ^ 4 = (weight m t ^ 2)^2 by ring, sqw h t,
      show cos t ^ 2 = 1 - sin t ^ 2 by linarith [sin_sq_add_cos_sq t]]
    ring
  unfold d at he
  rw [integral_sub ((wc m).intervalIntegrable ..) (hi.const_mul _), intervalIntegral.integral_const_mul] at he
  apply (eq_div_iff (sub_ne_zero.mpr h.ne')).2
  unfold completePi Pi completeE E
  linarith

theorem identities : ∀ (m : ℝ), 0 < m → m < 1 →
  HasDerivAt completeE ((completeE m - K m) / (2*m)) m ∧
  HasDerivAt K ((completeE m - (1-m)*K m) / (2*m*(1-m))) m ∧
  completePi 0 m = K m ∧ completePi m m = completeE m / (1-m) := by
  intro m hm h
  have cw : Continuous (Function.uncurry weight) := by
    unfold Function.uncurry weight Specs.JointExpansions.AN14.Legendre.weight
    fun_prop
  have ci : ContinuousOn (fun z : ℝ × ℝ => 1 / weight z.1 z.2) (Ioo (0:ℝ) 1 ×ˢ univ) :=
    continuousOn_const.div cw.continuousOn fun z hz => (pos hz.1.2 z.2).ne'
  have nz : ∀ z ∈ Ioo (0:ℝ) 1 ×ˢ (univ : Set ℝ), 2*z.1 ≠ 0 :=
    fun z hz => mul_ne_zero two_ne_zero hz.1.1.ne'
  obtain ⟨_,i,j,k⟩ := regular p m m hm h h
  refine ⟨?_,?_,by simp [completePi, Pi, K, F],diag hm h⟩
  · unfold completeE E K F
    rw [← integral_sub j i, ← intervalIntegral.integral_div]
    refine param hm h weight (fun x t => (weight x t - 1 / weight x t)/(2*x))
      (fun x _ _ => wc x) ((cw.continuousOn.sub ci).div
        (continuous_const.mul continuous_fst).continuousOn nz) ?_
    intro x hx hy t
    have w := pos hy t
    convert dw hy t using 1
    field_simp
    nlinarith [sqw hy t]
  · rw [show (completeE m - (1-m)*K m) / (2*m*(1-m)) =
        (completePi m m - K m)/(2*m) by
          rw [diag hm h]; have := sub_pos.mpr h; field_simp]
    unfold completePi Pi K F
    rw [← integral_sub k i, ← intervalIntegral.integral_div]
    refine param hm h (fun x t => 1 / weight x t)
      (fun x t => (1 / ((1-x*sin t^2)*weight x t) - 1 / weight x t)/(2*x))
      (fun _ _ hx => ic hx) ?_ ?_
    · apply ContinuousOn.div _ (continuous_const.mul continuous_fst).continuousOn nz
      apply ContinuousOn.sub _ ci
      exact continuousOn_const.div ((continuous_const.sub (continuous_fst.mul
        ((continuous_sin.comp continuous_snd).pow 2))).continuousOn.mul cw.continuousOn)
        fun z hz => (mul_pos (rad hz.1.2 z.2) (pos hz.1.2 z.2)).ne'
    intro x hx hy t
    have w := pos hy t
    convert (hasDerivAt_const x (1:ℝ)).div (dw hy t) w.ne' using 1
    rw [← sqw hy t]
    field_simp
    nlinarith [sqw hy t]

private lemma lower {b a : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (hab : b < a+p)
    (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 b)
    (hle : ∀ t ∈ Icc 0 b, 1 / (a+p-t) ≤ f t) :
    log p - log (a+p-b) ≤ ∫ t in (0:ℝ)..b, f t := by
  have hn : ∀ t ∈ uIcc 0 b, a+p-t ≠ 0 := by
    rw [uIcc_of_le hb]
    exact fun t ht => (sub_pos.mpr (ht.2.trans_lt hab)).ne'
  have hi : IntervalIntegrable (fun t => 1 / (a+p-t)) volume 0 b :=
    (continuousOn_const.div (continuous_const.sub continuous_id).continuousOn hn).intervalIntegrable
  apply le_trans _ (integral_mono_on hb hi hf hle)
  rw [integral_eq_sub_of_hasDerivAt (f := fun t => -log (a+p-t)) _ hi]
  · rw [sub_zero]
    linarith [Real.log_le_log pi_div_two_pos (show p ≤ a+p by linarith)]
  intro t ht
  simpa [neg_div] using! (((hasDerivAt_id' t).const_sub (a+p)).log (hn t ht)).neg

private lemma cos_bound {t : ℝ} (ht : t ≤ p) : cos t ≤ p-t := by
  simpa [sin_pi_div_two_sub, abs_of_nonneg (sub_nonneg.mpr ht)] using
    (le_abs_self (sin (p-t))).trans Real.abs_sin_le_abs

private lemma ktop : Tendsto K (𝓝[<] 1) atTop := by
  have ht : Tendsto (fun x : ℝ => √(1-x)) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (1:ℝ)) (s := Iio 1)))).sqrt
    · filter_upwards [self_mem_nhdsWithin] with x hx using Real.sqrt_pos.mpr (sub_pos.mpr hx)
  apply tendsto_atTop.2
  intro B
  filter_upwards [self_mem_nhdsWithin, (Real.tendsto_log_nhdsGT_zero.comp ht).eventually
    (eventually_le_atBot (log p - B))] with m hm hlog
  change m < 1 at hm
  change log √(1-m) ≤ log p - B at hlog
  have hs := Real.sqrt_pos.mpr (sub_pos.mpr hm)
  refine le_trans ?_ (lower pi_div_two_pos.le hs.le (by linarith)
    _ ((ic hm).intervalIntegrable ..) ?_)
  · rw [add_sub_cancel_right]; linarith
  intro t ht'
  apply one_div_le_one_div_of_le (pos hm t)
  have hb := cos_bound ht'.2
  have hc := cos_nonneg_of_mem_Icc (x := t) ⟨by linarith [ht'.1,pi_div_two_pos],ht'.2⟩
  have hw := pos hm t
  have eq := sqw hm t
  have hsq := Real.sq_sqrt (sub_nonneg.mpr hm.le)
  have hd : weight m t ≤ √(1-m) + cos t := by
    nlinarith [mul_nonneg hs.le hc, sin_sq_add_cos_sq t,
      mul_nonneg (sub_nonneg.mpr hm.le) (sq_nonneg (cos t)),
      congrArg (fun y : ℝ => m*y) (sin_sq_add_cos_sq t)]
  linarith

theorem third_diverges : ∀ m : ℝ, 0 < m → m < 1 →
    Tendsto (fun φ => Pi 1 φ m) (𝓝[<] p) atTop := by
  intro m hm h
  have ht : Tendsto (fun x : ℝ => p-x) (𝓝[<] p) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_const_nhds (x := p)).sub
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a := p) (s := Iio p)))
    · filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.mpr (mem_Iio.mp hx)
  apply tendsto_atTop.2
  intro B
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds pi_div_two_pos),
    (Real.tendsto_log_nhdsGT_zero.comp ht).eventually
    (eventually_le_atBot (log p - B))] with b hb hb0 hlog
  change b < p at hb
  change 0 < b at hb0
  change log (p-b) ≤ log p - B at hlog
  have hp : ∀ t ∈ Icc 0 b, 0 < 1 - 1 * sin t ^ 2 := by
    intro t ht'
    have hc := cos_pos_of_mem_Ioo (x := t)
      ⟨by linarith [ht'.1,pi_div_two_pos],ht'.2.trans_lt hb⟩
    nlinarith [sin_sq_add_cos_sq t]
  unfold Pi
  refine le_trans ?_ (lower hb0.le (le_refl 0) (by simpa using hb) _ ?_ ?_)
  · rw [zero_add]; linarith
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb0.le]
    exact continuousOn_const.div ((continuous_const.sub (continuous_const.mul
      (continuous_sin.pow 2))).mul (wc m)).continuousOn fun t ht' =>
        (mul_pos (hp t ht') (pos h t)).ne'
  intro t ht'
  apply one_div_le_one_div_of_le (mul_pos (hp t ht') (pos h t))
  have hw : weight m t ≤ 1 := by
    nlinarith [sqw h t, mul_nonneg hm.le (sq_nonneg (sin t))]
  have hc := cos_pos_of_mem_Ioo (x := t)
    ⟨by linarith [ht'.1,pi_div_two_pos],ht'.2.trans_lt hb⟩
  nlinarith [mul_le_mul_of_nonneg_left hw (hp t ht').le, sin_sq_add_cos_sq t,
    cos_le_one t, cos_bound (ht'.2.trans hb.le)]

theorem endpoints :
  K 0 = π/2 ∧ completeE 0 = π/2 ∧ completeE 1 = 1 ∧
  Tendsto K (𝓝[>] 0) (𝓝 (π/2)) ∧ Tendsto completeE (𝓝[>] 0) (𝓝 (π/2)) ∧
  Tendsto completeE (𝓝[<] 1) (𝓝 1) ∧ Tendsto K (𝓝[<] 1) atTop := by
  have e0 : completeE 0 = p := by
    simp [completeE, E, weight, Specs.JointExpansions.AN14.Legendre.weight]
  have k0 : K 0 = p := by
    simp [K, F, weight, Specs.JointExpansions.AN14.Legendre.weight]
  have e1 : completeE 1 = 1 := by
    unfold completeE E
    calc
      _ = ∫ t in (0:ℝ)..p, cos t := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le pi_div_two_pos.le]
        intro t ht
        change √(1 - 1 * sin t ^ 2) = cos t
        rw [show 1 - 1 * sin t ^ 2 = cos t ^ 2 by linarith [sin_sq_add_cos_sq t]]
        exact Real.sqrt_sq (cos_nonneg_of_mem_Icc ⟨by linarith [ht.1,pi_div_two_pos],ht.2⟩)
      _ = 1 := by simp [integral_cos]
  have ce : Continuous completeE := by
    apply continuous_parametric_intervalIntegral_of_continuous' (f := weight)
    unfold Function.uncurry weight Specs.JointExpansions.AN14.Legendre.weight
    fun_prop
  refine ⟨k0,e0,e1,?_,e0 ▸ (ce.tendsto 0).mono_left nhdsWithin_le_nhds,
    ?_,ktop⟩
  · have ck : Continuous (fun m : ℝ => K (min m (1/2))) := by
      apply continuous_parametric_intervalIntegral_of_continuous'
        (f := fun m t => 1 / weight (min m (1/2)) t)
      apply continuous_const.div
      · unfold weight Specs.JointExpansions.AN14.Legendre.weight
        fun_prop
      · exact fun z => (pos (lt_of_le_of_lt (min_le_right z.1 (1/2)) (by norm_num)) z.2).ne'
    have hk := ck.tendsto 0
    rw [min_eq_left (by norm_num : (0:ℝ) ≤ 1/2), k0] at hk
    apply (hk.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with x hx
    exact congrArg K (min_eq_left (le_of_lt (mem_Iio.mp hx)))
  · have he := ce.tendsto 1
    rw [e1] at he
    exact he.mono_left nhdsWithin_le_nhds

end JointExpansions.AN14.Legendre
