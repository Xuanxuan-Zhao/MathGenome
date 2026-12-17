import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.WrappedDensity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open Filter MeasureTheory Set
open scoped Topology ENNReal Uniformity

namespace ComplexShiftLimits

noncomputable section

abbrev angleDensity := WrappedDensitySpec.angleDensity
abbrev angleLaw := WrappedDensitySpec.angleLaw
abbrev wrappedDensity := WrappedDensitySpec.wrappedDensity
abbrev wrappedLaw := WrappedDensitySpec.wrappedLaw

private abbrev period : ℝ := 2 * Real.pi
private theorem period_pos : 0 < period := by unfold period; positivity

private def densityCore (k : ℕ) (b x : ℝ) : ℝ :=
  |b| ^ ((1 : ℝ) / k) / k * |x| ^ (-1 - (1 : ℝ) / k)

private theorem densityCore_nonneg (k : ℕ) (b x : ℝ) : 0 ≤ densityCore k b x := by
  unfold densityCore
  positivity

private theorem angleDensity_nonneg (k : ℕ) (b x : ℝ) : 0 ≤ angleDensity k b x := by
  unfold angleDensity WrappedDensitySpec.angleDensity
  split
  · exact densityCore_nonneg k b x
  · exact le_rfl

private theorem measurable_angleDensity (k : ℕ) (b : ℝ) : Measurable (angleDensity k b) := by
  classical
  unfold angleDensity WrappedDensitySpec.angleDensity
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  change MeasurableSet (({x : ℝ | b > 0} ∩ Ici b) ∪ ({x : ℝ | b < 0} ∩ Iic b))
  exact ((show MeasurableSet {x : ℝ | b > 0} by by_cases h : b > 0 <;> simp [h]).inter
    measurableSet_Ici).union
    ((show MeasurableSet {x : ℝ | b < 0} by by_cases h : b < 0 <;> simp [h]).inter
      measurableSet_Iic)

private theorem continuousAt_densityCore {k : ℕ} {b x : ℝ} (hx : x ≠ 0)
    : ContinuousAt (densityCore k b) x := by
  unfold densityCore
  apply ContinuousAt.const_mul
  exact continuous_abs.continuousAt.rpow_const (Or.inl (abs_ne_zero.mpr hx))

private theorem continuousAt_angleDensity {k : ℕ} {b x : ℝ} (hb : b ≠ 0) (hx : x ≠ b) :
    ContinuousAt (angleDensity k b) x := by
  rcases lt_or_gt_of_ne hb with hb | hb <;> rcases lt_or_gt_of_ne hx with hx | hx
  · apply (continuousAt_densityCore (k := k) (b := b) (ne_of_lt (hx.trans hb))).congr
    filter_upwards [gt_mem_nhds hx] with y hy
    have hy' : y ≤ b := le_of_lt hy
    simp [angleDensity, WrappedDensitySpec.angleDensity, hb, hb.not_gt, hy', densityCore]
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [angleDensity, WrappedDensitySpec.angleDensity, hb.not_gt, hy.not_ge]
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [angleDensity, WrappedDensitySpec.angleDensity, hb.not_gt, hy.not_ge]
  · apply (continuousAt_densityCore (k := k) (b := b) (ne_of_gt (hb.trans hx))).congr
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [angleDensity, WrappedDensitySpec.angleDensity, hb, hy.le, densityCore]

/-- Outside a finite range of indices, the translates have a common p-series bound. -/
private theorem density_summable_bound {k : ℕ} (hk : 0 < k) (b a c : ℝ) :
    ∃ w : ℤ → ℝ, Summable w ∧
      ∀ᶠ n : ℤ in cofinite, ∀ x ∈ Icc a c, ‖angleDensity k b (x + period * (n : ℝ))‖ ≤ w n := by
  let q : ℝ := 1 + 1 / (k : ℝ)
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hq : 1 < q := by dsimp [q]; linarith [div_pos zero_lt_one hk']
  let C : ℝ := |b| ^ ((1 : ℝ) / k) / k
  let w : ℤ → ℝ := fun n => (C * (period / 2) ^ (-q)) * |(n : ℝ)| ^ (-q)
  refine ⟨w, (Real.summable_abs_int_rpow hq).mul_left _, ?_⟩
  let R : ℝ := max |a| |c|
  have hR : 0 ≤ R := le_trans (abs_nonneg a) (le_max_left _ _)
  let M : ℤ := ⌈2 * R / period⌉
  have hco : (Icc (-M) M)ᶜ ∈ (cofinite : Filter ℤ) := (Set.finite_Icc _ _).compl_mem_cofinite
  apply Filter.Eventually.mono hco
  intro n hn x hx
  have hn' : 2 * R / period ≤ |(n : ℝ)| := by
    apply (Int.le_ceil _).trans
    rw [le_abs]
    have hh : ¬ -M ≤ n ∨ ¬ n ≤ M := by simpa only [mem_compl_iff, mem_Icc, not_and_or] using hn
    rcases hh with h | h
    · right
      exact_mod_cast (show M ≤ -n by omega)
    · left
      exact_mod_cast (show M ≤ n by omega)
  have hx' : |x| ≤ R := by
    rw [abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a).trans hx.1),
      hx.2.trans ((le_abs_self c).trans (le_max_right _ _))⟩
  have hR' := (div_le_iff₀ period_pos).mp hn'
  have htri := abs_sub_abs_le_abs_sub (period * (n : ℝ)) (-x)
  rw [abs_mul, abs_of_pos period_pos, abs_neg, sub_neg_eq_add, add_comm] at htri
  have hlow : (period / 2) * |(n : ℝ)| ≤ |x + period * (n : ℝ)| := by linarith
  have hn0 : n ≠ 0 := by
    intro hn0
    have hM : 0 ≤ M := Int.ceil_nonneg (by positivity : 0 ≤ 2 * R / period)
    exact hn (by simp [hn0, hM])
  have hnpos : 0 < (period / 2) * |(n : ℝ)| :=
    mul_pos (half_pos period_pos) (abs_pos.mpr (by exact_mod_cast hn0))
  have hpow := Real.rpow_le_rpow_of_nonpos hnpos hlow (by linarith : -q ≤ 0)
  rw [Real.mul_rpow (by positivity : 0 ≤ period / 2) (abs_nonneg _)] at hpow
  rw [Real.norm_eq_abs, abs_of_nonneg (angleDensity_nonneg ..)]
  unfold angleDensity WrappedDensitySpec.angleDensity
  split
  · have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ C by dsimp [C]; positivity)
    dsimp [w, q, C] at *
    rw [show -1 - (1 : ℝ) / k = -(1 + (1 : ℝ) / k) by ring]
    simpa only [mul_assoc] using h
  · dsimp [w, C]
    positivity

private theorem summable_angleDensity {k : ℕ} (hk : 0 < k) (b x : ℝ) :
    Summable (fun n : ℤ => angleDensity k b (x + period * n)) := by
  obtain ⟨w, hw, h⟩ := density_summable_bound hk b x x
  exact hw.of_norm_bounded_eventually (h.mono fun n hn => hn x ⟨le_rfl, le_rfl⟩)

theorem wrappedDensityUniform : WrappedDensitySpec.wrappedDensityUniformStatement := by
  intro k b hk _ a c
  obtain ⟨w, hw, h⟩ := density_summable_bound hk b a c
  exact tendstoUniformlyOn_tsum_of_cofinite_eventually hw h

theorem wrappedDensityPeriodic : WrappedDensitySpec.wrappedDensityPeriodicStatement := by
  intro k b x
  change (∑' n : ℤ, angleDensity k b (x + period + period * n)) =
    ∑' n : ℤ, angleDensity k b (x + period * n)
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun n => angleDensity k b (x + period * n))]
  congr 1
  funext n
  change angleDensity k b (x + period + period * (n : ℝ)) =
    angleDensity k b (x + period * ((n + 1 : ℤ) : ℝ))
  rw [Int.cast_add, Int.cast_one]
  congr 1
  ring

theorem wrappedDensityPositive : WrappedDensitySpec.wrappedDensityPositiveStatement := by
  intro k b hk hb x
  obtain ⟨n, hn⟩ : ∃ n : ℤ, 0 < angleDensity k b (x + period * n) := by
    rcases lt_or_gt_of_ne hb with hb | hb
    · refine ⟨⌊(b - x) / period⌋, ?_⟩
      have h := (le_div_iff₀ period_pos).mp (Int.floor_le ((b - x) / period))
      have hx : x + period * (⌊(b - x) / period⌋ : ℤ) ≤ b := by linarith
      simp only [angleDensity, WrappedDensitySpec.angleDensity, or_iff_right
        (show ¬ (b > 0 ∧ b ≤ _) by simp [hb.not_gt]), hb, hx, and_self, ite_true]
      exact mul_pos (div_pos (Real.rpow_pos_of_pos (abs_pos.mpr hb.ne) _) (Nat.cast_pos.mpr hk))
        (Real.rpow_pos_of_pos (abs_pos.mpr (hx.trans_lt hb).ne) _)
    · refine ⟨⌈(b - x) / period⌉, ?_⟩
      have h := (div_le_iff₀ period_pos).mp (Int.le_ceil ((b - x) / period))
      have hx : b ≤ x + period * (⌈(b - x) / period⌉ : ℤ) := by linarith
      simp only [angleDensity, WrappedDensitySpec.angleDensity, hb, hx, and_self, true_or, ite_true]
      exact mul_pos (div_pos (Real.rpow_pos_of_pos (abs_pos.mpr hb.ne') _) (Nat.cast_pos.mpr hk))
        (Real.rpow_pos_of_pos (abs_pos.mpr (hb.trans_le hx).ne') _)
  exact hn.trans_le ((summable_angleDensity hk b x).le_tsum n (fun i hi => angleDensity_nonneg ..))

private theorem continuousAt_tsum_of_uniformOn {f : ℤ → ℝ → ℝ} {x : ℝ}
    (hu : TendstoUniformlyOn (fun s : Finset ℤ => fun y => ∑ n ∈ s, f n y)
      (fun y => ∑' n, f n y) atTop (Icc (x - 1) (x + 1)))
    (hc : ∀ n, ContinuousAt (f n) x) : ContinuousAt (fun y => ∑' n, f n y) x := by
  apply continuousAt_of_locally_uniform_approx_of_continuousAt
  intro u hu'
  obtain ⟨s, hs⟩ := (hu u hu').exists
  refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), _, ?_, hs⟩
  fun_prop (disch := exact hc _)

theorem wrappedDensityContinuous : WrappedDensitySpec.wrappedDensityContinuousStatement := by
  intro k b hk hb x hx
  apply continuousAt_tsum_of_uniformOn (wrappedDensityUniform k b hk hb _ _)
  intro n
  exact (continuousAt_angleDensity hb (hx n)).comp' (f := fun y : ℝ => y + period * (n : ℝ))
    (show ContinuousAt (fun y : ℝ => y + period * (n : ℝ)) x by fun_prop)

private theorem densityCore_at_boundary (k : ℕ) {b : ℝ} (hb : b ≠ 0) :
    densityCore k b b = 1 / ((k : ℝ) * |b|) := by
  unfold densityCore
  have hp : 0 < |b| := abs_pos.mpr hb
  rw [div_mul_eq_mul_div, ← Real.rpow_add hp, show (1 : ℝ) / k + (-1 - 1 / k) = -1 by ring,
    Real.rpow_neg_one]
  simp [div_eq_mul_inv, mul_comm, mul_inv_rev]

theorem wrappedDensityJump : WrappedDensitySpec.wrappedDensityJumpStatement := by
  intro k b hk hb x ⟨m, hm⟩
  let f := fun (n : ℤ) (y : ℝ) => angleDensity k b (y + period * n)
  let rest := fun (n : ℤ) (y : ℝ) => if n = m then 0 else f n y
  let R := fun y : ℝ => ∑' n : ℤ, rest n y
  have hsum : ∀ y, wrappedDensity k b y = f m y + R y := by
    intro y
    exact (summable_angleDensity hk b y).tsum_eq_add_tsum_ite m
  have hR : ContinuousAt R x := by
    obtain ⟨w, hw, hbound⟩ := density_summable_bound hk b (x - 1) (x + 1)
    have hrest : ∀ᶠ n : ℤ in cofinite, n ≠ m := by
      exact Filter.eventually_cofinite_ne m
    apply continuousAt_tsum_of_uniformOn
      (tendstoUniformlyOn_tsum_of_cofinite_eventually hw ((hbound.and hrest).mono
        fun n hn y hy => by simpa [rest, hn.2, f] using hn.1 y hy))
    intro n
    by_cases hn : n = m
    · simp [rest, hn, continuousAt_const]
    · have hne : x + period * (n : ℝ) ≠ b := by
        intro he
        apply hn
        exact_mod_cast (mul_left_cancel₀ period_pos.ne' (add_left_cancel (he.trans hm.symm)))
      simp only [rest, hn, ite_false, f]
      exact (continuousAt_angleDensity hb hne).comp' (f := fun y : ℝ => y + period * (n : ℝ)) (by fun_prop)
  have hcore : ContinuousAt (fun y : ℝ => densityCore k b (y + period * m)) x :=
    (continuousAt_densityCore (hm.symm ▸ hb)).comp' (show ContinuousAt (fun y : ℝ => y + period * (m : ℝ)) x by fun_prop)
  have hcore' : Tendsto (fun y : ℝ => densityCore k b (y + period * m))
      (𝓝[<] x) (𝓝 (densityCore k b b)) := by
    have hh := hcore.continuousWithinAt (s := Iio x)
    change Tendsto _ _ (𝓝 (densityCore k b (x + period * (m : ℝ)))) at hh
    rwa [hm] at hh
  have hcore'' : Tendsto (fun y : ℝ => densityCore k b (y + period * m))
      (𝓝[>] x) (𝓝 (densityCore k b b)) := by
    have hh := hcore.continuousWithinAt (s := Ioi x)
    change Tendsto _ _ (𝓝 (densityCore k b (x + period * (m : ℝ)))) at hh
    rwa [hm] at hh
  change ∃ l r, Tendsto (wrappedDensity k b) (𝓝[<] x) (𝓝 l) ∧
    Tendsto (wrappedDensity k b) (𝓝[>] x) (𝓝 r) ∧ r - l = 1 / ((k : ℝ) * b)
  rcases lt_or_gt_of_ne hb with hbneg | hbpos
  · have hl : Tendsto (f m) (𝓝[<] x) (𝓝 (densityCore k b b)) := by
      apply hcore'.congr'
      filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
      have h : y + period * (m : ℝ) ≤ b := by linarith
      simp [f, angleDensity, WrappedDensitySpec.angleDensity, hbneg, hbneg.not_gt, h, densityCore]
    have hr : Tendsto (f m) (𝓝[>] x) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
      have h : ¬ y + period * (m : ℝ) ≤ b := by linarith
      simp [f, angleDensity, WrappedDensitySpec.angleDensity, hbneg.not_gt, h]
    rw [show wrappedDensity k b = (fun y => f m y + R y) from funext hsum]
    refine ⟨_, _, hl.add hR.continuousWithinAt, hr.add hR.continuousWithinAt, ?_⟩
    rw [densityCore_at_boundary k hb, abs_of_neg hbneg, mul_neg, div_neg]
    ring
  · have hl : Tendsto (f m) (𝓝[<] x) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
      have h : ¬ b ≤ y + period * (m : ℝ) := by linarith
      simp [f, angleDensity, WrappedDensitySpec.angleDensity, hbpos.not_gt, h]
    have hr : Tendsto (f m) (𝓝[>] x) (𝓝 (densityCore k b b)) := by
      apply hcore''.congr'
      filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
      have h : b ≤ y + period * (m : ℝ) := by linarith
      simp [f, angleDensity, WrappedDensitySpec.angleDensity, hbpos, h, densityCore]
    rw [show wrappedDensity k b = (fun y => f m y + R y) from funext hsum]
    refine ⟨_, _, hl.add hR.continuousWithinAt, hr.add hR.continuousWithinAt, ?_⟩
    rw [densityCore_at_boundary k hb, abs_of_pos hbpos]
    ring

private theorem angleDensity_inv_derivative (k : ℕ) (b : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ∃ d, HasDerivAt (fun y : ℝ => |b| ^ ((1 : ℝ) / k) * |y| ^ (-(1 : ℝ) / k)) d x ∧
      |d| = densityCore k b x := by
  let r : ℝ := (1 : ℝ) / k
  let C : ℝ := |b| ^ r
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have finish (e : ℝ) (h : HasDerivAt (|·|) e x) (he : |e| = 1) :
      ∃ d, HasDerivAt (fun y : ℝ => C * |y| ^ (-r)) d x ∧ |d| = densityCore k b x := by
    refine ⟨_, (h.rpow_const (p := -r) (Or.inl (abs_ne_zero.mpr hx))).const_mul C, ?_⟩
    simp only [abs_mul, abs_of_nonneg hC, abs_neg, abs_of_nonneg hr,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), he, one_mul]
    change C * (r * |x| ^ (-r - 1)) = C / (k : ℝ) * |x| ^ (-1 - r)
    rw [show -r - 1 = -1 - r by ring]
    dsimp [r]
    ring
  rcases lt_or_gt_of_ne hx with hx | hx
  · simpa only [neg_div] using finish (-1) (hasDerivAt_abs_neg hx) (by norm_num)
  · simpa only [neg_div] using finish 1 (hasDerivAt_abs_pos hx) (by norm_num)

/-- Change variables using the inverse map on the open half-line of angles. -/
theorem angleLawDensity : WrappedDensitySpec.angleLawDensityStatement := by
  classical
  intro k b hk hb
  let f := fun u : ℝ => b / u ^ k
  let r : ℝ := (1 : ℝ) / k
  let g := fun x : ℝ => |b| ^ r * |x| ^ (-r)
  let U := Ioo (0 : ℝ) 1
  let S := {x : ℝ | b / x ∈ U}
  have hr : 0 < r := by dsimp [r]; positivity
  have hS : MeasurableSet S := measurableSet_Ioo.preimage (by fun_prop)
  have hsign : ∀ x ∈ S, (0 < b ∧ b < x) ∨ (b < 0 ∧ x < b) := by
    intro x (hx : b / x ∈ Ioo (0 : ℝ) 1)
    rcases (div_pos_iff.mp hx.1) with ⟨hb', hx'⟩ | ⟨hb', hx'⟩
    · left
      exact ⟨hb', by simpa using (div_lt_iff₀ hx').mp hx.2⟩
    · right
      exact ⟨hb', by simpa using (div_lt_iff_of_neg hx').mp hx.2⟩
  have hsign_rev : ∀ x, (0 < b ∧ b < x) ∨ (b < 0 ∧ x < b) → x ∈ S := by
    intro x hx
    rcases hx with ⟨h, hx⟩ | ⟨h, hx⟩
    · have hx' := h.trans hx
      exact ⟨div_pos h hx', (div_lt_iff₀ hx').2 (by simpa using hx)⟩
    · have hx' := hx.trans h
      exact ⟨div_pos_of_neg_of_neg h hx', (div_lt_iff_of_neg hx').2 (by simpa using hx)⟩
  have hg_eq (x : ℝ) (hx : x ∈ S) : g x = (b / x) ^ r := by
    rw [← abs_of_pos (show 0 < b / x from hx.1), abs_div, Real.div_rpow (abs_nonneg _) (abs_nonneg _)]
    dsimp [g]
    rw [Real.rpow_neg (abs_nonneg _), div_eq_mul_inv]
  have hfS : MapsTo f U S := by
    intro u (hu : u ∈ Ioo (0 : ℝ) 1)
    have hp : 0 < u ^ k := pow_pos hu.1 _
    have hlt : u ^ k < 1 := by
      simpa using pow_lt_pow_left₀ hu.2 hu.1.le hk.ne'
    change b / (b / u ^ k) ∈ Ioo (0 : ℝ) 1
    rw [div_div_cancel₀ hb]
    exact ⟨hp, hlt⟩
  have hgU : MapsTo g S U := by
    intro x hx
    rw [hg_eq x hx]
    change (b / x) ^ r ∈ Ioo (0 : ℝ) 1
    exact ⟨Real.rpow_pos_of_pos hx.1 _, by
      simpa using Real.rpow_lt_rpow hx.1.le hx.2 hr⟩
  have hfg : ∀ x ∈ S, f (g x) = x := by
    intro x hx
    rw [hg_eq x hx]
    change b / (((b / x) ^ r) ^ k) = x
    rw [show r = (k : ℝ)⁻¹ by simp [r], Real.rpow_inv_natCast_pow hx.1.le hk.ne',
      div_div_cancel₀ hb]
  have hgf : ∀ u ∈ U, g (f u) = u := by
    intro u hu
    rw [hg_eq _ (hfS hu)]
    change (b / (b / u ^ k)) ^ r = u
    rw [div_div_cancel₀ hb,
      show r = (k : ℝ)⁻¹ by simp [r], Real.pow_rpow_inv_natCast hu.1.le hk.ne']
  have hg_inj : InjOn g S := fun x hx y hy h => by
    simpa only [hfg _ hx, hfg _ hy] using congrArg f h
  change (volume.restrict U).map f = volume.withDensity (fun x => ENNReal.ofReal (angleDensity k b x))
  ext t ht
  have hft : Measurable f := by fun_prop
  rw [Measure.map_apply hft ht, Measure.restrict_apply (hft ht), withDensity_apply _ ht]
  have himage : g '' (t ∩ S) = f ⁻¹' t ∩ U := by
    ext u
    constructor
    · rintro ⟨x, ⟨hxt, hxs⟩, rfl⟩
      exact ⟨by simpa only [mem_preimage, hfg x hxs] using hxt, hgU hxs⟩
    · rintro ⟨hut, hu⟩
      exact ⟨f u, ⟨hut, hfS hu⟩, hgf u hu⟩
  have hchange : (volume : Measure ℝ) (g '' (t ∩ S)) =
      ∫⁻ x in t ∩ S, ENNReal.ofReal (densityCore k b x) := by
    choose d hd hda using fun (x : ℝ) (hx : x ∈ t ∩ S) =>
      angleDensity_inv_derivative k b (x := x) (by
        rcases hsign x hx.2 with ⟨hp, h⟩ | ⟨hn, h⟩
        · exact (hp.trans h).ne'
        · exact (h.trans hn).ne)
    let D := fun x => if hx : x ∈ t ∩ S then d x hx else 0
    have hd' (x : ℝ) (hx : x ∈ t ∩ S) : HasDerivWithinAt g (D x) (t ∩ S) x := by
      simpa only [D, dite_eq_left hx, g, r, neg_div] using (hd x hx).hasDerivWithinAt (s := t ∩ S)
    have h := lintegral_image_eq_lintegral_abs_deriv_mul (ht.inter hS) hd'
      (hg_inj.mono inter_subset_right) (fun _ => 1)
    simp only [mul_one, lintegral_const, Measure.restrict_apply_univ, one_mul] at h
    rw [h]
    apply setLIntegral_congr_fun (ht.inter hS)
    intro x hx
    change ENNReal.ofReal |D x| = ENNReal.ofReal (densityCore k b x)
    rw [show D x = d x hx from dite_eq_left hx, hda x hx]
  rw [← himage, hchange, inter_comm t S, ← Measure.restrict_restrict hS, ← lintegral_indicator hS]
  apply lintegral_congr_ae
  rw [Filter.EventuallyEq, ae_restrict_iff' ht]
  filter_upwards [(volume : Measure ℝ).ae_ne b] with x hxb _
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    rcases hsign x hx with ⟨hp, h⟩ | ⟨hn, h⟩
    · simp [angleDensity, WrappedDensitySpec.angleDensity, hp, h.le, densityCore]
    · simp [angleDensity, WrappedDensitySpec.angleDensity, hn, hn.not_gt, h.le, densityCore]
  · rw [indicator_of_notMem hx]
    have hs : ¬ ((0 < b ∧ b ≤ x) ∨ (b < 0 ∧ x ≤ b)) := by
      intro hs
      apply hx
      apply hsign_rev
      rcases hs with ⟨hp, h⟩ | ⟨hn, h⟩
      · exact Or.inl ⟨hp, h.lt_of_ne hxb.symm⟩
      · exact Or.inr ⟨hn, h.lt_of_ne hxb⟩
    simp [angleDensity, WrappedDensitySpec.angleDensity, hs]

/-- Unfold the integral over the translates of one angular period. -/
theorem wrappedLawDensity : WrappedDensitySpec.wrappedLawDensityStatement := by
  intro k b hk hb
  change (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u => Circle.exp (b / u ^ k)) = _
  have he : Measurable Circle.exp := Circle.exp.continuous.measurable
  have hf : Measurable (fun u : ℝ => b / u ^ k) := by fun_prop
  rw [← Function.comp_def, ← Measure.map_map he hf]
  change (angleLaw k b).map Circle.exp = _
  rw [show angleLaw k b = _ from angleLawDensity k b hk hb]
  ext t ht
  have hs : MeasurableSet (Circle.exp ⁻¹' t) := he ht
  rw [Measure.map_apply he ht, Measure.map_apply he ht, withDensity_apply _ hs,
    withDensity_apply _ hs]
  let D : Set ℝ := Ioc 0 period
  let F := fun x => ENNReal.ofReal (angleDensity k b x)
  let P := Circle.exp ⁻¹' t
  have hD : (volume : Measure ℝ).restrict (Ico 0 period) = volume.restrict D :=
    Measure.restrict_congr_set Ico_ae_eq_Ioc
  change ∫⁻ x in P, F x = ∫⁻ x in P, ENNReal.ofReal (wrappedDensity k b x)
    ∂((volume : Measure ℝ).restrict (Ico 0 period))
  rw [hD, ← lintegral_indicator hs, ← lintegral_indicator hs]
  have hfund : IsAddFundamentalDomain (AddSubgroup.zmultiples period) D (volume : Measure ℝ) := by
    simpa [D] using isAddFundamentalDomain_Ioc period_pos 0
  let _ : VAddInvariantMeasure (AddSubgroup.zmultiples period) ℝ volume :=
    ⟨fun c s _ => measure_preimage_add _ _ _⟩
  let j : ℤ ≃ AddSubgroup.zmultiples period :=
    Equiv.ofBijective (fun n => ⟨n • period, ⟨n, rfl⟩⟩)
      ⟨fun _ _ h => (zsmul_left_strictMono period_pos).injective (congrArg Subtype.val h),
        fun ⟨_, n, hn⟩ => ⟨n, Subtype.ext hn⟩⟩
  rw [hfund.lintegral_eq_tsum'' (P.indicator F)]
  rw [← j.tsum_eq (fun n : AddSubgroup.zmultiples period =>
    ∫⁻ x in D, P.indicator F (n +ᵥ x))]
  have hperiod (x : ℝ) (n : ℤ) : Circle.exp (x + period * n) = Circle.exp x := by
    simpa only [zsmul_eq_mul, mul_comm (n : ℝ) period] using (Circle.periodic_exp.zsmul n) x
  have hterm (n : ℤ) (x : ℝ) :
      P.indicator F (j n +ᵥ x) = P.indicator (fun y => F (y + period * n)) x := by
    change P.indicator F (n • period + x) = _
    rw [zsmul_eq_mul]
    rw [mul_comm (n : ℝ) period, add_comm (period * (n : ℝ)) x]
    by_cases hx : x ∈ P
    · have hxn : x + period * (n : ℝ) ∈ P := by simpa only [P, mem_preimage, hperiod] using hx
      rw [indicator_of_mem hx, indicator_of_mem hxn]
    · have hxn : x + period * (n : ℝ) ∉ P := by simpa only [P, mem_preimage, hperiod] using hx
      rw [indicator_of_notMem hx, indicator_of_notMem hxn]
  simp_rw [hterm]
  rw [← lintegral_tsum]
  · apply lintegral_congr
    intro x
    change (∑' n : ℤ, P.indicator (fun y => F (y + period * (n : ℝ))) x) =
      P.indicator (fun y => ENNReal.ofReal (wrappedDensity k b y)) x
    by_cases hx : x ∈ P
    · simp only [indicator_of_mem hx]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun n : ℤ => angleDensity_nonneg k b
        (x + period * n)) (summable_angleDensity hk b x)).symm
    · simp [indicator_of_notMem hx]
  · intro n
    exact ((measurable_angleDensity k b).comp (by fun_prop)).ennreal_ofReal.indicator hs
      |>.aemeasurable

end
end ComplexShiftLimits
