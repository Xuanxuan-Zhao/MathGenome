import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Examples.ResidueTwist
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.Phase
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Floor

open Filter MeasureTheory Set
open scoped Topology

namespace ShiftLimits.ResidueTwist

noncomputable section

open ResidueTwistSpec (phase denominator twistedCharacter)

private theorem phase_norm (t x : ℝ) : ‖phase t x‖ = 1 :=
  Circle.norm_coe _

private theorem phase_continuousAt (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt (phase t) x :=
  (continuous_subtype_val.continuousAt.comp
    (Circle.exp.continuous.continuousAt.comp
      (continuousAt_const.mul (Real.continuousAt_log hx))))

private theorem phase_integral (t : ℝ) :
    (∫ x in (0 : ℝ)..1, phase t x) = 1 / denominator t := by
  have hre : ((t : ℂ) * Complex.I).re = 0 := by simp
  have hne : (t : ℂ) * Complex.I + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [Complex.add_re, hre] at this
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    (g := fun x : ℝ ↦ (x : ℂ) ^ ((t : ℂ) * Complex.I))]
  · rw [integral_cpow (Or.inl (by rw [hre]; norm_num))]
    simp [denominator, hne, add_comm]
  · intro x hx
    have hx' : (0 : ℝ) < x := hx.1
    change phase t x = (x : ℂ) ^ ((t : ℂ) * Complex.I)
    rw [phase, Circle.coe_exp, Complex.cpow_def_of_ne_zero (by exact_mod_cast hx'.ne'),
      Complex.ofReal_mul, ← Complex.ofReal_log hx'.le]
    congr 1
    ring

private theorem shifted_phase_ratio (t : ℝ) (h : ℤ) :
    Tendsto (fun n : ℕ ↦ phase t (1 + (h : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
  have hd : Tendsto (fun n : ℕ ↦ (h : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ ↦ 1 + (h : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hd
  have he : phase t 1 = 1 := by simp [phase]
  rw [← he]
  exact (phase_continuousAt t one_ne_zero).tendsto.comp hs

private theorem phase_mul (t : ℝ) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    phase t (x * y) = phase t x * phase t y := by
  simp [phase, Real.log_mul hx hy, mul_add, Circle.exp_add]

private theorem phase_star_mul (t x : ℝ) : phase t x * star (phase t x) = 1 := by
  let z := Circle.exp (t * Real.log x)
  change (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1
  rw [← Circle.coe_inv_eq_conj z, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]

private theorem shifted_phase_eq (t : ℝ) (h : ℤ) :
    ∀ᶠ n : ℕ in atTop, (Phase.twist t).zeroExtend ((n : ℤ) + h) =
      phase t (n : ℝ) * phase t (1 + (h : ℝ) / (n : ℝ)) := by
  filter_upwards [eventually_ge_atTop (h.natAbs + 1)] with n hn
  have hn' : 0 < n := by omega
  have hp : 0 < (n : ℤ) + h := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn'
  have hpR : (0 : ℝ) < (n : ℝ) + (h : ℝ) := by exact_mod_cast hp
  have he : (n : ℝ) * (1 + (h : ℝ) / (n : ℝ)) = (n : ℝ) + (h : ℝ) := by
    field_simp
  have hq : 1 + (h : ℝ) / (n : ℝ) ≠ 0 := by
    intro hz
    simp [hz] at he
    exact hpR.ne' he.symm
  rw [Phase.zeroExtend_of_pos _ hp, ← phase_mul t hnR.ne' hq, he]
  change phase t (↑(((n : ℤ) + h).toNat) : ℝ) = _
  congr 1
  exact_mod_cast Int.toNat_of_nonneg hp.le

private theorem shifted_error_pointwise (t : ℝ) (h : ℤ) :
    Tendsto (fun n : ℕ ↦
      ‖(Phase.twist t).zeroExtend ((n : ℤ) + h) - phase t (n : ℝ)‖) atTop (𝓝 0) := by
  have hl := ((shifted_phase_ratio t h).sub_const 1).norm
  simp only [sub_self, norm_zero] at hl
  refine hl.congr' ?_
  filter_upwards [shifted_phase_eq t h] with n hn
  rw [hn, ← mul_sub_one, norm_mul, phase_norm, one_mul]

private theorem sum_Icc_eq_range_succ {E : Type*} [AddCommMonoid E] (f : ℕ → E) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ k ∈ Finset.range N, f (k + 1) := by
  rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) by ext k; simp,
    Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

private theorem mean_tendsto {f : ℕ → ℂ} {z : ℂ} (h : Tendsto f atTop (𝓝 z)) :
    Tendsto (fun N ↦ Phase.mean N f) atTop (𝓝 z) := by
  have hl := (h.comp (tendsto_add_atTop_nat 1)).cesaro_smul
  convert hl using 1
  ext N
  rw [Phase.mean, sum_Icc_eq_range_succ]
  simp [Complex.real_smul, div_eq_inv_mul]

theorem shiftedMeanError : ResidueTwistSpec.shiftedMeanError := by
  intro t h
  have hl := ((shifted_error_pointwise t h).comp (tendsto_add_atTop_nat 1)).cesaro
  convert hl using 1
  ext N
  rw [sum_Icc_eq_range_succ]
  exact div_eq_inv_mul _ _

private theorem twist_ratio (t : ℝ) (h : ℕ) :
    Tendsto (fun n : ℕ ↦ phase t (n : ℝ) * star (phase t ((n + h : ℕ) : ℝ)))
      atTop (𝓝 1) := by
  have hl := (shifted_phase_ratio t (h : ℤ)).star
  simp only [star_one] at hl
  refine hl.congr' ?_
  filter_upwards [shifted_phase_eq t (h : ℤ), eventually_ge_atTop 1] with n hn hn'
  have hp : 0 < (↑n : ℤ) + (↑h : ℤ) := by omega
  rw [Phase.zeroExtend_of_pos _ hp, ← Nat.cast_add, Int.toNat_natCast] at hn
  change phase t ((n + h : ℕ) : ℝ) = _ at hn
  rw [hn, star_mul, mul_left_comm, phase_star_mul, mul_one]

theorem adjacentRatio : ResidueTwistSpec.adjacentRatio := fun t ↦ twist_ratio t 1

theorem conjugateMean : ResidueTwistSpec.conjugateMean := fun t ↦ mean_tendsto (twist_ratio t 1)


private def gridIndex (m : ℕ) (x : ℝ) : ℕ := ⌊(m : ℝ) * x⌋₊

private theorem gridIndex_eq {m k : ℕ} (hm : 0 < m) {x : ℝ}
    (hx : x ∈ Ioo ((k : ℝ) / m) ((k + 1 : ℕ) / (m : ℝ))) :
    gridIndex m x = k := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlo : (k : ℝ) ≤ (m : ℝ) * x := by
    simpa [mul_comm] using (div_lt_iff₀ hm').mp hx.1 |>.le
  have hhi : (m : ℝ) * x < ((k + 1 : ℕ) : ℝ) := by
    simpa [mul_comm] using (lt_div_iff₀ hm').mp hx.2
  have hz : 0 ≤ (m : ℝ) * x := (Nat.cast_nonneg k).trans hlo
  unfold gridIndex
  have h₁ := (Nat.le_floor_iff hz).2 hlo
  have h₂ := (Nat.floor_lt hz).2 hhi
  omega

/-- Integrate a function that takes the value `g k` on the interior of the kth mesh cell. -/
private theorem integral_grid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m : ℕ} (hm : 0 < m) (g : ℕ → E) :
    (∫ x in (0 : ℝ)..1, g (gridIndex m x)) =
      (m : ℝ)⁻¹ • ∑ k ∈ Finset.range m, g k := by
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hle (k : ℕ) : a k ≤ a (k + 1) := by dsimp [a]; gcongr; omega
  have hconst (k : ℕ) :
      EqOn (fun _ : ℝ ↦ g k) (fun x ↦ g (gridIndex m x)) (uIoo (a k) (a (k + 1))) := by
    rw [uIoo_of_le (hle k)]
    intro x hx
    change g k = g (gridIndex m x)
    rw [gridIndex_eq hm hx]
  have hi := intervalIntegral.sum_integral_adjacent_intervals (n := m) (a := a)
    (f := fun x ↦ g (gridIndex m x)) (μ := volume)
    (fun k _ ↦ (intervalIntegrable_const (c := g k)).congr_uIoo (hconst k))
  have ha₀ : a 0 = 0 := by simp [a]
  have ha₁ : a m = 1 := by simp [a, hm'.ne']
  rw [ha₀, ha₁] at hi
  rw [← hi, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← intervalIntegral.integral_congr_Ioo_of_le (hle k)
    (by simpa [uIoo_of_le (hle k)] using hconst k), intervalIntegral.integral_const]
  congr 1
  simp [a, Nat.cast_add, add_div, one_div]

private theorem gridIndex_tendsto {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {x : ℝ}
    (hx : 0 ≤ x) :
    Tendsto (fun N ↦ (gridIndex (m N) x : ℝ) / (m N : ℝ)) atTop (𝓝 x) := by
  simpa [gridIndex, mul_comm, Function.comp_def] using
    (tendsto_nat_floor_mul_div_atTop hx).comp (tendsto_natCast_atTop_atTop.comp hm)

/-- Bounded step functions on the mesh may converge pointwise on just the open interval. -/
private theorem grid_integral_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {m : ℕ → ℕ} {g : ℕ → ℕ → E} {f : ℝ → E} {C : ℝ}
    (hm : ∀ᶠ N in atTop, 0 < m N)
    (hbound : ∀ᶠ N in atTop, ∀ k < m N, ‖g N k‖ ≤ C)
    (hlim : ∀ x ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun N ↦ g N (gridIndex (m N) x)) atTop (𝓝 (f x))) :
    Tendsto (fun N ↦ (m N : ℝ)⁻¹ • ∑ k ∈ Finset.range (m N), g N k)
      atTop (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (F := fun N x ↦ g N (gridIndex (m N) x)) (fun _ ↦ C) ?_ ?_
    intervalIntegrable_const ?_).congr' ?_
  · exact Eventually.of_forall fun N ↦
      ((measurable_of_countable (g N)).comp
        ((measurable_const.mul measurable_id).nat_floor)).aestronglyMeasurable
  · filter_upwards [hm, hbound] with N hN hB
    filter_upwards [volume.ae_ne (1 : ℝ)] with x hx hxmem
    rw [uIoc_of_le zero_le_one] at hxmem
    apply hB
    have hx1 := hxmem.2.lt_of_ne hx
    exact (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hxmem.1.le)).2
      (by simpa using mul_lt_mul_of_pos_left hx1 (show (0 : ℝ) < m N by exact_mod_cast hN))
  · filter_upwards [volume.ae_ne (1 : ℝ)] with x hx hxmem
    rw [uIoc_of_le zero_le_one] at hxmem
    exact hlim x ⟨hxmem.1, hxmem.2.lt_of_ne hx⟩
  · filter_upwards [hm] with N hn using integral_grid hn (g N)

theorem uniformLaw : ResidueTwistSpec.uniformLaw := by
  intro f hf
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hf.continuousOn
  have H := grid_integral_limit (m := id) (g := fun N k ↦ f ((k + 1 : ℕ) / (N : ℝ)))
    (f := f) (C := C) (eventually_gt_atTop 0) ?_ ?_
  · refine H.congr' (Eventually.of_forall fun N ↦ ?_)
    change (N : ℝ)⁻¹ * _ = (∑ n ∈ Finset.Icc 1 N, f ((n : ℝ) / N)) / N
    rw [sum_Icc_eq_range_succ, div_eq_inv_mul]
    rfl
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN k hk
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    exact hC _ ⟨by positivity, (div_le_one hN').2 (by exact_mod_cast hk)⟩
  · intro x hx
    have h₁ := gridIndex_tendsto (m := id) tendsto_id hx.1.le
    have h₂ := (tendsto_one_div_atTop_nhds_zero_nat :
      Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0))
    apply (hf.continuousAt (x := x)).tendsto.comp
    simpa [id, Nat.cast_add, add_div] using h₁.add h₂

/-- The positive representative is one more than the least residue of `a - 1`. -/
private theorem residue_sum {E : Type*} [AddCommMonoid E] {d : ℕ} [NeZero d]
    (a : ZMod d) (N : ℕ) (f : ℕ → E) :
    let r := (a - 1).val + 1
    (∑ n ∈ Finset.Icc 1 N, if (n : ZMod d) = a then f n else 0) =
      ∑ k ∈ Finset.range (N / d + 1), if d * k + r ≤ N then f (d * k + r) else 0 := by
  classical
  let r := (a - 1).val + 1
  change _ = ∑ k ∈ Finset.range (N / d + 1), if d * k + r ≤ N then f (d * k + r) else 0
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hr : (r : ZMod d) = a := by simp [r, ZMod.natCast_val]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun k _ ↦ d * k + r) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    have hcast : ((d * k + r : ℕ) : ZMod d) = a := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, hr]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [r]; omega, hk'⟩, hcast⟩
  · intro k _ l _ he
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel he)
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    have hmod : (n - 1) % d = (a - 1).val := by
      have hcast : ((n - 1 : ℕ) : ZMod d) = a - 1 := by
        rw [Nat.cast_sub hn.1.1, hn.2, Nat.cast_one]
      rw [← ZMod.val_natCast, hcast]
    let k := (n - 1) / d
    have he : d * k + r = n := by
      have hh := Nat.mod_add_div (n - 1) d
      rw [hmod] at hh
      dsimp [k, r]
      omega
    refine ⟨k, ?_, he⟩
    simp only [Finset.mem_filter, Finset.mem_range, he, hn.1.2, and_true, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (by omega)

private theorem blocks_ratio {d : ℕ} (hd : 0 < d) :
    Tendsto (fun N : ℕ ↦ ((N / d + 1 : ℕ) : ℝ) / N)
      atTop (𝓝 (1 / (d : ℝ))) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have H := ((tendsto_const_nhds (x := (1 : ℝ)).sub
    (tendsto_mod_div_atTop_nhds_zero_nat hd)).div_const (d : ℝ)).add
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  simp only [sub_zero, add_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : ((N % d : ℕ) : ℝ) + (d : ℝ) * ((N / d : ℕ) : ℝ) = N := by
    exact_mod_cast Nat.mod_add_div N d
  push_cast
  field_simp
  linarith

theorem residueLimit : ResidueTwistSpec.residueLimit := by
  intro d hd a t
  let : NeZero d := ⟨hd.ne'⟩
  let r := (a - 1).val + 1
  let m := fun N : ℕ ↦ N / d + 1
  -- The last mesh cell contributes zero when its progression point exceeds the cutoff.
  let g := fun N k : ℕ ↦ if d * k + r ≤ N then phase t ((d * k + r : ℕ) / (N : ℝ)) else 0
  have hm : Tendsto m atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop hd.ne')
  have H := grid_integral_limit (m := m) (g := g) (f := phase t) (C := 1)
    (Eventually.of_forall fun N ↦ Nat.succ_pos _) ?_ ?_
  · rw [phase_integral] at H
    have hb := Complex.continuous_ofReal.continuousAt.tendsto.comp (blocks_ratio hd)
    have hb' : Tendsto (fun N ↦ (m N : ℂ) / N) atTop (𝓝 (1 / (d : ℂ))) := by
      simpa [Function.comp_def, m] using hb
    have hh := H.mul hb'
    rw [one_div_mul_one_div, mul_comm (denominator t)] at hh
    refine hh.congr' (Eventually.of_forall fun N ↦ ?_)
    change ((m N : ℝ)⁻¹ • ∑ k ∈ Finset.range (m N), g N k) * ((m N : ℂ) / N) =
      (∑ n ∈ Finset.Icc 1 N, if (n : ZMod d) = a then phase t ((n : ℝ) / N) else 0) / N
    rw [residue_sum (d := d)]
    change _ = (∑ k ∈ Finset.range (m N), g N k) / N
    have hmn : (m N : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (N / d))
    simp [Complex.real_smul, hmn, div_eq_mul_inv, mul_assoc, mul_left_comm]
  · exact Eventually.of_forall fun N k _ ↦ by
      dsimp [g]
      split <;> simp [phase_norm]
  · intro x hx
    -- Every point in the open interval is eventually sampled below the cutoff.
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hp : Tendsto (fun N ↦ ((d * gridIndex (m N) x + r : ℕ) : ℝ) / N) atTop (𝓝 x) := by
      have h := (((blocks_ratio hd).const_mul (d : ℝ)).mul
        (gridIndex_tendsto hm hx.1.le)).add
        (tendsto_const_div_atTop_nhds_zero_nat (r : ℝ))
      rw [mul_one_div_cancel hd', one_mul, add_zero] at h
      refine h.congr' (Eventually.of_forall fun N ↦ ?_)
      have hn : (m N : ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (N / d))
      change (d : ℝ) * ((m N : ℝ) / N) * ((gridIndex (m N) x : ℝ) / m N) + (r : ℝ) / N = _
      push_cast
      field_simp
    refine ((phase_continuousAt t hx.1.ne').tendsto.comp hp).congr' ?_
    filter_upwards [hp.eventually (gt_mem_nhds hx.2), eventually_gt_atTop (0 : ℕ)] with N h₁ hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hle : d * gridIndex (m N) x + r ≤ N := by
      have hh := (div_lt_one hN').1 h₁
      exact_mod_cast hh.le
    simp [g, hle]


private theorem mean_sub (N : ℕ) (f g : ℕ → ℂ) :
    Phase.mean N (fun n ↦ f n - g n) = Phase.mean N f - Phase.mean N g := by
  simp [Phase.mean, Finset.sum_sub_distrib, sub_div]

private theorem mean_mul_const (N : ℕ) (f : ℕ → ℂ) (z : ℂ) :
    Phase.mean N (fun n ↦ f n * z) = Phase.mean N f * z := by
  simp [Phase.mean, Finset.sum_mul, div_eq_mul_inv, mul_right_comm]

private theorem phase_scaled {n N : ℕ} (hn : 0 < n) (hN : 0 < N) (t : ℝ) :
    phase t ((n : ℝ) / N) * phase t N = phase t n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← phase_mul t (div_ne_zero hn' hN') hN', div_mul_cancel₀ _ hN']

theorem normalizedShiftMeanError : ResidueTwistSpec.normalizedShiftMeanError := by
  intro t h
  refine (shiftedMeanError t h).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn' : 0 < n := (Finset.mem_Icc.mp hn).1
  have he : (if 0 < (n : ℤ) + h then phase t (((n : ℝ) + (h : ℝ)) / N) else 0) *
        phase t N = (Phase.twist t).zeroExtend ((n : ℤ) + h) := by
    split
    · rename_i hp
      rw [Phase.zeroExtend_of_pos _ hp]
      have hnat : 0 < ((n : ℤ) + h).toNat := by omega
      have hcast : ((((n : ℤ) + h).toNat : ℕ) : ℝ) = (n : ℝ) + (h : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hp.le
      change _ = phase t (↑(((n : ℤ) + h).toNat) : ℝ)
      simpa only [hcast] using phase_scaled hnat hN t
    · rename_i hp
      rw [Phase.zeroExtend_of_nonpos _ (le_of_not_gt hp), zero_mul]
  rw [← he, show (Phase.twist t).toArithmeticSequence n = phase t n by rfl,
    ← phase_scaled hn' hN t, ← sub_mul, norm_mul, phase_norm, mul_one]

private theorem twist_mean_asymptotic (t : ℝ) :
    Tendsto (fun N : ℕ ↦ Phase.mean N (fun n ↦ phase t n) -
        phase t N / denominator t) atTop (𝓝 0) := by
  have hr := residueLimit 1 Nat.one_pos 0 t
  simp only [Subsingleton.elim _ (0 : ZMod 1), ite_true, Nat.cast_one, one_mul] at hr
  have H := hr.sub_const (1 / denominator t)
  rw [sub_self] at H
  have Hn := H.norm
  rw [norm_zero] at Hn
  apply squeeze_zero_norm' _ Hn
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have he : Phase.mean N (fun n ↦ phase t n) =
      Phase.mean N (fun n ↦ phase t ((n : ℝ) / N)) * phase t N := by
    rw [← mean_mul_const]
    unfold Phase.mean
    congr 1
    exact Finset.sum_congr rfl fun n hn ↦ (phase_scaled
      (Finset.mem_Icc.mp hn).1 hN t).symm
  rw [he, show phase t N / denominator t = (1 / denominator t) * phase t N by ring,
    ← sub_mul, norm_mul, phase_norm, mul_one]

private theorem three_phase (t x : ℝ) :
    phase t x * phase t x * phase t x = phase (3 * t) x := by
  simp only [phase, ← Circle.coe_mul, ← Circle.exp_add]
  congr 2
  ring

theorem tripleMean : ResidueTwistSpec.tripleMean := by
  intro t
  let a := fun n : ℕ ↦ phase t n * phase t (n + 1 : ℕ) * phase t (n + 2 : ℕ)
  let m := fun N ↦ Phase.mean N a
  let z := fun N : ℕ ↦ phase (3 * t) N / denominator (3 * t)
  change Tendsto (fun N ↦ m N - z N) atTop (𝓝 0) ∧ _ ∧ _
  have he : Tendsto (fun n ↦ a n - phase (3 * t) n) atTop (𝓝 0) := by
    have hS (h : ℕ) : ∀ᶠ n : ℕ in atTop, phase t (n + h : ℕ) =
        phase t n * phase t (1 + (h : ℝ) / (n : ℝ)) := by
      filter_upwards [shifted_phase_eq t (h : ℤ), eventually_gt_atTop (0 : ℕ)] with n hn hp
      have hp' : (0 : ℤ) < (n : ℤ) + (h : ℤ) := by omega
      rw [Phase.zeroExtend_of_pos _ hp', ← Nat.cast_add, Int.toNat_natCast,
        Int.cast_natCast] at hn
      exact hn
    have hh := (((shifted_phase_ratio t 1).mul (shifted_phase_ratio t 2)).sub_const 1).norm
    simp only [one_mul, sub_self, norm_zero] at hh
    apply squeeze_zero_norm' _ hh
    filter_upwards [hS 1, hS 2] with n h₁ h₂
    dsimp only [a]
    rw [h₁, h₂]
    rw [show phase t (n : ℝ) * (phase t (n : ℝ) * phase t (1 + (↑(1 : ℕ) : ℝ) / n)) *
        (phase t (n : ℝ) * phase t (1 + (↑(2 : ℕ) : ℝ) / n)) =
        (phase t (n : ℝ) * phase t (n : ℝ) * phase t (n : ℝ)) *
          (phase t (1 + (↑(1 : ℕ) : ℝ) / n) * phase t (1 + (↑(2 : ℕ) : ℝ) / n)) by ring,
      three_phase, ← mul_sub_one, norm_mul, phase_norm, one_mul]
    norm_num
  have hd := (mean_tendsto he).add (twist_mean_asymptotic (3 * t))
  have herr : Tendsto (fun N ↦ m N - z N) atTop (𝓝 0) := by
    simpa [mean_sub, m, z] using hd
  have hnz : denominator (3 * t) ≠ 0 := by
    intro h
    simpa [denominator, Complex.add_re] using congrArg Complex.re h
  refine ⟨herr, ?_, inv_pos.mpr (norm_pos_iff.mpr hnz)⟩
  have hz (N : ℕ) : ‖z N‖ = ‖denominator (3 * t)‖⁻¹ := by
    simp [z, phase_norm, one_div]
  have hnorm : Tendsto (fun N ↦ ‖m N‖ - ‖denominator (3 * t)‖⁻¹) atTop (𝓝 0) := by
    have Hn := herr.norm
    rw [norm_zero] at Hn
    apply squeeze_zero_norm _ Hn
    intro N
    rw [← hz N]
    exact abs_norm_sub_norm_le _ _
  change Tendsto (fun N ↦ ‖m N‖) atTop _
  simpa using hnorm.add_const (‖denominator (3 * t)‖⁻¹)

private def unitWeight {d : ℕ} (a : ZMod d) : ℂ :=
  open Classical in if IsUnit a then 1 else 0

private theorem char_norm_product {d : ℕ} (χ : DirichletCharacter ℂ d) (a : ZMod d) :
    χ a * star (χ a) = unitWeight a := by
  classical
  unfold unitWeight
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    rw [ite_eq_left u.isUnit]
    change χ (u : ZMod d) * starRingEnd ℂ (χ (u : ZMod d)) = 1
    rw [Complex.mul_conj', χ.unit_norm_eq_one u]
    norm_num
  · rw [ite_eq_right ha, χ.map_nonunit ha, zero_mul]

private theorem unitWeightedLimit (d : ℕ) (hd : 0 < d) (t : ℝ) :
    Tendsto (fun N : ℕ ↦ Phase.mean N (fun n ↦
      unitWeight (n : ZMod d) * phase t ((n : ℝ) / N)))
      atTop (𝓝 ((d.totient : ℂ) / d / denominator t)) := by
  classical
  let : NeZero d := ⟨hd.ne'⟩
  have hh := tendsto_finsetSum (s := (Finset.univ : Finset (ZMod d)ˣ))
    (fun u _ ↦ residueLimit d hd (u : ZMod d) t)
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul] at hh
  rw [show (d.totient : ℂ) * (1 / ((d : ℂ) * denominator t)) =
    (d.totient : ℂ) / d / denominator t by rw [div_div, mul_one_div]] at hh
  refine hh.congr' (Eventually.of_forall fun N ↦ ?_)
  dsimp only
  simp only [Phase.mean, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hu : IsUnit (n : ZMod d)
  · obtain ⟨u, he⟩ := hu
    rw [unitWeight, ite_eq_left (he ▸ u.isUnit), one_mul]
    rw [Finset.sum_eq_single u]
    · simp [he]
    · intro v _ hv
      rw [← he, ite_eq_right (fun h ↦ hv (Units.ext h.symm))]
    · simp
  · simp only [unitWeight, ite_eq_right hu, zero_mul]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hne : (n : ZMod d) ≠ (u : ZMod d) := fun he ↦ hu (he ▸ u.isUnit)
    exact ite_eq_right hne

theorem characterTestMean : ResidueTwistSpec.characterTestMean := by
  intro d hd χ t
  have H := (unitWeightedLimit d hd t).sub_const ((d.totient : ℂ) / d / denominator t)
  simp only [sub_self] at H
  have Hn := H.norm
  rw [norm_zero] at Hn
  apply squeeze_zero_norm' _ Hn
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have he : (Phase.mean N fun n ↦ twistedCharacter χ t n * star (χ (n : ZMod d))) =
      (Phase.mean N fun n ↦ unitWeight (n : ZMod d) * phase t ((n : ℝ) / N)) *
        phase t N := by
    rw [← mean_mul_const]
    unfold Phase.mean
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    change χ (n : ZMod d) * phase t n * star (χ (n : ZMod d)) =
      unitWeight _ * phase t ((n : ℝ) / N) * phase t N
    rw [mul_right_comm, char_norm_product, mul_assoc,
      phase_scaled (Finset.mem_Icc.mp hn).1 hN]
  change ‖_ - ((d.totient : ℂ) / d) * phase t N / denominator t‖ ≤ _
  rw [he, mul_div_right_comm, ← sub_mul, norm_mul, phase_norm, mul_one]

theorem characterShiftMean : ResidueTwistSpec.characterShiftMean := by
  intro d hd χ t
  let f := fun n : ℕ ↦ twistedCharacter χ t n * star (twistedCharacter χ t (n + d))
  let w := fun n : ℕ ↦ unitWeight (n : ZMod d)
  have hw : Tendsto (fun N ↦ Phase.mean N w) atTop (𝓝 ((d.totient : ℂ) / d)) := by
    simpa [w, phase, denominator] using unitWeightedLimit d hd 0
  have he (n : ℕ) : f n = w n * (phase t n * star (phase t (n + d : ℕ))) := by
    dsimp only [f, w, twistedCharacter]
    change χ (n : ZMod d) * phase t n *
      star (χ ((n + d : ℕ) : ZMod d) * phase t (n + d : ℕ)) = _
    rw [Nat.cast_add, ZMod.natCast_self, add_zero, star_mul]
    rw [show χ (n : ZMod d) * phase t n * (star (phase t (n + d : ℕ)) *
        star (χ (n : ZMod d))) = (χ (n : ZMod d) * star (χ (n : ZMod d))) *
        (phase t n * star (phase t (n + d : ℕ))) by ring, char_norm_product]
  have H : Tendsto (fun n ↦ f n - w n) atTop (𝓝 0) := by
    have h := ((twist_ratio t d).sub_const 1).norm
    simp only [sub_self, norm_zero] at h
    apply squeeze_zero_norm _ h
    intro n
    rw [he, ← mul_sub_one, norm_mul]
    have hw' : ‖w n‖ ≤ 1 := by
      dsimp [w, unitWeight]
      split <;> simp
    exact mul_le_of_le_one_left (norm_nonneg _) hw'
  change Tendsto (fun N ↦ Phase.mean N f) atTop _
  simpa [mean_sub] using (mean_tendsto H).add hw

end

end ShiftLimits.ResidueTwist
