import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineLogRegroup
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.Floor.Semifield

open Filter Finset
open scoped BigOperators Topology

namespace OrdinaryV89

noncomputable section

private def positivePrefix {G : Type*} [AddCommMonoid G] (f : ℕ → G) (N : ℕ) : G :=
  ∑ i ∈ range N, f (i + 1)

private lemma positivePrefix_add {G : Type*} [AddCommMonoid G] (f : ℕ → G) (N t : ℕ) :
    positivePrefix f (N + t) =
      positivePrefix f N + ∑ i ∈ range t, f (N + i + 1) :=
  sum_range_add _ _ _

private lemma positivePrefix_window {G : Type*} [AddCommGroup G]
    (f : ℕ → G) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Ioc a b, f n = positivePrefix f b - positivePrefix f a := by
  rw [← Ico_add_one_add_one_eq_Ioc, ← sum_Ico_add' f a b 1]
  exact sum_Ico_eq_sub _ hab

private lemma prefix_increment_bound (f : ℕ → ℂ)
    (hf : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1 / (n : ℝ)) (N t : ℕ) :
    ‖positivePrefix f (N + t) - positivePrefix f N‖ ≤ (t : ℝ) / ((N : ℝ) + 1) := by
  rw [positivePrefix_add, add_sub_cancel_left]
  calc
    _ ≤ ∑ i ∈ range t, ‖f (N + i + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range t, 1 / ((N : ℝ) + 1) := by
      apply sum_le_sum
      intro i _
      apply (hf _ (by omega)).trans
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) i]
    _ = _ := by simp [div_eq_mul_inv]

private def affineTerm (A : ArithmeticSequence) (d k n : ℕ) : ℂ :=
  A (⌈(n : ℝ) / (d : ℝ)⌉₊ + k) / (n : ℂ)

private def harmonicTerm (A : ArithmeticSequence) (n : ℕ) : ℂ :=
  A n / (n : ℂ)

private lemma weighted_term_bound (a : ℂ) (ha : ‖a‖ ≤ 1) (n : ℕ) :
    ‖a / (n : ℂ)‖ ≤ 1 / (n : ℝ) := by
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right ha (Nat.cast_nonneg _)

private lemma ceil_block {d r : ℕ} (hd : 0 < d) (q : ℕ) (hr : r < d) :
    ⌈((d * q + r + 1 : ℕ) : ℝ) / (d : ℝ)⌉₊ = q + 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr' : (r : ℝ) + 1 ≤ d := by exact_mod_cast (Nat.succ_le_of_lt hr)
  apply (Nat.ceil_eq_iff (by omega)).2
  simp only [Nat.add_sub_cancel, lt_div_iff₀ hd', div_le_iff₀ hd', Nat.cast_add,
    Nat.cast_mul, Nat.cast_one]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) r]

private def blockError (A : ArithmeticSequence) (d k q : ℕ) : ℂ :=
  ∑ r ∈ range d,
    A (q + 1 + k) * (((((d : ℝ) * q + r + 1)⁻¹ -
      ((d : ℝ) * ((q : ℝ) + 1 + k))⁻¹) : ℝ) : ℂ)

private lemma block_error_bound (A : ArithmeticSequence) (hA : OneBounded A)
    {d : ℕ} (hd : 0 < d) (k q : ℕ) :
    ‖blockError A d k q‖ ≤ ((d : ℝ) * (1 + k)) * (1 / ((q : ℝ) + 1)^2) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  calc
    _ ≤ ∑ r ∈ range d, ‖A (q + 1 + k) * (((((d : ℝ) * q + r + 1)⁻¹ -
        ((d : ℝ) * ((q : ℝ) + 1 + k))⁻¹) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ range d, (1 + (k : ℝ)) / ((q : ℝ) + 1)^2 := by
      apply sum_le_sum
      intro r hr
      let s : ℝ := (d : ℝ) * q + r + 1
      let t : ℝ := (d : ℝ) * ((q : ℝ) + 1 + k)
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hr' : (r : ℝ) + 1 ≤ d := by
        exact_mod_cast (Nat.succ_le_of_lt (mem_range.mp hr))
      have hs : (q : ℝ) + 1 ≤ s := by
        dsimp [s]
        nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (Nat.cast_nonneg (α := ℝ) q),
          Nat.cast_nonneg (α := ℝ) r]
      have ht : (d : ℝ) * ((q : ℝ) + 1) ≤ t := by
        dsimp [t]
        nlinarith [mul_nonneg hd'.le (Nat.cast_nonneg (α := ℝ) k)]
      have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
      have ht0 : 0 < t := by dsimp [t]; positivity
      have hst : s ≤ t := by dsimp [s, t]; nlinarith [mul_nonneg hd'.le (Nat.cast_nonneg (α := ℝ) k)]
      have hdiff : t - s ≤ (d : ℝ) * (1 + k) := by
        dsimp [s, t]
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      change ‖A (q + 1 + k) * ((s⁻¹ - t⁻¹ : ℝ) : ℂ)‖ ≤ _
      have hInv : 0 ≤ s⁻¹ - t⁻¹ := sub_nonneg.mpr (inv_anti₀ hs0 hst)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hInv]
      calc
        _ ≤ 1 * (s⁻¹ - t⁻¹) := mul_le_mul_of_nonneg_right (hA _ (by omega)) hInv
        _ = (t - s) / (s * t) := by field_simp
        _ ≤ ((d : ℝ) * (1 + k)) / (s * t) :=
          div_le_div_of_nonneg_right hdiff (by positivity)
        _ ≤ ((d : ℝ) * (1 + k)) / ((d : ℝ) * ((q : ℝ) + 1)^2) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          calc
            _ = ((q : ℝ) + 1) * ((d : ℝ) * ((q : ℝ) + 1)) := by ring
            _ ≤ s * t := mul_le_mul hs ht (by positivity) hs0.le
        _ = _ := by field_simp
    _ = _ := by simp [div_eq_mul_inv, mul_assoc]

private lemma summable_block_error (A : ArithmeticSequence) (hA : OneBounded A)
    {d : ℕ} (hd : 0 < d) (k : ℕ) : Summable (blockError A d k) := by
  have hp := (summable_nat_add_iff (f := fun q : ℕ => 1 / (q : ℝ)^2) 1).2
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))
  have hp' : Summable (fun q : ℕ => 1 / ((q : ℝ) + 1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hp
  exact (hp'.mul_left ((d : ℝ) * (1 + k))).of_norm_bounded
    (block_error_bound A hA hd k)

private lemma block_sum (A : ArithmeticSequence) {d : ℕ} (hd : 0 < d) (k q : ℕ) :
    ∑ r ∈ range d, affineTerm A d k (d * q + r + 1) =
      blockError A d k q + harmonicTerm A (q + 1 + k) := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  rw [blockError]
  have hconst : (∑ _r ∈ range d, A (q + 1 + k) *
      (((d : ℂ) * (q + 1 + k))⁻¹)) = harmonicTerm A (q + 1 + k) := by
    rw [sum_const, card_range, nsmul_eq_mul, harmonicTerm]
    push_cast
    have hq : ((q : ℂ) + 1 + k) ≠ 0 := by exact_mod_cast (show q + 1 + k ≠ 0 by omega)
    field_simp
  rw [← hconst, ← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  rw [affineTerm, ceil_block hd q (mem_range.mp hr)]
  push_cast
  rw [mul_sub, sub_add_cancel, div_eq_mul_inv]

private lemma block_prefix (A : ArithmeticSequence) {d : ℕ} (hd : 0 < d) (k N : ℕ) :
    positivePrefix (affineTerm A d k) (d * N) =
      (∑ q ∈ range N, blockError A d k q) +
        (positivePrefix (harmonicTerm A) (N + k) - positivePrefix (harmonicTerm A) k) := by
  induction N with
  | zero => simp [positivePrefix]
  | succ N ih =>
    rw [Nat.mul_succ, positivePrefix_add, block_sum A hd, ih, sum_range_succ]
    rw [show N + 1 + k = (N + k) + 1 by omega,
      positivePrefix_add (harmonicTerm A) (N + k) 1]
    simp only [range_one, sum_singleton, add_zero]
    abel

/-- The discrepancy of the two prefixes approaches the sum of the block errors
minus the initial terms omitted by the shift. -/
private lemma affine_prefix_limit (A : ArithmeticSequence) (hA : OneBounded A)
    {d : ℕ} (hd : 0 < d) (k : ℕ) :
    Tendsto (fun x : ℝ =>
      positivePrefix (affineTerm A d k) ⌊x⌋₊ -
        positivePrefix (harmonicTerm A) ⌊x / (d : ℝ)⌋₊)
      atTop (𝓝 ((∑' q, blockError A d k q) - positivePrefix (harmonicTerm A) k)) := by
  let Q : ℝ → ℕ := fun x => ⌊x / (d : ℝ)⌋₊
  let N : ℝ → ℕ := fun x => ⌊x⌋₊
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hQ : Tendsto Q atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hd')
  have hden : Tendsto (fun x => (Q x : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun x => by simp [Function.comp_apply]) (tendsto_natCast_atTop_atTop.comp hQ)
  have hInv (C : ℝ) : Tendsto (fun x => C / ((Q x : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hden).const_mul C
  have hAwt : ∀ n : ℕ, 0 < n → ‖harmonicTerm A n‖ ≤ 1 / (n : ℝ) :=
    fun n hn => weighted_term_bound _ (hA n hn) n
  have hBwt : ∀ n : ℕ, 0 < n → ‖affineTerm A d k n‖ ≤ 1 / (n : ℝ) := by
    intro n hn
    apply weighted_term_bound
    apply hA
    have : 0 < ⌈(n : ℝ) / (d : ℝ)⌉₊ := by
      rw [Nat.lt_ceil]
      simp only [Nat.cast_zero]
      positivity
    omega
  have hShift : Tendsto (fun x => positivePrefix (harmonicTerm A) (Q x + k) -
      positivePrefix (harmonicTerm A) (Q x)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun x => prefix_increment_bound _ hAwt (Q x) k)
      (hInv k)
  have hRem : Tendsto (fun x => positivePrefix (affineTerm A d k) (N x) -
      positivePrefix (affineTerm A d k) (d * Q x)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) (hInv d)
    have hcut : d * Q x + N x % d = N x := by
      rw [show Q x = N x / d from Nat.floor_div_natCast _ _]
      exact Nat.div_add_mod _ _
    have h := prefix_increment_bound _ hBwt (d * Q x) (N x % d)
    rw [hcut] at h
    apply h.trans
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hmod : (↑(N x % d) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt (N x) hd).le
    apply (div_le_div_of_nonneg_right hmod (by positivity)).trans
    apply div_le_div_of_nonneg_left hd'.le (by positivity)
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (Nat.cast_nonneg (α := ℝ) (Q x))]
  have hSeries := (summable_block_error A hA hd k).tendsto_sum_tsum_nat.comp hQ
  have hConst : Tendsto (fun _ : ℝ => positivePrefix (harmonicTerm A) k) atTop
      (𝓝 (positivePrefix (harmonicTerm A) k)) := tendsto_const_nhds
  have h := ((hRem.add hSeries).sub hConst).add hShift
  simp only [zero_add, add_zero] at h
  apply h.congr
  intro x
  change _ = positivePrefix (affineTerm A d k) (N x) - positivePrefix (harmonicTerm A) (Q x)
  rw [block_prefix A hd]
  simp only [Function.comp_apply]
  abel

theorem affine_log_regroup : AffineLogRegroupSpec.affineLogRegroupStatement := by
  intro A hA d m j hd _ R hR
  have hRpos : 0 < R := by linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have h := affine_prefix_limit A hA hd (j * m)
  have hx := (h.comp (tendsto_id.const_mul_atTop hRpos)).sub h
  rw [sub_self] at hx
  apply hx.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx0
  have hxx : x ≤ R * x := by nlinarith
  rw [positivePrefix_window _ (Nat.floor_mono hxx),
    positivePrefix_window _ (Nat.floor_mono (div_le_div_of_nonneg_right hxx hdpos.le))]
  change (positivePrefix (affineTerm A d (j * m)) ⌊R * x⌋₊ -
      positivePrefix (harmonicTerm A) ⌊R * x / (d : ℝ)⌋₊) -
    (positivePrefix (affineTerm A d (j * m)) ⌊x⌋₊ -
      positivePrefix (harmonicTerm A) ⌊x / (d : ℝ)⌋₊) = _
  unfold affineTerm harmonicTerm
  abel

private lemma log_floor_gap :
    Tendsto (fun x : ℝ => Real.log x - Real.log (⌊x⌋₊ : ℝ)) atTop (𝓝 0) := by
  have hfloor : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have hpos : ∀ᶠ x : ℝ in atTop, (0 : ℝ) < (⌊x⌋₊ : ℝ) := hfloor.eventually_gt_atTop 0
  apply squeeze_zero' _ _ ((Real.tendsto_log_comp_add_sub_log 1).comp hfloor)
  · filter_upwards [hpos, eventually_ge_atTop (0 : ℝ)] with x hx hx0
    exact sub_nonneg.mpr (Real.log_le_log hx (Nat.floor_le hx0))
  · filter_upwards [hpos, eventually_gt_atTop (0 : ℝ)] with x _ hx0
    exact sub_le_sub_right (Real.log_le_log hx0 (Nat.lt_floor_add_one x).le) _

private lemma harmonic_prefix_limit :
    Tendsto (fun x : ℝ => (harmonic ⌊x⌋₊ : ℝ) - Real.log x)
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  have h := (Real.tendsto_harmonic_sub_log.comp
    (tendsto_nat_floor_atTop (α := ℝ))).sub log_floor_gap
  rw [sub_zero] at h
  exact h.congr (fun x => by simp only [Function.comp_apply]; ring)

private lemma harmonic_eq_prefix (N : ℕ) :
    (harmonic N : ℝ) = positivePrefix (fun n => (n : ℝ)⁻¹) N := by
  simp [harmonic, positivePrefix]

theorem harmonic_window : AffineLogRegroupSpec.harmonicWindowStatement := by
  intro R hR
  have hRpos : 0 < R := by linarith
  have hlog : Real.log R ≠ 0 := (Real.log_pos (by linarith)).ne'
  have h := (harmonic_prefix_limit.comp (tendsto_id.const_mul_atTop hRpos)).sub harmonic_prefix_limit
  rw [sub_self] at h
  have h' := (h.add (tendsto_const_nhds (x := Real.log R))).div_const (Real.log R)
  rw [zero_add, div_self hlog] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hrx : x ≤ R * x := by nlinarith
  rw [positivePrefix_window _ (Nat.floor_mono hrx)]
  simp only [Function.comp_apply, id_eq, Real.log_mul hRpos.ne' hx.ne', harmonic_eq_prefix]
  congr 1
  ring

end

end OrdinaryV89
