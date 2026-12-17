import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FrequencySeparation
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeEstimates
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

namespace ArithmeticShiftLaws.FrequencySeparation

open ArithmeticShiftLaws.FrequencySeparation.Specs
open LocalUniformity (primesUpTo)
open scoped Topology

private theorem log_pos {x : ℝ} (hx : 3 ≤ x) : 0 < Real.log x :=
  Real.log_pos (by linarith)

private theorem sigma_gt_one {x : ℝ} (hx : 3 ≤ x) : 1 < sigma x :=
  lt_add_of_pos_right _ (one_div_pos.mpr (log_pos hx))

@[simp] private theorem point_re (x v : ℝ) : (zetaPoint x v).re = sigma x := by
  simp [zetaPoint, Complex.mul_re]

@[simp] private theorem point_im (x v : ℝ) : (zetaPoint x v).im = v := by
  simp [zetaPoint, Complex.mul_im]

theorem zetaPoleBound : ZetaPoleBound := by
  intro T hT
  let f : ℂ → ℂ := fun s => riemannZeta s - 1 / (s - 1)
  let g := Function.update f 1 (Real.eulerMascheroniConstant : ℂ)
  have hg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro s
    by_cases hs : s = 1
    · subst s
      exact continuousAt_update_same.mpr tendsto_riemannZeta_sub_one_div
    · apply (continuousAt_update_of_ne hs).mpr
      exact (differentiableAt_riemannZeta hs).continuousAt.sub
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hs))
  let A := 1 + 1 / Real.log 3 + T
  have hA : 0 ≤ A := by dsimp [A]; positivity [log_pos (x := 3) le_rfl]
  have hc : IsCompact (Metric.closedBall (0 : ℂ) A) := isCompact_closedBall _ _
  obtain ⟨z, _, hz⟩ := hc.exists_isMaxOn ⟨0, Metric.mem_closedBall_self hA⟩ hg.norm.continuousOn
  refine ⟨‖g z‖ + 1, by positivity, ?_⟩
  intro x v hx hv
  have hσ := sigma_gt_one hx
  have hs : zetaPoint x v ≠ 1 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  have hmem : zetaPoint x v ∈ Metric.closedBall (0 : ℂ) A := by
    rw [Metric.mem_closedBall, dist_zero_right]
    unfold zetaPoint
    calc
      _ ≤ ‖(sigma x : ℂ)‖ + ‖(v : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = sigma x + |v| := by
        simp [abs_of_pos (by linarith : 0 < sigma x)]
      _ ≤ A := by
        have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx
        have hdiv := one_div_le_one_div_of_le (log_pos (x := 3) le_rfl) hlog
        unfold A sigma
        linarith
  have hb := hz hmem
  change ‖g (zetaPoint x v)‖ ≤ _ at hb
  rw [show g (zetaPoint x v) = f (zetaPoint x v) from Function.update_of_ne hs _ _] at hb
  exact hb.trans (by linarith)

private theorem mem_primesUpTo {x : ℝ} (hx : 0 ≤ x) {p : ℕ} :
    p ∈ primesUpTo x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff hx]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.one_le, h.2⟩, h.1⟩⟩

private noncomputable def primePrefix (x : ℝ) : Finset Nat.Primes :=
  (primesUpTo x).attach.map
    ⟨fun p : ↥(primesUpTo x) => ⟨p.val, (Finset.mem_filter.mp p.property).2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun p : Nat.Primes => p.val) h)⟩

private theorem mem_primePrefix {x : ℝ} (hx : 0 ≤ x) (p : Nat.Primes) :
    p ∈ primePrefix x ↔ (p.val : ℝ) ≤ x := by
  simp only [primePrefix, Finset.mem_map, Finset.mem_attach, true_and]
  exact ⟨fun ⟨q, hq⟩ => (mem_primesUpTo hx |>.mp (show p.val ∈ primesUpTo x from
    (congrArg Subtype.val hq) ▸ q.property)).2,
    fun hp => ⟨⟨p.val, (mem_primesUpTo hx).mpr ⟨p.prop, hp⟩⟩, rfl⟩⟩

private theorem sum_primePrefix (x : ℝ) (f : ℕ → ℝ) :
    ∑ p ∈ primePrefix x, f p.val = ∑ p ∈ primesUpTo x, f p := by
  rw [primePrefix, Finset.sum_map]
  exact Finset.sum_attach _ _

private theorem split_prime_sum {x : ℝ} (hx : 0 ≤ x) (f : ℕ → ℝ)
    (hf : Summable fun p : Nat.Primes => f p.val) :
    (∑ p ∈ primesUpTo x, f p) +
      (∑' p : {p : Nat.Primes // x < (p.val : ℝ)}, f p.val.val) =
        ∑' p : Nat.Primes, f p.val := by
  rw [← sum_primePrefix]
  convert hf.sum_add_tsum_subtype_compl (primePrefix x) using 2
  have he : {p : Nat.Primes | x < (p.val : ℝ)} = (↑(primePrefix x) : Set Nat.Primes)ᶜ := by
    ext p
    simp [mem_primePrefix hx, not_le]
  exact congrArg (fun s : Set Nat.Primes => ∑' p : s, f p.val.val) he

private noncomputable def damped (x : ℝ) (p : ℕ) : ℝ := (p : ℝ) ^ (-sigma x)

private theorem damped_summable {x : ℝ} (hx : 3 ≤ x) :
    Summable (fun p : Nat.Primes => damped x p.val) :=
  (Real.summable_nat_rpow.mpr (by linarith [sigma_gt_one hx])).subtype Nat.Prime

private theorem damped_nonneg (x : ℝ) (p : ℕ) : 0 ≤ damped x p := by
  unfold damped
  positivity

private theorem damped_le_inv {x : ℝ} (hx : 3 ≤ x) {p : ℕ} (hp : p.Prime) :
    damped x p ≤ 1 / (p : ℝ) := by
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le)
    (by linarith [sigma_gt_one hx])

private theorem reciprocal_sub_damped_le (x : ℝ) {p : ℕ} (hp : p.Prime) :
    1 / (p : ℝ) - damped x p ≤ (Real.log (p : ℝ) / (p : ℝ)) / Real.log x := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have he := Real.add_one_le_exp (-(Real.log (p : ℝ) / Real.log x))
  have hd : damped x p = Real.exp (-(Real.log (p : ℝ) / Real.log x)) / (p : ℝ) := by
    unfold damped sigma
    rw [neg_add, add_comm, Real.rpow_add hp', Real.rpow_neg_one, div_eq_mul_inv,
      Real.rpow_def_of_pos hp']
    congr 2
    ring
  rw [hd, ← sub_div]
  calc
    _ ≤ (Real.log (p : ℝ) / Real.log x) / (p : ℝ) := by
      apply div_le_div_of_nonneg_right _ hp'.le
      linarith
    _ = _ := by ring

private theorem damped_prefix_lower :
    ∃ E : ℝ, ∀ x : ℝ, 3 ≤ x →
      Real.log (Real.log x) - E ≤ ∑ p ∈ primesUpTo x, damped x p := by
  obtain ⟨B, A, hA, hrecip⟩ := PrimeEstimates.reciprocalMertens
  obtain ⟨W, hW, hweighted⟩ := PrimeEstimates.weightedMertens
  let L := Real.log 3
  have hL : 0 < L := log_pos (x := 3) le_rfl
  refine ⟨1 + (A + W) / L - B, ?_⟩
  intro x hx
  have hl := log_pos hx
  have hLl := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx
  have h1 := (abs_le.mp (hrecip x hx)).1
  have h2 := (abs_le.mp (hweighted x hx)).2
  have h3 := Finset.sum_le_sum (fun p hp =>
    reciprocal_sub_damped_le x ((mem_primesUpTo (by linarith : 0 ≤ x)).mp hp).1)
  rw [Finset.sum_sub_distrib, ← Finset.sum_div] at h3
  have h4 : (∑ p ∈ primesUpTo x, Real.log (p : ℝ) / (p : ℝ)) / Real.log x ≤
      1 + W / Real.log x := by
    calc
      _ ≤ (Real.log x + W) / Real.log x := by gcongr; linarith
      _ = _ := by rw [add_div, div_self hl.ne']
  have h5 := div_le_div_of_nonneg_left (add_nonneg hA hW) hL hLl
  rw [add_div, add_div] at h5
  rw [add_div]
  linarith

private noncomputable def eulerTerm (s : ℂ) (p : Nat.Primes) : ℝ :=
  (-Complex.log (1 - (p.val : ℂ) ^ (-s))).re

private theorem norm_prime_cpow {x : ℝ} (v : ℝ) (p : Nat.Primes) :
    ‖(p.val : ℂ) ^ (-zetaPoint x v)‖ = damped x p.val := by
  rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re, point_re]
  rfl

private theorem eulerTerm_summable {x : ℝ} (hx : 3 ≤ x) (v : ℝ) :
    Summable (eulerTerm (zetaPoint x v)) := by
  have hp : Summable fun p : Nat.Primes => ‖(p.val : ℂ) ^ (-zetaPoint x v)‖ := by
    simpa only [norm_prime_cpow] using damped_summable hx
  exact Complex.reCLM.summable hp.of_norm.clog_one_sub.neg

private theorem norm_zeta_eq_exp {x : ℝ} (hx : 3 ≤ x) (v : ℝ) :
    ‖riemannZeta (zetaPoint x v)‖ = Real.exp (∑' p, eulerTerm (zetaPoint x v) p) := by
  have hs : 1 < (zetaPoint x v).re := by simpa using sigma_gt_one hx
  have hp : Summable fun p : Nat.Primes => ‖(p.val : ℂ) ^ (-zetaPoint x v)‖ := by
    simpa only [norm_prime_cpow] using damped_summable hx
  rw [← riemannZeta_eulerProduct_exp_log hs, Complex.norm_exp,
    Complex.re_tsum hp.of_norm.clog_one_sub.neg]
  rfl

private theorem damped_lt_one {x : ℝ} (hx : 3 ≤ x) (p : Nat.Primes) :
    damped x p.val < 1 :=
  (damped_le_inv hx p.prop).trans_lt (div_lt_one (by exact_mod_cast p.prop.pos) |>.mpr
    (by exact_mod_cast p.prop.one_lt))

private theorem damped_le_real_eulerTerm {x : ℝ} (hx : 3 ≤ x) (p : Nat.Primes) :
    damped x p.val ≤ eulerTerm (zetaPoint x 0) p := by
  have hz : zetaPoint x 0 = (sigma x : ℂ) := by simp [zetaPoint]
  have hp : (p.val : ℂ) ^ (-zetaPoint x 0) = (damped x p.val : ℂ) := by
    rw [hz, ← Complex.ofReal_neg, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow (Nat.cast_nonneg _)]
    rfl
  have hpos : 0 < 1 - damped x p.val := sub_pos.mpr (damped_lt_one hx p)
  have hlog := Real.log_le_sub_one_of_pos hpos
  unfold eulerTerm
  rw [hp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.neg_re, Complex.log_ofReal_re]
  linarith

private theorem norm_pole_at_real {x : ℝ} (hx : 3 ≤ x) :
    ‖(1 : ℂ) / (zetaPoint x 0 - 1)‖ = Real.log x := by
  have h : zetaPoint x 0 - 1 = ((1 / Real.log x : ℝ) : ℂ) := by
    simp [zetaPoint, sigma]
  rw [h, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr (log_pos hx)), one_div_one_div]

theorem primeTail : PrimeTail := by
  obtain ⟨E, hE⟩ := damped_prefix_lower
  obtain ⟨B, hB, hbound⟩ := zetaPoleBound 0 le_rfl
  let L := Real.log 3
  have hL : 0 < L := log_pos (x := 3) le_rfl
  let D := Real.log (1 + B / L)
  refine ⟨max 1 (D + E), lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro x hx
  have hLl := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx
  have he := Summable.tsum_le_tsum (damped_le_real_eulerTerm hx) (damped_summable hx)
    (eulerTerm_summable hx 0)
  have hz := norm_le_insert' (riemannZeta (zetaPoint x 0)) (1 / (zetaPoint x 0 - 1))
  rw [norm_pole_at_real hx] at hz
  have hb := hbound x 0 hx (by simp)
  have hupper : ‖riemannZeta (zetaPoint x 0)‖ ≤ Real.log x * (1 + B / L) := by
    have hm : B ≤ Real.log x * (B / L) := by
      calc
        _ = L * (B / L) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hLl (by positivity)
    nlinarith only [hz, hb, hm]
  rw [norm_zeta_eq_exp hx 0, ← Real.exp_log (log_pos hx),
    ← Real.exp_log (by positivity : 0 < 1 + B / L), ← Real.exp_add,
    Real.exp_le_exp] at hupper
  have hsplit := split_prime_sum (by linarith : 0 ≤ x) (damped x) (damped_summable hx)
  have hlower := hE x hx
  have ht : (∑' p : {p : Nat.Primes // x < (p.val : ℝ)}, damped x p.val.val) ≤ D + E := by
    change _ ≤ Real.log (Real.log x) + D at hupper
    linarith
  exact ht.trans (le_max_right ..)

private theorem eulerTerm_lower {z : ℂ} (hz : ‖z‖ < 1) :
    z.re - ‖z‖ ^ 2 / 2 ≤ (-Complex.log (1 - z)).re := by
  have hne : 1 - z ≠ 0 := by
    intro h
    have : z = 1 := (sub_eq_zero.mp h).symm
    simp [this] at hz
  have hn : 0 < ‖1 - z‖ := norm_pos_iff.mpr hne
  have hlog := Real.log_le_sub_one_of_pos (sq_pos_of_pos hn)
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_one, one_mul, Complex.conj_re, Complex.normSq_eq_norm_sq] at hlog
  rw [Complex.neg_re, Complex.log_re]
  linarith

private theorem re_prime_cpow {x v : ℝ} (p : Nat.Primes) :
    ((p.val : ℂ) ^ (-zetaPoint x v)).re =
      damped x p.val * Real.cos (v * Real.log (p.val : ℝ)) := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast p.prop.ne_zero),
    ← Complex.ofReal_natCast, ← Complex.ofReal_log hp.le, Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, point_re, point_im, zero_mul, sub_zero, add_zero]
  rw [show Real.log (p.val : ℝ) * -v = -(v * Real.log (p.val : ℝ)) by ring, Real.cos_neg]
  rw [damped, Real.rpow_def_of_pos hp]

private theorem square_majorant {x : ℝ} (hx : 3 ≤ x) (p : Nat.Primes) :
    damped x p.val ^ 2 ≤ (p.val : ℝ) ^ (-2 : ℝ) := by
  rw [damped, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  push_cast
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_le)
  linarith [sigma_gt_one hx]

theorem zetaLowerBound : ZetaLowerBound := by
  intro H
  obtain ⟨E, hE⟩ := damped_prefix_lower
  obtain ⟨B, _, hB⟩ := primeTail
  let Q := ∑' p : Nat.Primes, (p.val : ℝ) ^ (-2 : ℝ)
  refine ⟨Real.exp (-(E + H + B + Q / 2)), Real.exp_pos _, ?_⟩
  intro x v hx hv
  let f := fun p : ℕ => damped x p * Real.cos (v * Real.log (p : ℝ))
  have hf : Summable (fun p : Nat.Primes => f p.val) := by
    apply (damped_summable hx).of_norm_bounded
    intro p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (damped_nonneg x _)]
    exact mul_le_of_le_one_right (damped_nonneg x _) (Real.abs_cos_le_one _)
  have hsq : Summable (fun p : Nat.Primes => damped x p.val ^ 2) :=
    ((Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).subtype Nat.Prime
      ).of_nonneg_of_le (fun _ => sq_nonneg _) (square_majorant hx)
  have hq : (∑' p : Nat.Primes, damped x p.val ^ 2) ≤ Q :=
    hsq.tsum_le_tsum (square_majorant hx)
      ((Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).subtype Nat.Prime)
  have he := (hf.sub (hsq.div_const 2)).tsum_le_tsum (g := eulerTerm (zetaPoint x v))
    (fun p => by
      simpa only [Pi.sub_apply, re_prime_cpow, norm_prime_cpow, f, eulerTerm] using
        eulerTerm_lower ((norm_prime_cpow v p).trans_lt (damped_lt_one hx p)))
    (eulerTerm_summable hx v)
  rw [Summable.tsum_sub hf (hsq.div_const 2), tsum_div_const] at he
  have hfull := split_prime_sum (by linarith : 0 ≤ x) f hf
  have htail : -B ≤ ∑' p : {p : Nat.Primes // x < (p.val : ℝ)}, f p.val.val := by
    have hs := ((damped_summable hx).subtype (fun p : Nat.Primes => x < (p.val : ℝ))).neg
    have h := hs.tsum_le_tsum (g := fun p : {p : Nat.Primes // x < (p.val : ℝ)} => f p.val.val)
      (fun p => by
        exact neg_le_of_abs_le (by
          rw [abs_mul, abs_of_nonneg (damped_nonneg x _)]
          exact mul_le_of_le_one_right (damped_nonneg x _) (Real.abs_cos_le_one _)))
      (hf.subtype _)
    rw [tsum_neg] at h
    simp only [Function.comp_apply] at h
    have := hB x hx
    change (∑' p : {p : Nat.Primes // x < (p.val : ℝ)}, damped x p.val.val) ≤ B at this
    linarith
  have hprefix : Real.log (Real.log x) - E - H ≤ ∑ p ∈ primesUpTo x, f p := by
    have h := Finset.sum_le_sum (s := primesUpTo x) (f := fun p => damped x p - f p)
      (g := fun p => (1 - Real.cos (v * Real.log (p : ℝ))) / (p : ℝ)) (fun p hp => by
        have hp' := (mem_primesUpTo (by linarith : 0 ≤ x)).mp hp
        dsimp [f]
        rw [← mul_one_sub, div_eq_inv_mul, ← one_div]
        exact mul_le_mul_of_nonneg_right (damped_le_inv hx hp'.1)
          (sub_nonneg.mpr (Real.cos_le_one _)))
    rw [Finset.sum_sub_distrib] at h
    change _ ≤ cosineSum x v at h
    linarith [hE x hx]
  rw [norm_zeta_eq_exp hx v, ← Real.exp_log (log_pos hx), ← Real.exp_add, Real.exp_le_exp]
  linarith

open BalancedColour.Specs (primePool colourDistance IsBalanced)
open ColourBlock.Specs (cosineWeight discrepancy)

private theorem primePool_eq {N : ℕ} {α : ℝ} (hx : 0 ≤ (N : ℝ) ^ α) (D : Finset ℕ) :
    primePool N α D = primesUpTo ((N : ℝ) ^ α) \ D := by
  ext p
  rw [Finset.mem_sdiff, mem_primesUpTo hx]
  simp only [primePool, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
    Nat.le_floor_iff hx]
  tauto

private noncomputable def cosineMass (v : ℝ) (p : ℕ) : ℝ :=
  (1 - Real.cos (v * Real.log (p : ℝ))) / (p : ℝ)

private theorem cosineMass_nonneg (v : ℝ) (p : ℕ) : 0 ≤ cosineMass v p :=
  div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (Nat.cast_nonneg _)

private theorem phase_norm_sq (u : ℝ) :
    ‖Complex.exp ((-u : ℝ) * Complex.I) - 1‖ ^ 2 = 2 * (1 - Real.cos u) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one]
  simp only [map_one, mul_one, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
    Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  ring

/-- At time zero the distance squared is the reciprocal mass of the pure log phase. -/
theorem zeroTimeDistanceSq {P : Finset ℕ} {k : ℕ} (colour : P → Fin k)
    (i : Fin k) (y : P → ℝ) (v : ℝ) :
    colourDistance colour i y 0 v ^ 2 =
      ∑ p ∈ Finset.univ.filter (fun p : P => colour p = i),
        ‖Complex.exp (((v * Real.log (p.val : ℝ) : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 /
          (p.val : ℝ) := by
  classical
  rw [colourDistance, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity))]
  apply Finset.sum_congr rfl
  intro p _
  simp only [zero_mul, zero_sub, phase_norm_sq]
  rw [← neg_neg (v * Real.log (p.val : ℝ)), phase_norm_sq, Real.cos_neg]

private theorem colourDistance_sq {P : Finset ℕ} {k : ℕ} (colour : P → Fin k)
    (i : Fin k) (v : ℝ) :
    colourDistance colour i (fun _ => 0) 0 v ^ 2 =
      2 * ∑ p : P, (cosineMass v p.val) * (if colour p = i then 1 else 0) := by
  classical
  rw [colourDistance, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity)),
    Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : colour p = i
  · simp only [hp, ite_true, mul_one, zero_mul, zero_sub]
    rw [phase_norm_sq, cosineMass]
    ring
  · simp [hp]

theorem colourTransfer : ColourTransfer := by
  intro d k N α R T C A K D _ _ hx _ hR a colour hbal i v hv hdist
  classical
  let P := primePool N α D
  let x := (N : ℝ) ^ α
  have hk : 0 < (k : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hdis := (abs_le.mp (hbal.2.2 T i v hv)).1
  change -K T ≤ discrepancy colour i (cosineWeight v) at hdis
  rw [discrepancy] at hdis
  change -K T ≤ (∑ p : P, cosineMass v p.val * (if colour p = i then 1 else 0)) -
    (1 / (k : ℝ)) * ∑ p : P, cosineMass v p.val at hdis
  rw [colourDistance_sq] at hdist
  have hshare : (∑ p : P, cosineMass v p.val) / (k : ℝ) ≤ C / 2 + K T := by
    rw [div_eq_inv_mul, ← one_div]
    linarith
  have hP : (∑ p : P, cosineMass v p.val) = ∑ p ∈ primesUpTo x \ D, cosineMass v p := by
    change (∑ p ∈ P.attach, cosineMass v p.val) = _
    rw [Finset.sum_attach]
    change (∑ p ∈ primePool N α D, cosineMass v p) = _
    rw [primePool_eq (by linarith : 0 ≤ x)]
  rw [hP, div_le_iff₀ hk] at hshare
  have hsplit := Finset.sum_sdiff (f := cosineMass v)
    (Finset.inter_subset_left (s₁ := primesUpTo x) (s₂ := D))
  rw [show primesUpTo x \ (primesUpTo x ∩ D) = primesUpTo x \ D by
    ext p; simp] at hsplit
  have hdiscard : ∑ p ∈ primesUpTo x ∩ D, cosineMass v p ≤ 2 * R := by
    calc
      _ ≤ ∑ p ∈ D, cosineMass v p :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun p _ _ => cosineMass_nonneg v p)
      _ ≤ ∑ p ∈ D, 2 * ((1 : ℝ) / p) := by
        apply Finset.sum_le_sum
        intro p _
        rw [cosineMass, ← mul_div_assoc, mul_one]
        exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (v * Real.log p)])
          (Nat.cast_nonneg p)
      _ ≤ _ := by rw [← Finset.mul_sum]; linarith
  change ∑ p ∈ primesUpTo x, cosineMass v p ≤ _
  nlinarith only [hsplit, hshare, hdiscard]

theorem frequencySeparation : Specs.FrequencySeparation := by
  intro d k α R T C hd hk hα hα' C₀ K
  by_cases hT : 0 ≤ T
  swap
  · refine ⟨1, zero_lt_one, 2, le_rfl, ?_⟩
    intro N hN D hD hR a colour hbal i v hv hdist
    exact (hT ((abs_nonneg v).trans hv)).elim
  obtain ⟨B, hB, hbound⟩ := zetaPoleBound T hT
  obtain ⟨c, hc, hlower⟩ := zetaLowerBound ((k : ℝ) * (C / 2 + K T) + 2 * R)
  let L := max (Real.log 3) (2 * B / c)
  obtain ⟨n, hn⟩ := exists_nat_ge (Real.exp (L / α))
  refine ⟨2 / c / α, by positivity, max 2 n, le_max_left .., ?_⟩
  intro N hN D hD hR a colour hbal i v hv hdist
  have hN2 : 2 ≤ N := (le_max_left ..).trans hN
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let x := (N : ℝ) ^ α
  have hxp : 0 < x := Real.rpow_pos_of_pos hNp _
  have hlogx : Real.log x = α * Real.log (N : ℝ) := Real.log_rpow hNp _
  have hL : L ≤ Real.log x := by
    have hreal : Real.exp (L / α) ≤ (N : ℝ) :=
      hn.trans (by exact_mod_cast ((le_max_right 2 n).trans hN))
    have h := Real.log_le_log (Real.exp_pos _) hreal
    rw [Real.log_exp] at h
    rw [hlogx, mul_comm]
    exact (div_le_iff₀ hα).mp h
  have hx : 3 ≤ x := (Real.log_le_log_iff (by norm_num) hxp).mp
    ((le_max_left ..).trans hL)
  have hcos := colourTransfer hα hα' hx hD hR hbal i v hv hdist
  have hlow := hlower x v hx hcos
  have hpole := hbound x v hx hv
  let s := zetaPoint x v
  have hs : s - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have hr := congrArg Complex.re h
    change (zetaPoint x v).re = (1 : ℂ).re at hr
    rw [point_re, Complex.one_re] at hr
    linarith [sigma_gt_one hx]
  have hnorm := norm_le_insert' (riemannZeta s) (1 / (s - 1))
  change ‖riemannZeta s - 1 / (s - 1)‖ ≤ B at hpole
  change c * Real.log x ≤ ‖riemannZeta s‖ at hlow
  have hBsmall : 2 * B ≤ Real.log x * c := (div_le_iff₀ hc).mp ((le_max_right ..).trans hL)
  have hinv : (c / 2) * Real.log x ≤ 1 / ‖s - 1‖ := by
    rw [norm_div, norm_one] at hnorm
    nlinarith only [hBsmall, hpole, hlow, hnorm]
  have him : |v| ≤ ‖s - 1‖ := by
    simpa [s, Complex.sub_im] using Complex.abs_im_le_norm (s - 1)
  have hprod := (le_div_iff₀ (norm_pos_iff.mpr hs)).mp hinv
  have hprod' : ((c / 2) * Real.log x) * |v| ≤ 1 :=
    (mul_le_mul_of_nonneg_left him (by positivity [log_pos hx])).trans hprod
  apply (le_div_iff₀ hlogN).mpr
  apply (le_div_iff₀ hα).mpr
  apply (le_div_iff₀ hc).mpr
  rw [hlogx] at hprod'
  nlinarith only [hprod']

end ArithmeticShiftLaws.FrequencySeparation
