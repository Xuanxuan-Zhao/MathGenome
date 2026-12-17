import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.EulerDistance
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open scoped BigOperators
open Filter MeasureTheory

namespace ComplexShiftLimits

open EulerDistanceSpec

noncomputable section

private theorem weight_nonneg (s : ℝ) (n : ℕ) : 0 ≤ primeWeight s n :=
  Real.rpow_nonneg n.cast_nonneg _

private theorem weight_summable {s : ℝ} (hs : 1 < s) : Summable (primeWeight s) :=
  Real.summable_nat_rpow.mpr (by linarith)

private theorem twisted_norm (v : ShiftSpec.Phase) (t : ℝ) (n : ℕ) :
    ‖twistedValue v t n‖ = 1 := by
  simp [twistedValue]

private def phaseSummand (v : ShiftSpec.Phase) (s t : ℝ) (hs : 1 < s) : ℕ →*₀ ℂ where
  toFun n := twistedValue v t n * (primeWeight s n : ℂ)
  map_zero' := by simp [primeWeight, Real.zero_rpow (show -s ≠ 0 by linarith)]
  map_one' := by simp [twistedValue, primeWeight]
  map_mul' a b := by
    by_cases ha : a = 0
    · subst a
      simp [primeWeight, Real.zero_rpow (show -s ≠ 0 by linarith)]
    by_cases hb : b = 0
    · subst b
      simp [primeWeight, Real.zero_rpow (show -s ≠ 0 by linarith)]
    have ha' := Nat.pos_of_ne_zero ha
    have hb' := Nat.pos_of_ne_zero hb
    simp only [twistedValue, ShiftLimits.Phase.map_mul _ ha' hb', Circle.coe_mul,
      primeWeight, Nat.cast_mul, Real.mul_rpow a.cast_nonneg b.cast_nonneg,
      Complex.ofReal_mul, mul_div_mul_comm]
    ring

private theorem phaseSummand_norm (v : ShiftSpec.Phase) {s : ℝ} (t : ℝ) (hs : 1 < s) (n : ℕ) :
    ‖phaseSummand v s t hs n‖ = primeWeight s n := by
  change ‖twistedValue v t n * (primeWeight s n : ℂ)‖ = _
  rw [norm_mul, twisted_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (weight_nonneg s n)]

private theorem series_eq_tsum (v : ShiftSpec.Phase) {s : ℝ} (t : ℝ) (hs : 1 < s) :
    phaseSeries v s t = ∑' n, phaseSummand v s t hs n := by
  unfold phaseSeries
  congr 1
  funext n
  split_ifs with h
  · subst n
    rw [map_zero]
  · rfl

/-- The circle twist and real weight give the usual complex Dirichlet summand. -/
theorem phaseSeries_eq_dirichletSeries (v : ShiftSpec.Phase) {s : ℝ} (t : ℝ) (hs : 1 < s) :
    phaseSeries v s t = ∑' n : ℕ, (v n : ℂ) * (n : ℂ) ^ (-(s + t * Complex.I)) := by
  have hs' : 1 < (s + t * Complex.I : ℂ).re := by simpa using hs
  rw [series_eq_tsum v t hs]
  congr 1
  funext n
  by_cases hn : n = 0
  · subst n
    rw [map_zero, Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr
      (Complex.ne_zero_of_one_lt_re hs')), mul_zero]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  change (v n : ℂ) / (↑(Circle.exp (t * Real.log (n : ℝ))) : ℂ) *
    (((n : ℝ) ^ (-s) : ℝ) : ℂ) = _
  rw [Complex.ofReal_cpow n.cast_nonneg, Complex.ofReal_neg, Complex.ofReal_natCast,
    Complex.cpow_def_of_ne_zero hn', Complex.cpow_def_of_ne_zero hn', Circle.coe_exp,
    ← Complex.ofReal_natCast, ← Complex.ofReal_log n.cast_nonneg, Complex.ofReal_mul]
  rw [show (Real.log (n : ℝ) : ℂ) * (-(s + t * Complex.I)) =
      Real.log (n : ℝ) * (-(s : ℂ)) -
        (t * (Real.log (n : ℝ) : ℂ)) * Complex.I by ring, Complex.exp_sub]
  ring

/-- Specialization to the Riemann zeta function for use in frequency separation. -/
theorem phaseSeries_one_eq_zeta {s : ℝ} (t : ℝ) (hs : 1 < s) :
    phaseSeries 1 s t = riemannZeta (s + t * Complex.I) := by
  have hs' : 1 < (s + t * Complex.I : ℂ).re := by simpa using hs
  rw [phaseSeries_eq_dirichletSeries 1 t hs, ← tsum_riemannZetaSummand hs']
  congr 1
  funext n
  change (↑((1 : ShiftSpec.Phase) n) : ℂ) * (n : ℂ) ^ (-(s + t * Complex.I)) =
    (n : ℂ) ^ (-(s + t * Complex.I))
  simp

private theorem zeta_eq_real_tsum {s : ℝ} (hs : 1 < s) :
    riemannZeta (s : ℂ) = ((∑' n : ℕ, primeWeight s n : ℝ) : ℂ) := by
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  rw [← tsum_riemannZetaSummand hs', Complex.ofReal_tsum]
  congr 1
  funext n
  change (n : ℂ) ^ (-(s : ℂ)) = _
  rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow n.cast_nonneg]
  rfl

private theorem zeta_integral_bounds {s : ℝ} (hs : 1 < s) :
    (s - 1)⁻¹ ≤ (riemannZeta (s : ℂ)).re ∧
      (riemannZeta (s : ℂ)).re ≤ 1 + (s - 1)⁻¹ := by
  have ha : AntitoneOn (fun y : ℝ ↦ y ^ (-s)) (Set.Ici (1 : ℝ)) := by
    intro a ha b _ hab
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ha) hab (by linarith)
  have hn : ∀ y ∈ Set.Ioi (1 : ℝ), 0 ≤ y ^ (-s) := fun y hy ↦
    Real.rpow_nonneg (zero_le_one.trans (le_of_lt hy)) _
  have hint : IntegrableOn (fun y : ℝ ↦ y ^ (-s)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith)
  have heq : (∫ y : ℝ in Set.Ioi 1, y ^ (-s)) = (s - 1)⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -s < -1) zero_lt_one, Real.one_rpow]
    rw [show -s + 1 = -(s - 1) by ring, div_neg, neg_div, neg_neg, one_div]
  have hsum := weight_summable hs
  have ha' : AntitoneOn (fun y : ℝ ↦ y ^ (-s)) (Set.Ici ((1 : ℕ) : ℝ)) := by
    simpa only [Nat.cast_one] using ha
  have hn' : ∀ y ∈ Set.Ioi ((1 : ℕ) : ℝ), 0 ≤ y ^ (-s) := by
    simpa only [Nat.cast_one] using hn
  have hlo := ha'.integral_le_tsum_comp_add 1 hsum hn'
  have hint' : IntegrableOn (fun y : ℝ ↦ y ^ (-s)) (Set.Ioi ((1 : ℕ) : ℝ)) := by
    simpa only [Nat.cast_one] using hint
  have hup := ha'.tsum_comp_add_le_integral 1 hint' hn'
  simp only [Nat.cast_one] at hlo hup
  rw [heq] at hlo hup
  have hshift : Summable (fun n : ℕ ↦ primeWeight s (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  rw [zeta_eq_real_tsum hs, Complex.ofReal_re, hsum.tsum_eq_zero_add]
  have hz : primeWeight s 0 = 0 := by
    simp [primeWeight, Real.zero_rpow (show -s ≠ 0 by linarith)]
  rw [hz, zero_add]
  constructor
  · simpa [primeWeight] using hlo
  · rw [hshift.tsum_eq_zero_add]
    simpa [primeWeight, Nat.add_assoc] using add_le_add_left hup 1

private theorem log_pos_of_three_le {x : ℝ} (hx : 3 ≤ x) : 0 < Real.log x :=
  Real.log_pos (by linarith)

private theorem sigma_gt_one {x : ℝ} (hx : 3 ≤ x) : 1 < sigma x :=
  lt_add_of_pos_right _ (inv_pos.mpr (log_pos_of_three_le hx))

theorem zetaComparison : zetaComparisonStatement := by
  refine ⟨1 + (Real.log 3)⁻¹, by positivity, fun x hx ↦ ?_⟩
  have h := zeta_integral_bounds (sigma_gt_one hx)
  rw [sigma, add_sub_cancel_left, inv_inv] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have hlog : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hc : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [add_mul, one_mul]
  have : 1 ≤ (Real.log 3)⁻¹ * Real.log x := by
    rw [← div_eq_inv_mul, le_div_iff₀ hc, one_mul]
    exact hlog
  linarith

private theorem zeta_phaseSeries {s : ℝ} (hs : 1 < s) :
    phaseSeries 1 s 0 = riemannZeta (s : ℂ) := by
  simpa using phaseSeries_one_eq_zeta 0 hs

private theorem prime_weight_le_inv {s : ℝ} (hs : 1 ≤ s) (p : Nat.Primes) :
    primeWeight s p ≤ 1 / ((p : ℕ) : ℝ) := by
  have hp : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_lt.le
  calc
    _ ≤ ((p : ℕ) : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hp (by linarith)
    _ = _ := by rw [Real.rpow_neg_one, one_div]

private theorem logTaylor_bound {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖-Complex.log (1 - z) - z‖ ≤ ‖z‖ ^ 2 := by
  have h := Complex.norm_log_one_add_sub_self_le (z := -z) (by simpa using
    (show ‖z‖ < 1 by linarith))
  simp only [norm_neg, sub_neg_eq_add, ← sub_eq_add_neg] at h
  rw [show -Complex.log (1 - z) - z = -(Complex.log (1 - z) + z) by ring, norm_neg]
  refine h.trans ?_
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ (by linarith)]
    linarith
  calc
    _ ≤ ‖z‖ ^ 2 * 2 / 2 := by gcongr
    _ = _ := by ring

private def squareBound : ℝ := ∑' p : Nat.Primes, primeWeight 2 p

private theorem squareBound_nonneg : 0 ≤ squareBound :=
  tsum_nonneg fun p ↦ weight_nonneg 2 p

/-- A single uniform error suffices throughout the real half-line above one. -/
private theorem log_norm_series (v : ShiftSpec.Phase) {s : ℝ} (t : ℝ) (hs : 1 < s) :
    phaseSeries v s t ≠ 0 ∧
    |Real.log ‖phaseSeries v s t‖ -
      (∑' p : Nat.Primes, (phaseSummand v s t hs p).re)| ≤ squareBound := by
  let f := phaseSummand v s t hs
  have hn : Summable (fun n ↦ ‖f n‖) := by
    simpa only [f, phaseSummand_norm] using weight_summable hs
  have he := EulerProduct.exp_tsum_primes_log_eq_tsum hn
  rw [series_eq_tsum v t hs, ← he]
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [Complex.norm_exp, Real.log_exp]
  have hl : Summable (fun p : Nat.Primes ↦ -Complex.log (1 - f p)) :=
    hn.of_norm.clog_one_sub.neg.subtype Nat.Prime
  have hf : Summable (fun p : Nat.Primes ↦ f p) := hn.of_norm.subtype Nat.Prime
  have hr (a : Nat.Primes → ℂ) (ha : Summable a) :
      (∑' p, a p).re = ∑' p, (a p).re := Complex.reCLM.map_tsum ha
  rw [← hr _ hf, ← Complex.sub_re, ← hl.tsum_sub hf]
  refine (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm ?_).trans ?_)
  · exact (hl.sub hf).norm
  · have hq := (weight_summable (show (1 : ℝ) < 2 by norm_num)).subtype Nat.Prime
    apply Summable.tsum_le_tsum _ (hl.sub hf).norm hq
    intro p
    have hp : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
    have hsmall : ‖f p‖ ≤ 1 / 2 := by
      rw [phaseSummand_norm]
      exact (prime_weight_le_inv hs.le p).trans (one_div_le_one_div_of_le (by norm_num) hp)
    refine (logTaylor_bound hsmall).trans ?_
    rw [phaseSummand_norm]
    change (((p : ℕ) : ℝ) ^ (-s)) ^ (2 : ℕ) ≤ ((p : ℕ) : ℝ) ^ (-(2 : ℝ))
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)

private theorem zeta_re_pos {s : ℝ} (hs : 1 < s) : 0 < (riemannZeta (s : ℂ)).re :=
  (inv_pos.mpr (sub_pos.mpr hs)).trans_le (zeta_integral_bounds hs).1

private theorem log_zeta_estimate {s : ℝ} (hs : 1 < s) :
    |Real.log (riemannZeta (s : ℂ)).re -
      (∑' p : Nat.Primes, primeWeight s p)| ≤ squareBound := by
  have h := (log_norm_series 1 0 hs).2
  rw [zeta_phaseSeries hs, zeta_eq_real_tsum hs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg (weight_nonneg s))] at h
  rw [zeta_eq_real_tsum hs, Complex.ofReal_re]
  have he : (fun p : Nat.Primes ↦ (phaseSummand 1 s 0 hs p).re) =
      (fun p : Nat.Primes ↦ primeWeight s p) := by
    funext p
    change (twistedValue 1 0 p * (primeWeight s p : ℂ)).re = _
    simp [twistedValue, ShiftSpec.twist, ShiftLimits.Phase.twist, ShiftLimits.Phase.ofFun]
  rwa [he] at h

private theorem defect_nonneg (v : ShiftSpec.Phase) (t : ℝ) (n : ℕ) :
    0 ≤ 1 - (twistedValue v t n).re := by
  have h := Complex.re_le_norm (twistedValue v t n)
  rw [twisted_norm] at h
  linarith

private theorem defect_le_two (v : ShiftSpec.Phase) (t : ℝ) (n : ℕ) :
    1 - (twistedValue v t n).re ≤ 2 := by
  have h := (abs_le.mp (Complex.abs_re_le_norm (twistedValue v t n))).1
  rw [twisted_norm] at h
  linarith

theorem logarithmicEulerEstimate : logarithmicEulerEstimateStatement := by
  refine ⟨2 * squareBound, by positivity [squareBound_nonneg], fun x hx v t ↦ ?_⟩
  let s := sigma x
  have hs : 1 < s := sigma_gt_one hx
  obtain ⟨hn, hF⟩ := log_norm_series v t hs
  have hZ := log_zeta_estimate hs
  have hw : Summable (fun p : Nat.Primes ↦ primeWeight s p) :=
    (weight_summable hs).subtype Nat.Prime
  have hf : Summable (fun p : Nat.Primes ↦ (phaseSummand v s t hs p).re) := by
    apply Summable.of_norm_bounded hw
    intro p
    simpa only [phaseSummand_norm, Real.norm_eq_abs] using
      Complex.abs_re_le_norm (phaseSummand v s t hs p)
  have he (p : Nat.Primes) :
      primeDefect v s t p = primeWeight s p - (phaseSummand v s t hs p).re := by
    change _ = _ - (twistedValue v t p * (primeWeight s p : ℂ)).re
    simp [primeDefect, Complex.mul_re, sub_mul]
  change _ ∧ Summable (primeDefect v s t) ∧
    |Real.log ((riemannZeta (s : ℂ)).re / ‖phaseSeries v s t‖) -
      (∑' p : Nat.Primes, primeDefect v s t p)| ≤ _
  have hd : primeDefect v s t = _ := funext he
  refine ⟨hn, hd ▸ hw.sub hf, ?_⟩
  rw [hd, hw.tsum_sub hf, Real.log_div (zeta_re_pos hs).ne' (norm_pos_iff.mpr hn).ne']
  rcases abs_le.mp hZ with ⟨hZl, hZu⟩
  rcases abs_le.mp hF with ⟨hFl, hFu⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem weight_split (s r : ℝ) (p : Nat.Primes) :
    primeWeight (s + r) p =
      primeWeight s p * Real.exp (-r * Real.log ((p : ℕ) : ℝ)) := by
  have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
  unfold primeWeight
  rw [neg_add, Real.rpow_add hp, Real.rpow_def_of_pos hp]
  rw [Real.rpow_def_of_pos hp (-r), mul_comm (-r)]

theorem primeTail : primeTailStatement := by
  obtain ⟨b, hb, hbnd⟩ := zetaComparison
  let K := max 0 (Real.log (2 * b) + 2 * squareBound)
  let a := 1 - Real.exp (-1)
  have ha : 0 < a := by
    dsimp [a]
    rw [sub_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  refine ⟨K / a, div_nonneg (le_max_left _ _) ha.le, fun x hx ↦ ?_⟩
  let s := sigma x
  let r := (Real.log x)⁻¹
  have hL := log_pos_of_three_le hx
  have hr : 0 < r := inv_pos.mpr hL
  have hs : 1 < s := sigma_gt_one hx
  have hsr : 1 < s + r := by linarith
  have hZs := log_zeta_estimate hs
  have hZsr := log_zeta_estimate hsr
  have hratio : (riemannZeta (s : ℂ)).re ≤ (2 * b) * (riemannZeta ((s + r : ℝ) : ℂ)).re := by
    have hlo := (zeta_integral_bounds hsr).1
    have hh : (s + r - 1)⁻¹ = Real.log x / 2 := by
      dsimp [s, r, sigma]
      rw [show 1 + (Real.log x)⁻¹ + (Real.log x)⁻¹ - 1 = 2 * (Real.log x)⁻¹ by ring,
        mul_inv, inv_inv]
      ring
    rw [hh] at hlo
    calc
      _ ≤ b * Real.log x := (hbnd x hx).2
      _ = (2 * b) * (Real.log x / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
  have hlogs : Real.log (riemannZeta (s : ℂ)).re -
      Real.log (riemannZeta ((s + r : ℝ) : ℂ)).re ≤ Real.log (2 * b) := by
    rw [← Real.log_div (zeta_re_pos hs).ne' (zeta_re_pos hsr).ne']
    exact Real.log_le_log (div_pos (zeta_re_pos hs) (zeta_re_pos hsr))
      ((div_le_iff₀ (zeta_re_pos hsr)).mpr hratio)
  have hw : Summable (fun p : Nat.Primes ↦ primeWeight s p) :=
    (weight_summable hs).subtype Nat.Prime
  have hwr : Summable (fun p : Nat.Primes ↦ primeWeight (s + r) p) :=
    (weight_summable hsr).subtype Nat.Prime
  let tail : Nat.Primes → ℝ := fun p ↦
    if x < ((p : ℕ) : ℝ) then primeWeight s p else 0
  have ht : Summable tail := by
    apply Summable.of_nonneg_of_le _ _ hw
    · intro p
      dsimp [tail]
      split <;> simp [weight_nonneg]
    · intro p
      dsimp [tail]
      split <;> simp [weight_nonneg]
  have hpoint (p : Nat.Primes) : a * tail p ≤ primeWeight s p - primeWeight (s + r) p := by
    have hp : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_lt.le
    dsimp only [tail]
    split_ifs with h
    · have hh : 1 ≤ r * Real.log ((p : ℕ) : ℝ) := by
        have hlog := Real.log_le_log (by linarith : 0 < x) h.le
        calc
          1 = r * Real.log x := (inv_mul_cancel₀ hL.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hlog hr.le
      have hExp : Real.exp (-r * Real.log ((p : ℕ) : ℝ)) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [weight_split, ← mul_one_sub]
      rw [mul_comm (primeWeight s p)]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left hExp 1) (weight_nonneg s p)
    · rw [mul_zero, sub_nonneg]
      exact Real.rpow_le_rpow_of_exponent_le hp (by linarith)
  have htbd := (ht.mul_left a).tsum_le_tsum hpoint (hw.sub hwr)
  rw [tsum_mul_left, hw.tsum_sub hwr] at htbd
  apply (le_div_iff₀ ha).mpr
  rw [mul_comm]
  exact htbd.trans (le_trans (by linarith [(abs_le.mp hZs).1, (abs_le.mp hZsr).2])
    (le_max_right _ _))

private theorem squared_distance (v : ShiftSpec.Phase) (t : ℝ) (n : ℕ) :
    ‖(v n : ℂ) - (ShiftSpec.twist t n : ℂ)‖ ^ 2 = 2 * (1 - (twistedValue v t n).re) := by
  let z := twistedValue v t n
  let w := (ShiftSpec.twist t n : ℂ)
  have hw : ‖w‖ = 1 := Circle.norm_coe _
  have hw0 : w ≠ 0 := norm_pos_iff.mp (hw ▸ zero_lt_one)
  have he : (v n : ℂ) - w = (z - 1) * w := by
    dsimp [z, twistedValue]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hw0]
  change ‖(v n : ℂ) - w‖ ^ 2 = 2 * (1 - z.re)
  rw [he, norm_mul, hw, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
  rw [Complex.normSq_eq_norm_sq, twisted_norm]
  simp
  ring

private theorem weight_lower {x : ℝ} (hx : 3 ≤ x) (p : Nat.Primes)
    (hp : ((p : ℕ) : ℝ) ≤ x) :
    Real.exp (-1) * (1 / ((p : ℕ) : ℝ)) ≤ primeWeight (sigma x) p := by
  have hlog := Real.log_le_log (by exact_mod_cast p.prop.pos : (0 : ℝ) < ((p : ℕ) : ℝ)) hp
  have hL := log_pos_of_three_le hx
  have h : (Real.log x)⁻¹ * Real.log ((p : ℕ) : ℝ) ≤ 1 := by
    rw [← div_eq_inv_mul, div_le_iff₀ hL, one_mul]
    exact hlog
  have hExp : Real.exp (-1) ≤ Real.exp (-(Real.log x)⁻¹ * Real.log ((p : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [sigma, weight_split]
  simp only [primeWeight, Real.rpow_neg_one, one_div] at *
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hExp (by positivity)

private theorem defect_distance_bounds {x : ℝ} (hx : 3 ≤ x) (v : ShiftSpec.Phase) (t : ℝ)
    {T : ℝ} (hT : (∑' p : Nat.Primes,
      if x < ((p : ℕ) : ℝ) then primeWeight (sigma x) p else 0) ≤ T)
    (hd : Summable (primeDefect v (sigma x) t)) :
    Real.exp (-1) * (ShiftSpec.delta ⌊x⌋₊ v (ShiftSpec.twist t) / 2) ≤
      (∑' p : Nat.Primes, primeDefect v (sigma x) t p) ∧
    (∑' p : Nat.Primes, primeDefect v (sigma x) t p) ≤
      ShiftSpec.delta ⌊x⌋₊ v (ShiftSpec.twist t) / 2 + 2 * T := by
  classical
  let P : Finset Nat.Primes := (Finset.Icc 1 ⌊x⌋₊).subtype Nat.Prime
  let f := primeDefect v (sigma x) t
  let g : Nat.Primes → ℝ := fun p ↦ (1 - (twistedValue v t p).re) / ((p : ℕ) : ℝ)
  have hP (p : Nat.Primes) : p ∈ P ↔ ((p : ℕ) : ℝ) ≤ x := by
    have hm : p ∈ P ↔ (p : ℕ) ∈ Finset.Icc 1 ⌊x⌋₊ :=
      Finset.mem_subtype (p := Nat.Prime) (a := (p : {n : ℕ // n.Prime}))
    rw [hm, Finset.mem_Icc, and_iff_right p.prop.one_lt.le,
      Nat.le_floor_iff (by linarith : 0 ≤ x)]
  have hg : ∑ p ∈ P, g p = ShiftSpec.delta ⌊x⌋₊ v (ShiftSpec.twist t) / 2 := by
    have hs : ∑ p ∈ P, g p = ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
        (1 - (twistedValue v t p).re) / (p : ℝ) :=
      Finset.sum_subtype_eq_sum_filter (s := Finset.Icc 1 ⌊x⌋₊) (p := Nat.Prime)
        (fun p : ℕ ↦ (1 - (twistedValue v t p).re) / (p : ℝ))
    rw [hs]
    change _ = (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
      ‖(v p : ℂ) - (ShiftSpec.twist t p : ℂ)‖ ^ 2 / (p : ℝ)) / 2
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p _
    rw [squared_distance]
    ring
  have hlow : Real.exp (-1) * (∑ p ∈ P, g p) ≤ ∑ p ∈ P, f p := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    calc
      _ = (1 - (twistedValue v t p).re) * (Real.exp (-1) * (1 / ((p : ℕ) : ℝ))) := by
        dsimp [g]
        ring
      _ ≤ f p := mul_le_mul_of_nonneg_left (weight_lower hx p ((hP p).mp hp)) (defect_nonneg v t p)
  have hupp : (∑ p ∈ P, f p) ≤ ∑ p ∈ P, g p := by
    apply Finset.sum_le_sum
    intro p _
    rw [show g p = (1 - (twistedValue v t p).re) * (1 / ((p : ℕ) : ℝ)) by
      simp [g, div_eq_mul_inv]]
    exact mul_le_mul_of_nonneg_left (prime_weight_le_inv (sigma_gt_one hx).le p) (defect_nonneg v t p)
  let Q : Set Nat.Primes := (P : Set Nat.Primes)ᶜ
  have htail : (∑' p : Q, f p) ≤ 2 * T := by
    let w : Nat.Primes → ℝ := fun p ↦ primeWeight (sigma x) p
    have hw : Summable w := (weight_summable (sigma_gt_one hx)).subtype Nat.Prime
    have htw : (∑' p : Q, w p) ≤ T := by
      rw [tsum_subtype]
      convert hT using 1
      congr 1
      funext p
      have hp : p ∈ Q ↔ x < ((p : ℕ) : ℝ) := by
        change p ∉ P ↔ _
        rw [hP, not_le]
      simp [Set.indicator, hp, w]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left htw (by norm_num))
    rw [← tsum_mul_left]
    exact (hd.subtype _).tsum_le_tsum (fun p ↦
      mul_le_mul_of_nonneg_right (defect_le_two v t p) (weight_nonneg _ _))
      ((hw.subtype _).mul_left 2)
  rw [← hg]
  exact ⟨hlow.trans (hd.sum_le_tsum P (fun p _ ↦
    mul_nonneg (defect_nonneg v t p) (weight_nonneg _ _))),
    (hd.sum_add_tsum_compl (s := P)).symm.le.trans (add_le_add hupp htail)⟩

theorem distanceSeriesComparison : distanceSeriesComparisonStatement := by
  obtain ⟨B, hB, hlog⟩ := logarithmicEulerEstimate
  obtain ⟨T, hT, htail⟩ := primeTail
  obtain ⟨b, hb, hzb⟩ := zetaComparison
  constructor
  · intro D _hD
    let K := D / 2 + 2 * T + B
    refine ⟨(Real.exp K)⁻¹, by positivity, fun x hx v t hD ↦ ?_⟩
    obtain ⟨hn, hd, he⟩ := hlog x hx v t
    have hh := (defect_distance_bounds hx v t (htail x hx) hd).2
    have hu : Real.log ((riemannZeta (sigma x : ℂ)).re / ‖phaseSeries v (sigma x) t‖) ≤ K := by
      dsimp [K]
      linarith [(abs_le.mp he).2]
    have hF : 0 < ‖phaseSeries v (sigma x) t‖ := norm_pos_iff.mpr hn
    have hz := (hzb x hx).1
    have h := (Real.log_le_iff_le_exp (div_pos (zeta_re_pos (sigma_gt_one hx)) hF)).mp hu
    have h' := hz.trans ((div_le_iff₀ hF).mp h)
    rw [← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos K)]
    simpa only [mul_comm] using h'
  · intro c hc
    let K := max 0 (Real.log (b / c) + B)
    refine ⟨2 * Real.exp 1 * K, by positivity [le_max_left 0 (Real.log (b / c) + B)],
      fun x hx v t hlow ↦ ?_⟩
    obtain ⟨hn, hd, he⟩ := hlog x hx v t
    have hh := (defect_distance_bounds hx v t (htail x hx) hd).1
    have hF : 0 < ‖phaseSeries v (sigma x) t‖ := norm_pos_iff.mpr hn
    have hratio : (riemannZeta (sigma x : ℂ)).re / ‖phaseSeries v (sigma x) t‖ ≤ b / c := by
      apply (div_le_iff₀ hF).mpr
      refine (hzb x hx).2.trans ?_
      calc
        b * Real.log x = (b / c) * (c * Real.log x) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlow (div_nonneg hb.le hc.le)
    have hlogratio := Real.log_le_log (div_pos (zeta_re_pos (sigma_gt_one hx)) hF) hratio
    have hsmall : Real.exp (-1) * (ShiftSpec.delta ⌊x⌋₊ v (ShiftSpec.twist t) / 2) ≤ K :=
      hh.trans ((show _ ≤ Real.log (b / c) + B by linarith [(abs_le.mp he).1]).trans
        (le_max_right _ _))
    rw [Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos 1)] at hsmall
    linarith

end
end ComplexShiftLimits
