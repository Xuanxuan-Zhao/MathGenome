import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.NegativeSeries
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApSeries
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.DirichletCharacter.Bounds

open Filter Finset LocalUniformity
open scoped BigOperators Topology

namespace OrdinaryV89.NegativeSeries

private noncomputable def seriesTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t u : ℝ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else characterTwist χ t n ^ 2 * ((n : ℝ) ^ (-1 - u) : ℝ)
  map_zero' := ite_eq_left rfl
  map_one' := by
    simp [LocalUniformity.characterTwist, LocalUniformity.characterSequence, archimedeanTwist]
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    have hm' : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    simp only [mul_ne_zero hm hn, hm, hn, ite_false, LocalUniformity.characterTwist,
      LocalUniformity.characterSequence, archimedeanTwist, Nat.cast_mul, map_mul]
    rw [Real.mul_rpow hm'.le hn'.le, Complex.ofReal_mul,
      Real.log_mul hm'.ne' hn'.ne', Complex.ofReal_add, mul_add, Complex.exp_add]
    ring

private theorem twist_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (n : ℕ) : ‖characterTwist χ t n‖ ≤ 1 := by
  simpa only [LocalUniformity.characterTwist, LocalUniformity.characterSequence,
    archimedeanTwist, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, Real.exp_zero, mul_one] using
    χ.norm_le_one (n : ZMod q)

private theorem norm_seriesTerm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t u : ℝ) (n : ℕ) : ‖seriesTerm χ t u n‖ ≤ (n : ℝ) ^ (-1 - u) := by
  change ‖(if n = 0 then 0 else characterTwist χ t n ^ 2 *
    ((n : ℝ) ^ (-1 - u) : ℝ))‖ ≤ _
  split_ifs
  · simpa using Real.rpow_nonneg (Nat.cast_nonneg n) (-1 - u)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (norm_nonneg _) (twist_norm_le χ t n))

private theorem square_deficit {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - (z ^ 2).re ≤ 4 * (1 + z.re) := by
  have hsq : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  rw [pow_two, Complex.mul_re]
  nlinarith [sq_nonneg (z.re + 1)]

/-- A one-sided estimate on the geometric Euler factor, from \(1+x\le e^x\). -/
private theorem exp_le_local_factor (w : ℂ) (hw : 1 - w ≠ 0) :
    Real.exp (w.re - ‖w‖ ^ 2 / 2) ≤ ‖(1 - w)⁻¹‖ := by
  have hsq : ‖1 - w‖ ^ 2 = 1 - 2 * w.re + ‖w‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  have hnorm : ‖1 - w‖ ≤ Real.exp (-(w.re - ‖w‖ ^ 2 / 2)) := by
    have he := Real.add_one_le_exp (-2 * (w.re - ‖w‖ ^ 2 / 2))
    rw [show -2 * (w.re - ‖w‖ ^ 2 / 2) =
      -(w.re - ‖w‖ ^ 2 / 2) + -(w.re - ‖w‖ ^ 2 / 2) by ring, Real.exp_add] at he
    nlinarith [norm_nonneg (1 - w), Real.exp_pos (-(w.re - ‖w‖ ^ 2 / 2))]
  rw [norm_inv, ← neg_neg (w.re - ‖w‖ ^ 2 / 2), Real.exp_neg]
  exact inv_anti₀ (norm_pos_iff.mpr hw) hnorm

private theorem rpow_loss {p u : ℝ} (hp : 0 < p) :
    p⁻¹ - p ^ (-1 - u) ≤ u * (Real.log p / p) := by
  rw [show (-1 - u : ℝ) = -1 + -u by ring,
    Real.rpow_add hp, Real.rpow_neg_one, Real.rpow_def_of_pos hp]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log p * -u))
    (inv_nonneg.mpr hp.le)
  simp only [div_eq_mul_inv]
  nlinarith

private theorem prime_bound {p : ℕ} (hp : p.Prime) {u : ℝ} (hu : 0 ≤ u) :
    (p : ℝ) ^ (-1 - u) ≤ (p : ℝ)⁻¹ := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) (by linarith)

private theorem re_seriesTerm_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {u : ℝ} (hu : 0 ≤ u) {p : ℕ} (hp : p.Prime) :
    (p : ℝ)⁻¹ - 4 * ((1 + (characterTwist χ t p).re) / p) -
      u * (Real.log p / p) ≤ (seriesTerm χ t u p).re := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  let z := characterTwist χ t p
  let r := (p : ℝ) ^ (-1 - u)
  have hz : ‖z‖ ≤ 1 := twist_norm_le χ t p
  have hz' : (z ^ 2).re ≤ 1 :=
    (Complex.re_le_norm _).trans (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz)
  have h1 := mul_le_mul_of_nonneg_right (square_deficit hz) (inv_nonneg.mpr hp'.le)
  have h2 := mul_le_of_le_one_left (sub_nonneg.mpr (prime_bound hp hu)) hz'
  have h3 := rpow_loss (u := u) hp'
  change (p : ℝ)⁻¹ - 4 * ((1 + z.re) / p) - u * (Real.log p / p) ≤ _
  simp only [seriesTerm, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hp.ne_zero, ite_false]
  change _ ≤ (z ^ 2 * (r : ℂ)).re
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  dsimp [r] at *
  simp only [div_eq_mul_inv] at h3 ⊢
  nlinarith only [h1, h2, h3]

theorem seriesLowerBound : Specs.OrdinaryV89.NegativeSeries.seriesLowerBound := by
  classical
  obtain ⟨Cw, hCw, hw⟩ := PrimeCounts.weightedMertens
  obtain ⟨B, Cr, hCr, hr⟩ := PrimeCounts.reciprocalMertens
  obtain ⟨Ct, _, ht⟩ := PrimeCounts.primeTail 1 zero_lt_one
  let Q : Nat.Primes → ℝ := fun p => (p.val : ℝ) ^ (-2 : ℝ)
  have hQ : Summable Q :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective
      Subtype.val_injective
  let Cs := ∑' p, Q p
  intro K
  let E := B - Cr - 4 * K - (1 + Cw) - Ct - Cs / 2
  refine ⟨Real.exp E, Real.exp_pos _, ?_⟩
  intro q _ χ X t hX hK
  have hX₂ : 2 ≤ X := by linarith [Real.add_one_le_exp 1]
  have hX₀ : 0 < X := by linarith
  have hL : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hX
  let u := (Real.log X)⁻¹
  have hu : 0 < u := by dsimp [u]; positivity
  have hu₁ : u ≤ 1 := inv_le_one_of_one_le₀ hL
  have huL : u * Real.log X = 1 := inv_mul_cancel₀ (by positivity)
  obtain ⟨hTail, hCt⟩ := ht X u hX₀ hu hu₁ huL.ge
  let f := seriesTerm χ t u
  have hf : Summable (fun n => ‖f n‖) :=
    (Real.summable_nat_rpow.mpr (show -1 - u < -1 by linarith)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (norm_seriesTerm_le χ t u)
  obtain ⟨hlocal, hprod⟩ := ApSeries.geometricEulerProduct f hf
  let P : Finset Nat.Primes := (primesUpTo X).subtype Nat.Prime
  have hP (g : ℕ → ℝ) :
      (∑ p ∈ P, g p.val) = ∑ p ∈ primesUpTo X, g p :=
    sum_subtype_of_mem g (fun p hp => (mem_primesUpTo X p |>.mp hp).1)
  have hWeighted : u * (∑ p ∈ primesUpTo X, Real.log p / p) ≤ 1 + Cw := by
    have h := (abs_le.mp (hw X hX₂)).2
    calc
      _ ≤ u * (Real.log X + Cw) := mul_le_mul_of_nonneg_left (by linarith) hu.le
      _ = 1 + u * Cw := by rw [mul_add, huL]
      _ ≤ _ := by nlinarith
  have hReciprocal :
      Real.log (Real.log X) + B - Cr ≤ ∑ p ∈ primesUpTo X, (p : ℝ)⁻¹ := by
    have h := (abs_le.mp (hr X hX₂)).1
    have h' : Cr / Real.log X ≤ Cr := div_le_self hCr hL
    linarith
  -- The Mertens estimates control the first powers at primes up to X.
  have hPrefix :
      Real.log (Real.log X) + B - Cr - 4 * K - (1 + Cw) ≤ ∑ p ∈ P, (f p.val).re := by
    rw [hP (fun p => (f p).re)]
    have h := sum_le_sum (s := primesUpTo X)
      (fun p hp => re_seriesTerm_lower χ t hu.le ((mem_primesUpTo X p).mp hp).1)
    simp only [sum_sub_distrib, ← mul_sum] at h
    dsimp only [f]
    linarith
  let tail (p : ℕ) : ℝ := if p.Prime ∧ X < (p : ℝ) then (p : ℝ) ^ (-1 - u) else 0
  have hTail_bound (s : Finset Nat.Primes) :
      -Ct ≤ ∑ p ∈ s \ P, (f p.val).re := by
    have htailnorm : (∑ p ∈ s \ P, ‖f p.val‖) ≤ Ct := calc
      _ ≤ ∑ p ∈ s \ P, tail p.val := by
        apply sum_le_sum
        intro p hp
        have hpX : X < (p.val : ℝ) := by
          apply lt_of_not_ge
          intro hpX
          exact (mem_sdiff.mp hp).2 (mem_subtype.mpr
            ((mem_primesUpTo X p.val).mpr ⟨p.prop, hpX⟩))
        rw [show tail p.val = (p.val : ℝ) ^ (-1 - u) by simp [tail, p.prop, hpX]]
        exact norm_seriesTerm_le χ t u p.val
      _ = ∑ p ∈ (s \ P).map ⟨(↑), Nat.Primes.coe_nat_injective⟩, tail p :=
        (sum_map (s \ P) ⟨(↑), Nat.Primes.coe_nat_injective⟩ tail).symm
      _ ≤ ∑' p : ℕ, tail p :=
        hTail.sum_le_tsum _ (fun p _ => by dsimp [tail]; split_ifs <;> positivity)
      _ ≤ Ct := hCt
    have h := sum_le_sum (s := s \ P) (fun p _ =>
      (abs_le.mp (Complex.abs_re_le_norm (f p.val))).1)
    rw [sum_neg_distrib] at h
    linarith
  -- The quadratic cost of the local factor estimate is uniformly summable.
  have hSquare (s : Finset Nat.Primes) : (∑ p ∈ s, ‖f p.val‖ ^ 2) ≤ Cs := calc
    _ ≤ ∑ p ∈ s, Q p := by
      apply sum_le_sum
      intro p _
      have h := (norm_seriesTerm_le χ t u p.val).trans (prime_bound p.prop hu.le)
      have heq : Q p = ((p.val : ℝ)⁻¹) ^ 2 := by
        dsimp [Q]
        rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [heq]
      gcongr
    _ ≤ Cs := hQ.sum_le_tsum _ (fun p _ => by dsimp [Q]; positivity)
  change Real.exp E * Real.log X ≤ ‖∑' n, f n‖
  have hlim : Tendsto (fun s : Finset Nat.Primes => ‖∏ p ∈ s, (1 - f p.val)⁻¹‖)
      atTop (𝓝 ‖∑' n, f n‖) := continuous_norm.continuousAt.tendsto.comp hprod
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop P] with s hs
  have hRe : Real.log (Real.log X) + B - Cr - 4 * K - (1 + Cw) - Ct ≤
      ∑ p ∈ s, (f p.val).re := by
    have h := sum_sdiff hs (f := fun p => (f p.val).re)
    linarith [hPrefix, hTail_bound s]
  calc
    Real.exp E * Real.log X = Real.exp (E + Real.log (Real.log X)) := by
      rw [Real.exp_add, Real.exp_log (by positivity)]
    _ ≤ Real.exp (∑ p ∈ s, ((f p.val).re - ‖f p.val‖ ^ 2 / 2)) := by
      apply Real.exp_le_exp.mpr
      rw [sum_sub_distrib, ← sum_div]
      dsimp [E]
      linarith [hSquare s]
    _ ≤ ‖∏ p ∈ s, (1 - f p.val)⁻¹‖ := by
      rw [Real.exp_sum, norm_prod]
      refine Finset.prod_le_prod₀ (fun p _ => (Real.exp_pos _).le) (fun p _ => ?_)
      apply exp_le_local_factor
      intro h
      have h' := (hlocal p).1
      rw [← (sub_eq_zero.mp h), norm_one] at h'
      exact (lt_irrefl _ h')

end OrdinaryV89.NegativeSeries
