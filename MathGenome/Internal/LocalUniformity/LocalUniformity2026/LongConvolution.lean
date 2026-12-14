import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LongConvolution
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimeEstimates
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Euler
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathGenome.Internal.ElementaryNumberTheory.P203.Ch03.MertensWeighted
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimeEstimates
namespace LocalUniformity.LongConvolution

open LongConvolutionSpec
open scoped BigOperators
open ArithmeticFunction

private theorem mem_smooth_iff {y : ℝ} {n : ℕ} :
    n ∈ Nat.factoredNumbers (primesUpTo y) ↔
      n ≠ 0 ∧ ∀ p ∈ n.primeFactors, (p : ℝ) ≤ y := by
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
  refine and_congr_right fun hn => ⟨?_, ?_⟩
  · intro h p hp
    exact (Nat.le_floor_iff' (Nat.pos_of_mem_primeFactors hp).ne').1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (h hp)).1).2
  · intro h p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hprime.one_lt.le, (Nat.le_floor_iff' hprime.ne_zero).2 (h p hp)⟩, hprime⟩

private theorem coprime_of_smooth_rough {y : ℝ} {a b : ℕ}
    (ha : a ∈ Nat.factoredNumbers (primesUpTo y))
    (hb : b ≠ 0 ∧ ∀ p ∈ b.primeFactors, y < (p : ℝ)) : a.Coprime b := by
  by_contra h
  obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact (not_lt_of_ge ((mem_smooth_iff.mp ha).2 p (Nat.mem_primeFactors.mpr
    ⟨hp, hpa, ha.1⟩))) (hb.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpb, hb.1⟩))

private theorem exists_smooth_rough {j : ℕ} (hj : j ≠ 0) (y : ℝ) :
    ∃ a b : ℕ, a ∈ Nat.factoredNumbers (primesUpTo y) ∧
      (b ≠ 0 ∧ ∀ p ∈ b.primeFactors, y < (p : ℝ)) ∧ a * b = j := by
  classical
  let a := (j.primeFactorsList.filter (· ∈ primesUpTo y)).prod
  let b := (j.primeFactorsList.filter (· ∉ primesUpTo y)).prod
  have ha : a ∈ Nat.factoredNumbers (primesUpTo y) := Nat.prod_mem_factoredNumbers _ _
  have hab : a * b = j := by
    rw [← Nat.prod_primeFactorsList hj, ← List.prod_append]
    exact (List.filter_append_perm (· ∈ primesUpTo y) j.primeFactorsList).prod_eq
  have hb : b ≠ 0 := by
    intro hz
    exact hj (by simpa [hz] using hab.symm)
  refine ⟨a, b, ha, ⟨hb, ?_⟩, hab⟩
  intro p hp
  obtain ⟨hpp, hpb, _⟩ := Nat.mem_primeFactors.mp hp
  have hpmem := mem_list_primes_of_dvd_prod hpp.prime
    (fun q hq => (Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_filter hq)).prime) hpb
  have hpn : p ∉ primesUpTo y := by simpa using (List.mem_filter.mp hpmem).2
  apply lt_of_not_ge
  intro hle
  exact hpn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨hpp.one_lt.le, (Nat.le_floor_iff' hpp.ne_zero).2 hle⟩, hpp⟩)

theorem factorization_conditional : factorizationStatement := by
  intro f hf y j hj
  classical
  obtain ⟨a, b, ha, hb, hab⟩ := exists_smooth_rough hj.ne' y
  have had : a ∣ j := ⟨b, hab.symm⟩
  have hjab : j / a = b := by rw [← hab, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha.1)]
  rw [Finset.sum_eq_single a]
  · rw [hjab, smoothPart, roughPart, ite_eq_left ha, ite_eq_left hb, ←
      hf a b (Nat.pos_of_ne_zero ha.1) (Nat.pos_of_ne_zero hb.1), hab]
  · intro d hd hda
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hdj := Nat.mul_div_cancel' hdvd
    by_cases hds : d ∈ Nat.factoredNumbers (primesUpTo y)
    · by_cases hdr : j / d ≠ 0 ∧ ∀ p ∈ (j / d).primeFactors, y < (p : ℝ)
      · exfalso
        have hdb : d.Coprime b := coprime_of_smooth_rough hds hb
        have hadr : a.Coprime (j / d) := coprime_of_smooth_rough ha hdr
        have h₁ : d ∣ a := hdb.dvd_of_dvd_mul_right (hab ▸ hdvd)
        have h₂ : a ∣ d := hadr.dvd_of_dvd_mul_right (by rwa [hdj])
        exact hda (Nat.dvd_antisymm h₁ h₂)
      · rw [roughPart, ite_eq_right hdr, mul_zero]
    · simp [smoothPart, hds]
  · exact fun h => (h (Nat.mem_divisors.mpr ⟨had, hj.ne'⟩)).elim


open private summandHom from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Euler

private theorem mem_primes {y : ℝ} {p : ℕ} :
    p ∈ primesUpTo y ↔ p.Prime ∧ (p : ℝ) ≤ y := by
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨h, hp⟩ => ⟨hp, (Nat.le_floor_iff' hp.ne_zero).1 h.2⟩,
    fun ⟨hp, h⟩ => ⟨⟨hp.one_lt.le, (Nat.le_floor_iff' hp.ne_zero).2 h⟩, hp⟩⟩

private theorem weighted_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ y : ℝ, Real.exp 4 ≤ y →
      (∑ p ∈ primesUpTo y, Real.log (p : ℝ) / p) ≤ K * Real.log y := by
  obtain ⟨C, hC, h⟩ := P203.MertensWeighted.weightedPrimeSum_bound
  refine ⟨1 + C, by positivity, fun y hy => ?_⟩
  have hlog : 4 ≤ Real.log y := by
    rw [← Real.log_exp 4]
    exact Real.log_le_log (Real.exp_pos _) hy
  have hy2 : 2 ≤ y := by linarith [Real.add_one_le_exp 4]
  have heq : primesUpTo y = Nat.primesLE ⌊y⌋₊ := by
    ext p
    rw [mem_primes, Nat.mem_primesLE]
    exact ⟨fun ⟨hp, hpy⟩ => ⟨(Nat.le_floor_iff' hp.ne_zero).2 hpy, hp⟩,
      fun ⟨hpy, hp⟩ => ⟨hp, (Nat.le_floor_iff' hp.ne_zero).1 hpy⟩⟩
  have hu := (abs_le.mp (h y hy2)).2
  change (∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / p) - Real.log y ≤ C at hu
  rw [heq]
  nlinarith

private theorem eta_bounds {y : ℝ} (hy : Real.exp 4 ≤ y) :
    0 < shiftLimit y ∧ shiftLimit y ≤ 1 / 4 := by
  have hl : 4 ≤ Real.log y := by
    rw [← Real.log_exp 4]
    exact Real.log_le_log (Real.exp_pos _) hy
  unfold shiftLimit
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hl⟩

private theorem inv_radius_le {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    (p : ℝ) ^ (-σ) ≤ 3 / 4 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : (p : ℝ) ^ (-(1 / 2) : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hp' (by norm_num)
  have h₂ : (2 : ℝ) ^ (-(1 / 2) : ℝ) ≤ 3 / 4 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hp := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)
    apply (inv_le_iff_one_le_mul₀ hp).2
    nlinarith
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ p)
    (neg_le_neg hσ)).trans (h.trans h₂)

private theorem summable_smooth_prod (f : ArithmeticSequence) (hf : OneBounded f)
    (hm : CompletelyMultiplicative f) (h1 : f 1 = 1) (y : ℝ) (s : ℂ)
    (hs : 1 / 2 ≤ s.re) :
    Summable (fun n => ‖LSeries.term (smoothPart f y) s n‖) ∧
      smoothSeries f y s = ∏ p ∈ primesUpTo y, (1 - f p * (p : ℂ) ^ (-s))⁻¹ := by
  let F : ℕ →* ℂ := (summandHom f hm h1 s).toMonoidHom
  have hF (p : ℕ) (hp : p.Prime) : F p = f p * (p : ℂ) ^ (-s) := by
    change LSeries.term f s p = _
    rw [LSeries.term_of_ne_zero hp.ne_zero, Complex.cpow_neg, div_eq_mul_inv]
  have hh (p : ℕ) (hp : p.Prime) : ‖F p‖ < 1 := by
    rw [hF p hp, norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    exact ((mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg p) _) (hf p hp.pos)).trans
      (inv_radius_le hp hs)).trans_lt (by norm_num)
  obtain ⟨hsum, hprod⟩ :=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
      (f := F) (fun {p} hp => hh p hp) (primesUpTo y)
  have hind : LSeries.term (smoothPart f y) s =
      (Nat.factoredNumbers (primesUpTo y)).indicator F := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Nat.mem_factoredNumbers]
    · by_cases h : n ∈ Nat.factoredNumbers (primesUpTo y)
      · rw [Set.indicator_of_mem h, LSeries.term_of_ne_zero hn, smoothPart, ite_eq_left h]
        exact (LSeries.term_of_ne_zero hn f s).symm
      · simp [LSeries.term_of_ne_zero hn, smoothPart, h]
  refine ⟨?_, ?_⟩
  · rw [hind]
    have e : (fun n => ‖(Nat.factoredNumbers (primesUpTo y)).indicator F n‖) =
        (Nat.factoredNumbers (primesUpTo y)).indicator (fun n => ‖F n‖) := by
      ext n
      by_cases h : n ∈ Nat.factoredNumbers (primesUpTo y) <;> simp [Set.indicator, h]
    rw [e]
    exact summable_subtype_iff_indicator.1 hsum
  · unfold smoothSeries EulerSpec.dirichletSeries LSeries
    rw [hind, ← tsum_subtype, hprod.tsum_eq]
    have hfilter : (primesUpTo y).filter Nat.Prime = primesUpTo y :=
      Finset.filter_eq_self.2 (fun p hp => (mem_primes.mp hp).1)
    rw [hfilter]
    exact Finset.prod_congr rfl fun p hp => by rw [hF p (mem_primes.mp hp).1]

private theorem exp_sub_le_mul (a : ℝ) :
    Real.exp a - 1 ≤ a * Real.exp a := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-a)) (Real.exp_pos a).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  linarith

private theorem radius_diff {y : ℝ} {p : ℕ} (hy : Real.exp 4 ≤ y)
    (hp : p ∈ primesUpTo y) {a b : ℝ} (ha : 1 - 2 * shiftLimit y ≤ a) (hab : a ≤ b) :
    (p : ℝ) ^ (-a) - (p : ℝ) ^ (-b) ≤
      Real.exp 2 * (b - a) * (Real.log (p : ℝ) / p) := by
  obtain ⟨hp, hpy⟩ := mem_primes.mp hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hl : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  have he := (eta_bounds hy).1
  have hll : Real.log (p : ℝ) * (2 * shiftLimit y) ≤ 2 := by
    calc
      _ ≤ Real.log y * (2 * shiftLimit y) :=
        mul_le_mul_of_nonneg_right (Real.log_le_log hp0 hpy) (by positivity)
      _ = 2 := by
        have hly := Real.log_pos (hp1.lt_of_ne (by exact_mod_cast hp.ne_one.symm) |>.trans_le hpy)
        unfold shiftLimit
        field_simp
  have hdiff : Real.exp (Real.log (p : ℝ) * (-a)) -
      Real.exp (Real.log (p : ℝ) * (-b)) ≤
        (Real.log (p : ℝ) * (b - a)) * Real.exp (Real.log (p : ℝ) * (-a)) := by
    have h := exp_sub_le_mul (Real.log (p : ℝ) * (b - a))
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (Real.log (p : ℝ) * (-b))).le
    rw [sub_mul, ← Real.exp_add, one_mul, mul_assoc, ← Real.exp_add] at h'
    convert h' using 2 <;> ring_nf
  rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hp0]
  refine hdiff.trans ?_
  have hbound : Real.exp (Real.log (p : ℝ) * (-a)) ≤ Real.exp 2 / p := by
    rw [div_eq_mul_inv, ← Real.exp_log hp0, ← Real.exp_neg, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [Real.exp_log hp0]
    nlinarith [mul_le_mul_of_nonneg_left ha hl]
  calc
    _ ≤ (Real.log (p : ℝ) * (b - a)) * (Real.exp 2 / p) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by ring

private theorem onLine_re (a t : ℝ) : (onLine a t).re = a := by
  simp [onLine, Complex.mul_re]

private theorem twist_radius (f : ArithmeticSequence) {p : ℕ} (hp : p.Prime) (a t : ℝ) :
    f p * (p : ℂ) ^ (-(onLine a t)) =
      (f p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)) * Complex.ofReal ((p : ℝ) ^ (-a)) := by
  rw [Complex.ofReal_cpow (Nat.cast_nonneg p), Complex.ofReal_natCast, mul_assoc,
    ← Complex.cpow_add _ _ (by exact_mod_cast hp.ne_zero)]
  congr 2
  simp [onLine]

private theorem finite_ratio (f : ArithmeticSequence) (hf : OneBounded f)
    (hm : CompletelyMultiplicative f) (h1 : f 1 = 1) {y a b t : ℝ}
    (hy : Real.exp 4 ≤ y) (ha : 1 - 2 * shiftLimit y ≤ a) (hab : a ≤ b) :
    smoothSeries f y (onLine a t) ≠ 0 ∧ smoothSeries f y (onLine b t) ≠ 0 ∧
      ‖smoothSeries f y (onLine a t) / smoothSeries f y (onLine b t)‖ ≤
        Real.exp (4 * Real.exp 2 * (b - a) *
          (∑ p ∈ primesUpTo y, Real.log (p : ℝ) / p)) := by
  have ha' : 1 / 2 ≤ a := by linarith [(eta_bounds hy).2]
  have hb' := ha'.trans hab
  rw [(summable_smooth_prod f hf hm h1 y (onLine a t) (by rwa [onLine_re])).2,
    (summable_smooth_prod f hf hm h1 y (onLine b t) (by rwa [onLine_re])).2]
  let D (a : ℝ) (p : ℕ) := 1 - f p * (p : ℂ) ^ (-(onLine a t))
  change (∏ p ∈ primesUpTo y, (D a p)⁻¹) ≠ 0 ∧
    (∏ p ∈ primesUpTo y, (D b p)⁻¹) ≠ 0 ∧
    ‖(∏ p ∈ primesUpTo y, (D a p)⁻¹) / (∏ p ∈ primesUpTo y, (D b p)⁻¹)‖ ≤ _
  have hD {x : ℝ} (hx : 1 / 2 ≤ x) {p : ℕ} (hp : p.Prime) : 1 / 4 ≤ ‖D x p‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) (f p * (p : ℂ) ^ (-(onLine x t)))
    rw [norm_one, norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos,
      Complex.neg_re, onLine_re] at hh
    change 1 - _ ≤ ‖D x p‖ at hh
    have hq := mul_le_of_le_one_left
      (Real.rpow_nonneg (Nat.cast_nonneg p) (-x)) (hf p hp.pos)
    linarith [inv_radius_le hp hx]
  have hn {x : ℝ} (hx : 1 / 2 ≤ x) : (∏ p ∈ primesUpTo y, (D x p)⁻¹) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun p hp => inv_ne_zero ?_
    exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 4).trans_le (hD hx (mem_primes.mp hp).1))
  refine ⟨hn ha', hn hb', ?_⟩
  rw [← Finset.prod_div_distrib, norm_prod]
  simp_rw [inv_div_inv]
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro p hp
  have hprime := (mem_primes.mp hp).1
  have hnorm : ‖D b p - D a p‖ ≤ (p : ℝ) ^ (-a) - (p : ℝ) ^ (-b) := by
    have hrad : (p : ℝ) ^ (-b) ≤ (p : ℝ) ^ (-a) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hprime.one_lt.le) (neg_le_neg hab)
    unfold D
    rw [twist_radius f hprime a t, twist_radius f hprime b t, sub_sub_sub_cancel_left,
      ← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hrad),
      norm_mul, Complex.norm_natCast_cpow_of_pos hprime.pos]
    have he : (-(t : ℂ) * Complex.I).re = 0 := by simp [Complex.mul_re]
    rw [he, Real.rpow_zero, mul_one]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hrad) (hf p hprime.pos)
  have hda : 0 < ‖D a p‖ := (by norm_num : (0 : ℝ) < 1 / 4).trans_le (hD ha' hprime)
  rw [norm_div]
  calc
    _ ≤ 1 + ‖D b p - D a p‖ / ‖D a p‖ := by
      rw [show (1 : ℝ) = ‖D a p‖ / ‖D a p‖ by rw [div_self hda.ne'], ← add_div]
      apply (div_le_div_iff_of_pos_right hda).2
      linarith [norm_sub_norm_le (D b p) (D a p)]
    _ ≤ 1 + (4 * Real.exp 2 * (b - a)) * (Real.log (p : ℝ) / p) := by
      gcongr
      apply (div_le_iff₀ hda).2
      have h := hnorm.trans (radius_diff hy hp ha hab)
      have hpos : 0 ≤ Real.exp 2 * (b - a) * (Real.log (p : ℝ) / p) := h.trans' (norm_nonneg _)
      have := mul_le_mul_of_nonneg_left (hD ha' hprime) hpos
      nlinarith
    _ ≤ _ := by simpa [add_comm] using
      Real.add_one_le_exp ((4 * Real.exp 2 * (b - a)) * (Real.log (p : ℝ) / p))

private theorem splitPoint_large {Δ X w : ℝ} (hΔ : 0 < Δ)
    (hX : Real.exp (Real.exp 4) ≤ X) : Real.exp 4 ≤ splitPoint Δ X w := by
  have hρ : 0 < WidthSpec.rho0 Δ := by
    unfold WidthSpec.rho0
    exact lt_min (by positivity) (by norm_num)
  have hρ' : WidthSpec.rho0 Δ ≤ 1 / 16 := min_le_right _ _
  have hl : Real.exp 4 ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp 4)]
    exact Real.log_le_log (Real.exp_pos _) hX
  have h1 : 1 ≤ Real.log X := by linarith [Real.add_one_le_exp 4]
  apply hl.trans
  unfold splitPoint
  apply le_max_of_le_right
  conv_lhs => rw [← Real.rpow_one (Real.log X)]
  exact Real.rpow_le_rpow_of_exponent_le h1 ((le_div_iff₀ hρ).2 (by linarith))

theorem smoothRatio_conditional : smoothRatioStatement := by
  obtain ⟨K, hK, hw⟩ := weighted_bound
  intro Δ hΔ _
  refine ⟨Real.exp (12 * Real.exp 2 * K), Real.exp (Real.exp 4),
    Real.exp_pos _, by linarith [Real.add_one_le_exp (Real.exp 4), Real.add_one_le_exp 4], ?_⟩
  intro X w hX _ _ f hf hm h1 α u t hα hu
  let y := splitPoint Δ X w
  let c := integrationLine X
  change _ ≠ 0 ∧ ‖smoothSeries f y (onLine (c - α - u) t) /
    smoothSeries f y (onLine (c + u) t)‖ ≤ _
  have hy : Real.exp 4 ≤ y := splitPoint_large hΔ hX
  have hlog : 0 < Real.log X := by
    linarith [Real.log_le_log (Real.exp_pos (Real.exp 4)) hX, Real.log_exp (Real.exp 4), Real.exp_pos 4]
  have hc : 1 ≤ c := by unfold c integrationLine; linarith [one_div_pos.mpr hlog]
  obtain ⟨_, hn, h⟩ := finite_ratio f hf hm h1 (t := t) hy
    (a := c - α - u) (b := c + u) (by linarith [hα.2, hu.2]) (by linarith [hα.1, hu.1])
  refine ⟨hn, h.trans (Real.exp_le_exp.mpr ?_)⟩
  have hly : 0 < Real.log y := by
    exact Real.log_pos (by linarith [Real.add_one_le_exp 4])
  have hη : shiftLimit y * Real.log y = 1 := by
    unfold shiftLimit
    exact div_mul_cancel₀ 1 hly.ne'
  have hgap : c + u - (c - α - u) ≤ 3 * shiftLimit y := by linarith [hα.2, hu.2]
  calc
    _ ≤ 4 * Real.exp 2 * (3 * shiftLimit y) * (K * Real.log y) := by
      have hsum : 0 ≤ ∑ p ∈ primesUpTo y, Real.log (p : ℝ) / p :=
        Finset.sum_nonneg fun p hp => div_nonneg
          (Real.log_nonneg (by exact_mod_cast (mem_primes.mp hp).1.one_lt.le)) (Nat.cast_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 4 * Real.exp 2 by positivity)
      exact mul_le_mul hmul (hw y hy) hsum (by have := (eta_bounds hy).1; positivity)
    _ = _ := by linear_combination (12 * Real.exp 2 * K) * hη

private def unitSequence : ArithmeticSequence := fun _ => 1

private theorem unit_bounded : OneBounded unitSequence := by
  intro n hn
  simp [unitSequence]

private theorem unit_multiplicative : CompletelyMultiplicative unitSequence := by
  intro m n hm hn
  simp [unitSequence]

private theorem unit_smooth_at_one (y : ℝ) :
    ‖smoothSeries unitSequence y (onLine 1 0)‖ =
      (∏ p ∈ primesUpTo y, (1 - (p : ℝ)⁻¹))⁻¹ := by
  rw [(summable_smooth_prod _ unit_bounded unit_multiplicative rfl y _ (by
    rw [onLine_re]; norm_num)).2, norm_prod, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := (mem_primes.mp hp).1
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
  have he : onLine 1 0 = 1 := by simp [onLine]
  rw [he, norm_inv]
  simp only [unitSequence, one_mul, Complex.cpow_neg, Complex.cpow_one]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_of_nonneg (sub_nonneg.mpr ((inv_le_one₀ (lt_of_lt_of_le zero_lt_one hp1)).2 hp1))]

private theorem unit_smooth_at_one_bounds
    (hprod : PrimeEstimatesSpec.primeProductStatement) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
      c * Real.log y ≤ ‖smoothSeries unitSequence y (onLine 1 0)‖ ∧
      ‖smoothSeries unitSequence y (onLine 1 0)‖ ≤ C * Real.log y := by
  obtain ⟨c, C, hc, hC, h⟩ := hprod
  refine ⟨C⁻¹, c⁻¹, by positivity, by positivity, fun y hy => ?_⟩
  obtain ⟨hl, hu⟩ := h y hy
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  rw [unit_smooth_at_one]
  constructor
  · simpa only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_comm C⁻¹] using
      inv_anti₀ (lt_of_lt_of_le (div_pos hc hlog) hl) hu
  · simpa only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_comm c⁻¹] using
      inv_anti₀ (div_pos hc hlog) hl

private theorem upper_compare (f : ArithmeticSequence) (hf : OneBounded f)
    (hm : CompletelyMultiplicative f) (h1 : f 1 = 1)
    {K y a b t : ℝ} (hK : 0 < K)
    (hy : Real.exp 4 ≤ y) (ha : 1 - 2 * shiftLimit y ≤ a) (hab : a ≤ b)
    (hgap : b - a ≤ 2 * shiftLimit y)
    (hw : (∑ p ∈ primesUpTo y, Real.log (p : ℝ) / p) ≤ K * Real.log y) :
    ‖smoothSeries f y (onLine a t)‖ ≤
      Real.exp (8 * Real.exp 2 * K) * ‖smoothSeries f y (onLine b t)‖ := by
  obtain ⟨_, hnb, h⟩ := finite_ratio f hf hm h1 (t := t) hy ha hab
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hnb)] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  have hly : 0 < Real.log y := Real.log_pos (by linarith [Real.add_one_le_exp 4])
  have hη := (eta_bounds hy).1
  have hsum : 0 ≤ ∑ p ∈ primesUpTo y, Real.log (p : ℝ) / p :=
    Finset.sum_nonneg fun p hp => div_nonneg
      (Real.log_nonneg (by exact_mod_cast (mem_primes.mp hp).1.one_lt.le)) (Nat.cast_nonneg _)
  calc
    _ ≤ 4 * Real.exp 2 * (2 * shiftLimit y) * (K * Real.log y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hgap (by positivity)) hw hsum (by positivity)
    _ = _ := by unfold shiftLimit; field_simp; norm_num

private theorem ofReal_norm_smooth_unit (y σ : ℝ) (n : ℕ) :
    Complex.ofReal ‖LSeries.term (smoothPart unitSequence y) (onLine σ 0) n‖ =
      LSeries.term (smoothPart unitSequence y) (onLine σ 0) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.norm_term_eq, onLine_re, ite_eq_right hn, LSeries.term_of_ne_zero hn]
    have hline : onLine σ 0 = (σ : ℂ) := by simp [onLine]
    rw [hline, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg _) ,
      Complex.ofReal_natCast]
    by_cases h : n ∈ Nat.factoredNumbers (primesUpTo y) <;> simp [smoothPart, unitSequence, h]

private theorem smooth_bound (hprod : PrimeEstimatesSpec.primeProductStatement) :
    smoothAbsoluteStatement := by
  obtain ⟨K, hK, hw⟩ := weighted_bound
  obtain ⟨_, C, _, hC, hc'⟩ := unit_smooth_at_one_bounds hprod
  refine ⟨Real.exp (8 * Real.exp 2 * K) * C, Real.exp 4, by positivity,
    by linarith [Real.add_one_le_exp 4], ?_⟩
  intro y hy f hf s hs
  let a := 1 - 2 * shiftLimit y
  let g := fun n => ‖LSeries.term (smoothPart unitSequence y) (onLine a 0) n‖
  have ha : 1 / 2 ≤ (onLine a 0).re := by rw [onLine_re]; dsimp [a]; linarith [(eta_bounds hy).2]
  have hgs : Summable g := (summable_smooth_prod _ unit_bounded unit_multiplicative rfl y _ ha).1
  have hle (n : ℕ) : ‖LSeries.term (smoothPart f y) s n‖ ≤ g n := by
    apply (LSeries.norm_term_le_of_re_le_re _ (s := onLine a 0) (by rwa [onLine_re]) n).trans
    apply LSeries.norm_term_le
    by_cases h : n ∈ Nat.factoredNumbers (primesUpTo y)
    · simpa [smoothPart, h, unitSequence] using hf n (Nat.pos_of_ne_zero h.1)
    · simp [smoothPart, h]
  have hg : ∑' n, g n = ‖smoothSeries unitSequence y (onLine a 0)‖ := by
    unfold smoothSeries EulerSpec.dirichletSeries LSeries
    have he : Complex.ofReal (∑' n, g n) = ∑' n, LSeries.term (smoothPart unitSequence y)
        (onLine a 0) n := by rw [Complex.ofReal_tsum]; exact tsum_congr (ofReal_norm_smooth_unit y a)
    rw [← he, Complex.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
  have hfs := hgs.of_nonneg_of_le (fun n => norm_nonneg _) hle
  refine ⟨hfs, (hfs.tsum_le_tsum hle hgs).trans ?_⟩
  rw [hg]
  calc
    _ ≤ Real.exp (8 * Real.exp 2 * K) * ‖smoothSeries unitSequence y (onLine 1 0)‖ :=
      upper_compare _ unit_bounded unit_multiplicative rfl hK hy le_rfl
        (by linarith [(eta_bounds hy).1]) (by linarith) (hw y hy)
    _ ≤ (Real.exp (8 * Real.exp 2 * K) * C) * Real.log y := by
      rw [mul_assoc (Real.exp _)]
      have hy2 : 2 ≤ y := by linarith [Real.add_one_le_exp 4]
      exact mul_le_mul_of_nonneg_left (hc' y hy2).2 (Real.exp_pos _).le

theorem smoothAbsolute_conditional (hprod : PrimeEstimatesSpec.primeProductStatement) :
    smoothAbsoluteStatement := smooth_bound hprod

private theorem roughOneBounded {f : ArithmeticSequence} (hf : OneBounded f) (y : ℝ) :
    OneBounded (roughPart f y) := by
  intro n hn
  unfold roughPart
  split_ifs
  · exact hf n hn
  · simp

private theorem roughMultiplicative {f : ArithmeticSequence} (hm : CompletelyMultiplicative f)
    (y : ℝ) : CompletelyMultiplicative (roughPart f y) := by
  intro m n hm0 hn0
  rw [roughPart, roughPart, roughPart, Nat.primeFactors_mul hm0.ne' hn0.ne', hm m n hm0 hn0]
  simp only [Finset.mem_union,
    or_imp, forall_and]
  split_ifs <;> simp_all

private theorem unit_rough_factor (y σ : ℝ) (hσ : 1 < σ) :
    (∑' n : ℕ, Complex.ofReal (1 / (n : ℝ) ^ σ)) =
      smoothSeries unitSequence y (onLine σ 0) * roughSeries unitSequence y (onLine σ 0) := by
  let s := onLine σ 0
  have hs : 1 < s.re := by rwa [onLine_re]
  have h1 : LSeriesSummable (smoothPart unitSequence y) s :=
    (summable_smooth_prod _ unit_bounded unit_multiplicative rfl y s
      ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans hs.le)).1.of_norm
  have h2 : LSeriesSummable (roughPart unitSequence y) s :=
    LSeriesSummable_of_bounded_of_one_lt_re
      (fun n hn => roughOneBounded unit_bounded y n (Nat.pos_of_ne_zero hn)) hs
  change _ = LSeries (smoothPart unitSequence y) s * LSeries (roughPart unitSequence y) s
  rw [← LSeries_convolution' h1 h2]
  have hconv : LSeries.convolution (smoothPart unitSequence y) (roughPart unitSequence y) =
      fun n => if n = 0 then 0 else 1 := by
    funext n
    rw [LSeries.convolution_def]
    change (∑ p ∈ n.divisorsAntidiagonal, smoothPart unitSequence y p.1 *
      roughPart unitSequence y p.2) = _
    rw [Nat.sum_divisorsAntidiagonal (fun a b => smoothPart unitSequence y a * roughPart unitSequence y b)]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [ite_eq_right hn]
      exact factorization_conditional unitSequence unit_multiplicative y n (Nat.pos_of_ne_zero hn)
  rw [hconv]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · have hnσ : σ ≠ 0 := by linarith
    simp [Real.zero_rpow hnσ]
  · rw [LSeries.term_of_ne_zero hn, ite_eq_right hn]
    have hline : s = (σ : ℂ) := by simp [s, onLine]
    rw [hline, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg _),
      Complex.ofReal_natCast]

private theorem zeta_near_one :
    ∃ ε : ℝ, 0 < ε ∧ ∀ σ : ℝ, 1 < σ → σ < 1 + ε →
      (σ - 1) * (∑' n : ℕ, 1 / (n : ℝ) ^ σ) ≤ 2 := by
  have he : ∀ᶠ σ in nhdsWithin (1 : ℝ) (Set.Ioi 1),
      (σ - 1) * (∑' n : ℕ, 1 / (n : ℝ) ^ σ) < 2 :=
    tendsto_sub_mul_tsum_nat_rpow.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨ε, hε, fun σ hσ hσε => le_of_lt (h ⟨?_, hσ⟩)⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hσ)]
  linarith

private theorem ofReal_norm_rough_unit (y σ : ℝ) (n : ℕ) :
    Complex.ofReal ‖LSeries.term (roughPart unitSequence y) (onLine σ 0) n‖ =
      LSeries.term (roughPart unitSequence y) (onLine σ 0) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.norm_term_eq, onLine_re, ite_eq_right hn, LSeries.term_of_ne_zero hn]
    have hline : onLine σ 0 = (σ : ℂ) := by simp [onLine]
    rw [hline, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg _) ,
      Complex.ofReal_natCast]
    by_cases h : n ≠ 0 ∧ ∀ p ∈ n.primeFactors, y < (p : ℝ)
    · rw [roughPart, ite_eq_left h]
      simp [unitSequence]
    · rw [roughPart, ite_eq_right h]
      simp

private theorem rough_bound (hprod : PrimeEstimatesSpec.primeProductStatement) :
    ∃ C Y : ℝ, 0 < C ∧ Real.exp 4 ≤ Y ∧ ∀ y : ℝ, Y ≤ y →
      ∀ (f : ArithmeticSequence), OneBounded f → ∀ r : ℝ, 1 ≤ r → r ≤ 2 →
        let terms := fun n => ‖LSeries.term (roughPart f y) (onLine (1 + r * shiftLimit y) 0) n‖
        Summable terms ∧ (∑' n, terms n) ≤ C := by
  obtain ⟨K, hK, hw⟩ := weighted_bound
  obtain ⟨c, _, hc, _, hprod'⟩ := unit_smooth_at_one_bounds hprod
  obtain ⟨ε, hε, hζ⟩ := zeta_near_one
  let M := Real.exp (8 * Real.exp 2 * K)
  refine ⟨2 * M / c, max (Real.exp 4) (Real.exp (3 / ε)), by dsimp [M]; positivity,
    le_max_left _ _, ?_⟩
  intro y hy f hf r hr hr'
  let σ := 1 + r * shiftLimit y
  let s := onLine σ 0
  let g := fun n => ‖LSeries.term (roughPart unitSequence y) s n‖
  have hy' : Real.exp 4 ≤ y := (le_max_left _ _).trans hy
  have hlog : 0 < Real.log y := Real.log_pos (by linarith [Real.add_one_le_exp 4])
  have hη := (eta_bounds hy').1
  have hrη : 0 < r * shiftLimit y := mul_pos (by linarith) hη
  have hσ : 1 < σ := by dsimp [σ]; linarith
  have hs : 1 < s.re := by simpa [s, onLine_re] using hσ
  have hlog_eps : 3 / ε ≤ Real.log y := by
    rw [← Real.log_exp (3 / ε)]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hy)
  have hσε : σ < 1 + ε := by
    have hh : r / Real.log y < ε := (div_lt_iff₀ hlog).2 (by
      have h := (div_le_iff₀ hε).1 hlog_eps
      nlinarith)
    dsimp [σ, shiftLimit]
    linarith [show r * (1 / Real.log y) = r / Real.log y by ring]
  have hζbound := hζ σ hσ hσε
  have hg : Summable g := (LSeriesSummable_of_bounded_of_one_lt_re
    (fun n hn => roughOneBounded unit_bounded y n (Nat.pos_of_ne_zero hn)) hs).norm
  have hle n : ‖LSeries.term (roughPart f y) s n‖ ≤ g n := by
    apply LSeries.norm_term_le
    by_cases h : n ≠ 0 ∧ ∀ p ∈ n.primeFactors, y < (p : ℝ)
    · simpa only [roughPart, ite_eq_left h, unitSequence, norm_one] using
        hf n (Nat.pos_of_ne_zero h.1)
    · simp only [roughPart, ite_eq_right h, le_refl]
  have hfs := hg.of_nonneg_of_le (fun n => norm_nonneg _) hle
  refine ⟨hfs, (hfs.tsum_le_tsum hle hg).trans ?_⟩
  have hgval : ‖roughSeries unitSequence y s‖ = ∑' n, g n := by
    unfold roughSeries EulerSpec.dirichletSeries LSeries
    have he : Complex.ofReal (∑' n, g n) = ∑' n, LSeries.term (roughPart unitSequence y) s n := by
      rw [Complex.ofReal_tsum]
      exact tsum_congr (ofReal_norm_rough_unit y σ)
    rw [← he, Complex.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
  rw [← hgval]
  have hmul := congrArg norm (unit_rough_factor y σ hσ)
  rw [← Complex.ofReal_tsum, Complex.norm_of_nonneg (tsum_nonneg fun n =>
    div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg n) _)), norm_mul] at hmul
  change _ = ‖smoothSeries unitSequence y s‖ * ‖roughSeries unitSequence y s‖ at hmul
  have hS : c * Real.log y ≤ M * ‖smoothSeries unitSequence y s‖ := by
    refine (hprod' y (by linarith [Real.add_one_le_exp 4])).1.trans ?_
    apply upper_compare _ unit_bounded unit_multiplicative rfl hK hy'
      (by linarith) hσ.le ?_ (hw y hy')
    dsimp [σ]
    nlinarith
  have hsl : σ - 1 = r / Real.log y := by dsimp [σ, shiftLimit]; ring
  have hζbound' : (∑' n : ℕ, 1 / (n : ℝ) ^ σ) ≤ 2 * Real.log y := by
    rw [hsl] at hζbound
    have hh := mul_le_mul_of_nonneg_left hζbound hlog.le
    have hEq : Real.log y * (r / Real.log y * (∑' n : ℕ, 1 / (n : ℝ) ^ σ)) =
        r * (∑' n : ℕ, 1 / (n : ℝ) ^ σ) := by field_simp
    rw [hEq] at hh
    have hnz : 0 ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ σ :=
      tsum_nonneg fun _ => div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    nlinarith
  have hfinal := mul_le_mul_of_nonneg_right hS (norm_nonneg (roughSeries unitSequence y s))
  rw [mul_assoc M, ← hmul] at hfinal
  apply (le_div_iff₀ hc).2
  have hc' := mul_le_mul_of_nonneg_left hζbound' (show 0 ≤ M by dsimp [M]; positivity)
  have h := hfinal.trans hc'
  apply le_of_mul_le_mul_left ?_ hlog
  calc
    _ = c * Real.log y * ‖roughSeries unitSequence y s‖ := by ring
    _ ≤ _ := by linarith

theorem roughAbsolute_conditional (hprod : PrimeEstimatesSpec.primeProductStatement) :
    roughAbsoluteStatement := by
  obtain ⟨C, Y, hC, hY, h⟩ := rough_bound hprod
  refine ⟨C, Y, hC, by linarith [Real.add_one_le_exp 4], fun y hy f hf => ?_⟩
  simpa [onLine] using h y hy f hf 2 (by norm_num) le_rfl


private theorem mem_positiveUpTo {V : ℝ} {n : ℕ} :
    n ∈ positiveUpTo V ↔ 0 < n ∧ (n : ℝ) ≤ V := by
  constructor
  · intro h
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp h
    exact ⟨hl, (Nat.le_floor_iff' (Nat.ne_of_gt hl)).1 hu⟩
  · rintro ⟨hn, hV⟩
    exact Finset.mem_Icc.mpr ⟨hn, (Nat.le_floor_iff' hn.ne').2 hV⟩

private theorem regroup_pairs {M : Type*} [AddCommMonoid M] (V : ℝ) (F : ℕ → ℕ → M) :
    (∑ a ∈ positiveUpTo V, ∑ b ∈ positiveUpTo (V / a), F a b) =
      ∑ n ∈ positiveUpTo V, ∑ a ∈ n.divisors, F a (n / a) := by
  classical
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩)
    (fun q => ⟨q.2, q.1 / q.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp h
    obtain ⟨ha0, _⟩ := mem_positiveUpTo.mp ha
    obtain ⟨hb0, hbV⟩ := mem_positiveUpTo.mp hb
    refine Finset.mem_sigma.mpr ⟨mem_positiveUpTo.mpr ⟨Nat.mul_pos ha0 hb0, ?_⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right a b, (Nat.mul_pos ha0 hb0).ne'⟩⟩
    have har : (0 : ℝ) < a := by exact_mod_cast ha0
    simpa only [Nat.cast_mul, mul_comm] using (le_div_iff₀ har).mp hbV
  · rintro ⟨n, a⟩ h
    obtain ⟨hn, ha⟩ := Finset.mem_sigma.mp h
    obtain ⟨hn0, hnV⟩ := mem_positiveUpTo.mp hn
    have had := Nat.dvd_of_mem_divisors ha
    have ha0 : 0 < a := Nat.pos_of_dvd_of_pos had hn0
    have har : (0 : ℝ) < a := by exact_mod_cast ha0
    have hab := Nat.mul_div_cancel' had
    have hb0 : 0 < n / a := Nat.div_pos (Nat.le_of_dvd hn0 had) ha0
    refine Finset.mem_sigma.mpr ⟨mem_positiveUpTo.mpr ⟨ha0, ?_⟩,
      mem_positiveUpTo.mpr ⟨hb0, (le_div_iff₀ har).2 ?_⟩⟩
    · exact (by exact_mod_cast Nat.le_of_dvd hn0 had : (a : ℝ) ≤ n).trans hnV
    · have hab' : (a : ℝ) * (↑(n / a) : ℝ) = n := by exact_mod_cast hab
      rwa [mul_comm, hab']
  · rintro ⟨a, b⟩ h
    have ha := (mem_positiveUpTo.mp (Finset.mem_sigma.mp h).1).1
    simp [Nat.mul_div_cancel_left _ ha]
  · rintro ⟨n, a⟩ h
    simp [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp h).2)]
  · rintro ⟨a, b⟩ h
    have ha := (mem_positiveUpTo.mp (Finset.mem_sigma.mp h).1).1
    simp [Nat.mul_div_cancel_left _ ha]

private theorem integral_log_power {x : ℝ} (hx : 0 < x) (b : ℝ) :
    (∫ t in (0 : ℝ)..b, (Real.log x : ℂ) * Complex.ofReal (x ^ (-t))) =
      1 - Complex.ofReal (x ^ (-b)) := by
  simp only [← Complex.ofReal_mul, intervalIntegral.integral_ofReal, ← Complex.ofReal_one,
    ← Complex.ofReal_sub]
  congr 1
  have hc : Continuous (fun t : ℝ => x ^ (-t)) :=
    (Real.continuous_const_rpow hx.ne').comp continuous_neg
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => -(x ^ (-t))) (Real.log x * x ^ (-t)) t := by
    have h := ((Real.hasStrictDerivAt_const_rpow hx (-t)).hasDerivAt.comp t
      ((hasDerivAt_id t).neg)).neg
    convert h using 1
    · rfl
    · ring
  rw [intervalIntegral.integral_deriv_eq_sub' (fun t : ℝ => -(x ^ (-t)))
    (funext fun t => (hd t).deriv) (fun t _ => (hd t).differentiableAt)
    (continuous_const.mul hc).continuousOn]
  simp [sub_eq_add_neg, add_comm]

private theorem continuous_cutSum {ι : Type*} (S : Finset ι) (F : ι → ℝ → ℂ)
    (h : ∀ i ∈ S, Continuous (F i)) : Continuous (fun t => ∑ i ∈ S, F i t) :=
  continuous_finsetSum S h

private theorem integrate_mangoldt_pair (g : ArithmeticSequence) (hg : CompletelyMultiplicative g)
    (V b : ℝ) (W : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..b, ∑ l ∈ positiveUpTo V, ∑ n ∈ positiveUpTo (V / l),
      EulerSpec.mangoldtTwist g l * g n * W (l * n) *
        Complex.ofReal ((↑(l * n) : ℝ) ^ (-t))) =
      ∑ R ∈ positiveUpTo V, g R * W R * (1 - Complex.ofReal ((R : ℝ) ^ (-b))) := by
  have hpoint (t : ℝ) :
      (∑ l ∈ positiveUpTo V, ∑ n ∈ positiveUpTo (V / l),
        EulerSpec.mangoldtTwist g l * g n * W (l * n) *
          Complex.ofReal ((↑(l * n) : ℝ) ^ (-t))) =
      ∑ R ∈ positiveUpTo V, g R * W R *
        ((Real.log (R : ℝ) : ℂ) * Complex.ofReal ((R : ℝ) ^ (-t))) := by
    rw [regroup_pairs]
    refine Finset.sum_congr rfl fun R hR => ?_
    have hR0 := (mem_positiveUpTo.mp hR).1
    conv_lhs =>
      enter [2, l]
      rw [show EulerSpec.mangoldtTwist g l * g (R / l) * W (l * (R / l)) *
          Complex.ofReal ((↑(l * (R / l)) : ℝ) ^ (-t)) =
          (EulerSpec.mangoldtTwist g l * g (R / l)) *
            (W (l * (R / l)) * Complex.ofReal ((↑(l * (R / l)) : ℝ) ^ (-t))) by ring]
    calc
      _ = ∑ l ∈ R.divisors, (EulerSpec.mangoldtTwist g l * g (R / l)) *
          (W R * Complex.ofReal ((R : ℝ) ^ (-t))) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        conv_lhs => rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hl)]
      _ = _ := by
        rw [← Finset.sum_mul, LocalUniformity.Euler.mangoldt_divisor.2 g hg R hR0]
        ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun R hR => ?_
    rw [intervalIntegral.integral_const_mul, integral_log_power (by
      exact_mod_cast (mem_positiveUpTo.mp hR).1)]
  · intro R hR
    have hR0 : (0 : ℝ) < R := by exact_mod_cast (mem_positiveUpTo.mp hR).1
    exact (continuous_const.mul (continuous_const.mul
      (Complex.continuous_ofReal.comp ((Real.continuous_const_rpow hR0.ne').comp
        continuous_neg)))).intervalIntegrable _ _


private noncomputable def weightedTriple (f : ArithmeticSequence) (y z α : ℝ)
    (W : ℕ → ℂ) : ℂ :=
  ∑ m ∈ positiveUpTo z, smoothPart f y m *
    ∑ k ∈ positiveUpTo (z / m), ∑ n ∈ positiveUpTo (z / (m * k)),
      roughMangoldt f y k * roughPart f y n *
        Complex.ofReal ((↑(k * n) : ℝ) ^ (-α)) * W n

private theorem continuous_powerShift (n : ℕ) (hn : 0 < n) :
    Continuous (fun α : ℝ => Complex.ofReal ((n : ℝ) ^ (-α))) :=
  Complex.continuous_ofReal.comp ((Real.continuous_const_rpow (by exact_mod_cast hn.ne')).comp
    continuous_neg)

private theorem continuous_triple (f : ArithmeticSequence) (y z : ℝ) (W : ℕ → ℂ) :
    Continuous (fun α => weightedTriple f y z α W) := by
  apply continuous_cutSum
  intro m hm
  apply continuous_const.mul
  apply continuous_cutSum
  intro k hk
  apply continuous_cutSum
  intro n hn
  exact (continuous_const.mul (continuous_powerShift (k * n)
    (Nat.mul_pos (mem_positiveUpTo.mp hk).1 (mem_positiveUpTo.mp hn).1))).mul continuous_const

private theorem integrate_second_shift (f : ArithmeticSequence) (hf : CompletelyMultiplicative f)
    (y z α β₀ : ℝ) :
    (∫ β in (0 : ℝ)..β₀, weightedQuadruples f y z α β) =
      weightedTriple f y z α (fun n => 1 - Complex.ofReal ((n : ℝ) ^ (-β₀))) := by
  let g := roughPart f y
  let W (k n : ℕ) := Complex.ofReal ((↑(k * n) : ℝ) ^ (-α))
  have he (β : ℝ) :
      weightedQuadruples f y z α β =
        ∑ m ∈ positiveUpTo z, ∑ k ∈ positiveUpTo (z / m),
          (smoothPart f y m * roughMangoldt f y k) *
            ∑ l ∈ positiveUpTo (z / (m * k)),
              ∑ n ∈ positiveUpTo ((z / (m * k)) / l),
                EulerSpec.mangoldtTwist g l * g n * W k (l * n) *
                  Complex.ofReal ((↑(l * n) : ℝ) ^ (-β)) := by
    unfold weightedQuadruples
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mul_sum, div_div]
    refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun n hn => ?_
    dsimp only [W, g, roughMangoldt]
    push_cast
    ring_nf
  have hc (m k : ℕ) :
      Continuous (fun β : ℝ =>
        (smoothPart f y m * roughMangoldt f y k) *
          ∑ l ∈ positiveUpTo (z / (m * k)), ∑ n ∈ positiveUpTo ((z / (m * k)) / l),
            EulerSpec.mangoldtTwist g l * g n * W k (l * n) *
              Complex.ofReal ((↑(l * n) : ℝ) ^ (-β))) := by
    refine continuous_const.mul (continuous_cutSum _ _ fun l hl => continuous_cutSum _ _
      fun n hn => ?_)
    exact continuous_const.mul (continuous_powerShift (l * n)
      (Nat.mul_pos (mem_positiveUpTo.mp hl).1 (mem_positiveUpTo.mp hn).1))
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · unfold weightedTriple
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [intervalIntegral.integral_const_mul,
        integrate_mangoldt_pair g (roughMultiplicative hf y), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      dsimp only [g, W]
      ring
    · exact fun k _ => (hc m k).intervalIntegrable _ _
  · exact fun m _ => (continuous_cutSum _ _ fun k _ => hc m k).intervalIntegrable _ _

private theorem integrate_first_shift (f : ArithmeticSequence) (hf : CompletelyMultiplicative f)
    (y z : ℝ) :
    (∫ α in (0 : ℝ)..shiftLimit y, weightedTriple f y z α (fun _ => 1)) =
      (∑ j ∈ positiveUpTo z, f j) - firstRemainder f y z := by
  have he (α : ℝ) :
      weightedTriple f y z α (fun _ => 1) =
        ∑ m ∈ positiveUpTo z, smoothPart f y m *
          ∑ k ∈ positiveUpTo (z / m), ∑ n ∈ positiveUpTo ((z / m) / k),
            roughMangoldt f y k * roughPart f y n * (1 : ℂ) *
              Complex.ofReal ((↑(k * n) : ℝ) ^ (-α)) := by
    simp [weightedTriple, div_div]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · unfold firstRemainder
    have hsum :
        (∑ m ∈ positiveUpTo z, smoothPart f y m *
          ∑ n ∈ positiveUpTo (z / m), roughPart f y n) = ∑ j ∈ positiveUpTo z, f j := by
      simp_rw [Finset.mul_sum]
      rw [regroup_pairs]
      exact Finset.sum_congr rfl fun j hj =>
        factorization_conditional f hf y j (mem_positiveUpTo.mp hj).1
    rw [← hsum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [intervalIntegral.integral_const_mul]
    change smoothPart f y m * (∫ α in (0 : ℝ)..shiftLimit y,
      ∑ k ∈ positiveUpTo (z / m), ∑ n ∈ positiveUpTo ((z / m) / k),
        EulerSpec.mangoldtTwist (roughPart f y) k * roughPart f y n * (1 : ℂ) *
          Complex.ofReal ((↑(k * n) : ℝ) ^ (-α))) = _
    rw [integrate_mangoldt_pair _ (roughMultiplicative hf y) _ _ (fun _ => 1), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  · intro m hm
    have hc : Continuous (fun α : ℝ => smoothPart f y m *
        ∑ k ∈ positiveUpTo (z / m), ∑ n ∈ positiveUpTo ((z / m) / k),
          roughMangoldt f y k * roughPart f y n * (1 : ℂ) *
            Complex.ofReal ((↑(k * n) : ℝ) ^ (-α))) := by
      refine continuous_const.mul (continuous_cutSum _ _ fun k hk => continuous_cutSum _ _
        fun n hn => ?_)
      exact continuous_const.mul (continuous_powerShift (k * n)
        (Nat.mul_pos (mem_positiveUpTo.mp hk).1 (mem_positiveUpTo.mp hn).1))
    exact hc.intervalIntegrable _ _

theorem integralIdentity_conditional : integralIdentityStatement := by
  intro f hf y z _ _
  unfold commonIntegral
  simp_rw [integrate_second_shift f hf]
  have he (α : ℝ) :
      weightedTriple f y z α (fun n => 1 - Complex.ofReal ((n : ℝ) ^ (-(2 * shiftLimit y)))) =
        weightedTriple f y z α (fun _ => 1) -
          weightedTriple f y z α (fun n => Complex.ofReal ((n : ℝ) ^ (-(2 * shiftLimit y)))) := by
    simp only [weightedTriple, mul_sub, Finset.sum_sub_distrib]
  simp_rw [he]
  rw [intervalIntegral.integral_sub ((continuous_triple _ _ _ _).intervalIntegrable _ _)
    ((continuous_triple _ _ _ _).intervalIntegrable _ _), integrate_first_shift f hf]
  congr 1
  unfold secondRemainder
  apply intervalIntegral.integral_congr
  intro α hα
  unfold weightedTriple
  refine Finset.sum_congr rfl fun m hm => ?_
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun n hn => ?_
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_positiveUpTo.mp hn).1
  rw [Nat.cast_mul, Real.mul_rpow hk0 hn0.le, Complex.ofReal_mul]
  rw [show -2 * shiftLimit y - α = -α + -(2 * shiftLimit y) by ring,
    Real.rpow_add hn0, Complex.ofReal_mul]
  ring


private theorem swap_pairs {M : Type*} [AddCommMonoid M] (V : ℝ) (F : ℕ → ℕ → M) :
    (∑ a ∈ positiveUpTo V, ∑ b ∈ positiveUpTo (V / a), F a b) =
      ∑ b ∈ positiveUpTo V, ∑ a ∈ positiveUpTo (V / b), F a b := by
  rw [regroup_pairs, regroup_pairs]
  exact Finset.sum_congr rfl fun n _ =>
    (Nat.sum_divisorsAntidiagonal F).symm.trans (Nat.sum_divisorsAntidiagonal' F)

private theorem psi_bound {V : ℝ} (hV : 0 ≤ V) :
    (∑ d ∈ positiveUpTo V, vonMangoldt d) ≤ (Real.log 4 + 4) * V := by
  calc
    _ ≤ ∑ d ∈ Finset.Icc 0 ⌊V⌋₊, vonMangoldt d :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_left (by norm_num)) (fun _ _ _ => vonMangoldt_nonneg)
    _ = Chebyshev.psi V := (Chebyshev.psi_eq_sum_Icc _).symm
    _ ≤ _ := Chebyshev.psi_le_const_mul_self hV

private theorem log_moment (g : ℕ → ℝ)
    (hg : ∀ n : ℕ, 0 < n → 0 ≤ g n ∧ g n ≤ 1)
    (hm : ∀ m n : ℕ, 0 < m → 0 < n → g (m * n) = g m * g n)
    {V : ℝ} (hV : 0 ≤ V) :
    (∑ n ∈ positiveUpTo V, g n * Real.log n) ≤
      (Real.log 4 + 4) * V * ∑ n ∈ positiveUpTo V, g n / (n : ℝ) := by
  have hlog :
      (∑ n ∈ positiveUpTo V, g n * Real.log n) =
        ∑ m ∈ positiveUpTo V, ∑ k ∈ positiveUpTo (V / m), g m * g k * vonMangoldt k := by
    rw [regroup_pairs]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 := (mem_positiveUpTo.mp hn).1
    rw [← LocalUniformity.Euler.mangoldt_divisor.1 n hn0, Finset.mul_sum,
      ← Nat.sum_divisorsAntidiagonal (fun m k => g m * g k * vonMangoldt k),
      Nat.sum_divisorsAntidiagonal' (fun m k => g m * g k * vonMangoldt k)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd := Nat.dvd_of_mem_divisors hk
    rw [← hm _ k (Nat.div_pos (Nat.le_of_dvd hn0 hkd) (Nat.pos_of_dvd_of_pos hkd hn0))
      (Nat.pos_of_dvd_of_pos hkd hn0), Nat.div_mul_cancel hkd]
  rw [hlog, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm0 => ?_
  have hm := (mem_positiveUpTo.mp hm0).1
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have he : (∑ k ∈ positiveUpTo (V / m), g m * vonMangoldt k) =
      g m * (∑ k ∈ positiveUpTo (V / m), vonMangoldt k) := (Finset.mul_sum ..).symm
  calc
    _ ≤ ∑ k ∈ positiveUpTo (V / m), g m * vonMangoldt k := by
      exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (hg m hm).1 (hg k (mem_positiveUpTo.mp hk).1).2) vonMangoldt_nonneg
    _ ≤ g m * ((Real.log 4 + 4) * (V / m)) := by
      rw [he]
      exact mul_le_mul_of_nonneg_left (psi_bound (div_nonneg hV hmpos.le)) (hg m hm).1
    _ = _ := by ring

private theorem extend_harmonic {g : ℕ → ℝ} (hg : ∀ n : ℕ, 0 < n → 0 ≤ g n)
    {V Z : ℝ} (hVZ : V ≤ Z) :
    (∑ n ∈ positiveUpTo V, g n / (n : ℝ)) ≤ ∑ n ∈ positiveUpTo Z, g n / (n : ℝ) :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hn => mem_positiveUpTo.mpr ⟨(mem_positiveUpTo.mp hn).1,
      (mem_positiveUpTo.mp hn).2.trans hVZ⟩)
    (fun n hn _ => div_nonneg (hg n (mem_positiveUpTo.mp hn).1) (Nat.cast_nonneg _))

private theorem pair_log_moment (a b : ℕ → ℝ)
    (ha : ∀ n : ℕ, 0 < n → 0 ≤ a n ∧ a n ≤ 1)
    (hb : ∀ n : ℕ, 0 < n → 0 ≤ b n ∧ b n ≤ 1)
    (ham : ∀ m n : ℕ, 0 < m → 0 < n → a (m * n) = a m * a n)
    (hbm : ∀ m n : ℕ, 0 < m → 0 < n → b (m * n) = b m * b n)
    {z : ℝ} (hz : 0 ≤ z) :
    (∑ m ∈ positiveUpTo z, ∑ n ∈ positiveUpTo (z / m),
      a m * b n * Real.log (↑(m * n) : ℝ)) ≤
      2 * (Real.log 4 + 4) * z *
        (∑ m ∈ positiveUpTo z, a m / (m : ℝ)) * (∑ n ∈ positiveUpTo z, b n / (n : ℝ)) := by
  have hinner (u v : ℕ → ℝ) (hu : ∀ n : ℕ, 0 < n → 0 ≤ u n ∧ u n ≤ 1)
      (hv : ∀ n : ℕ, 0 < n → 0 ≤ v n ∧ v n ≤ 1)
      (hvm : ∀ m n : ℕ, 0 < m → 0 < n → v (m * n) = v m * v n) :
      (∑ m ∈ positiveUpTo z, ∑ n ∈ positiveUpTo (z / m), u m * (v n * Real.log n)) ≤
        (Real.log 4 + 4) * z *
          (∑ m ∈ positiveUpTo z, u m / (m : ℝ)) * (∑ n ∈ positiveUpTo z, v n / (n : ℝ)) := by
    simp_rw [← Finset.mul_sum]
    rw [mul_assoc ((Real.log 4 + 4) * z), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm0 := (mem_positiveUpTo.mp hm).1
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    have hzm : 0 ≤ z / m := div_nonneg hz (Nat.cast_nonneg _)
    have hK : 0 ≤ (Real.log 4 + 4) * (z / m) := by positivity
    calc
      _ ≤ u m * ((Real.log 4 + 4) * (z / m) * ∑ n ∈ positiveUpTo (z / m), v n / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (log_moment v hv hvm hzm) (hu m hm0).1
      _ ≤ u m * ((Real.log 4 + 4) * (z / m) * ∑ n ∈ positiveUpTo z, v n / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (extend_harmonic (fun n hn => (hv n hn).1) (div_le_self hz hm1)) hK) (hu m hm0).1
      _ = _ := by ring
  have he :
      (∑ m ∈ positiveUpTo z, ∑ n ∈ positiveUpTo (z / m),
        a m * b n * Real.log (↑(m * n) : ℝ)) =
        (∑ m ∈ positiveUpTo z, ∑ n ∈ positiveUpTo (z / m), a m * (b n * Real.log n)) +
        (∑ m ∈ positiveUpTo z, ∑ n ∈ positiveUpTo (z / m), b m * (a n * Real.log n)) := by
    rw [← swap_pairs z (fun n m => b m * (a n * Real.log n)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hmp : (m : ℝ) ≠ 0 := by exact_mod_cast (mem_positiveUpTo.mp hm).1.ne'
    have hnp : (n : ℝ) ≠ 0 := by exact_mod_cast (mem_positiveUpTo.mp hn).1.ne'
    rw [Nat.cast_mul, Real.log_mul hmp hnp]
    ring
  rw [he]
  exact (add_le_add (hinner a b ha hb hbm) (hinner b a hb ha ham)).trans_eq (by ring)


private theorem smoothMultiplicative {f : ArithmeticSequence} (hm : CompletelyMultiplicative f)
    (y : ℝ) : CompletelyMultiplicative (smoothPart f y) := by
  intro m n hm0 hn0
  simp only [smoothPart, mem_smooth_iff, Nat.primeFactors_mul hm0.ne' hn0.ne',
    Finset.mem_union, or_imp,
    forall_and, hm m n hm0 hn0]
  split_ifs <;> simp_all

private theorem smooth_norm_le {f : ArithmeticSequence} (hf : OneBounded f) (y : ℝ)
    {n : ℕ} (hn : 0 < n) : ‖smoothPart f y n‖ ≤ ‖smoothPart unitSequence y n‖ := by
  unfold smoothPart
  split_ifs
  · simpa [unitSequence] using hf n hn
  · rfl

private theorem rough_norm_le {f : ArithmeticSequence} (hf : OneBounded f) (y : ℝ)
    {n : ℕ} (hn : 0 < n) : ‖roughPart f y n‖ ≤ ‖roughPart unitSequence y n‖ := by
  unfold roughPart
  split_ifs
  · simpa [unitSequence] using hf n hn
  · rfl

private theorem norm_smooth_unit (y : ℝ) (n : ℕ) :
    Complex.ofReal ‖smoothPart unitSequence y n‖ = smoothPart unitSequence y n := by
  unfold smoothPart
  split_ifs <;> simp [unitSequence]

private theorem norm_rough_unit (y : ℝ) (n : ℕ) :
    Complex.ofReal ‖roughPart unitSequence y n‖ = roughPart unitSequence y n := by
  unfold roughPart
  split_ifs <;> simp [unitSequence]

private theorem log_of_cutoff (z : ℝ) (hz : 1 < z) {H : ℕ → ℝ}
    (hH : ∀ n ∈ positiveUpTo z, 0 ≤ H n ∧ H n ≤ 1) :
    (∑ n ∈ positiveUpTo z, H n) ≤ Real.sqrt z +
      (2 / Real.log z) * (∑ n ∈ positiveUpTo z, H n * Real.log n) := by
  have hlog : 0 < Real.log z := Real.log_pos hz
  have hs : Real.sqrt z ≤ z := by
    nlinarith [Real.sq_sqrt (show 0 ≤ z by linarith), Real.sqrt_nonneg z]
  have hsubset : positiveUpTo (Real.sqrt z) ⊆ positiveUpTo z :=
    fun n hn => mem_positiveUpTo.mpr
      ⟨(mem_positiveUpTo.mp hn).1, (mem_positiveUpTo.mp hn).2.trans hs⟩
  rw [← Finset.sum_sdiff hsubset]
  have hsmall : (∑ n ∈ positiveUpTo (Real.sqrt z), H n) ≤ Real.sqrt z := by
    calc
      _ ≤ ∑ _n ∈ positiveUpTo (Real.sqrt z), (1 : ℝ) :=
        Finset.sum_le_sum fun n hn => (hH n (hsubset hn)).2
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, positiveUpTo, Nat.card_Icc]
        simpa using Nat.floor_le (Real.sqrt_nonneg z)
  have hbig : (∑ n ∈ positiveUpTo z \ positiveUpTo (Real.sqrt z), H n) ≤
      (2 / Real.log z) * (∑ n ∈ positiveUpTo z, H n * Real.log n) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun n hn => ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun n hn _ => ?_))
    · obtain ⟨hn, hn'⟩ := Finset.mem_sdiff.mp hn
      have hn0 := (mem_positiveUpTo.mp hn).1
      have hs' : Real.sqrt z < n := lt_of_not_ge (fun h => hn' (mem_positiveUpTo.mpr ⟨hn0, h⟩))
      have hnl := Real.log_le_log (Real.sqrt_pos.mpr (by linarith : 0 < z)) hs'.le
      rw [Real.log_sqrt (by linarith : 0 ≤ z)] at hnl
      have h : 1 ≤ (2 / Real.log z) * Real.log n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
        linarith
      calc
        _ ≤ H n * ((2 / Real.log z) * Real.log n) := le_mul_of_one_le_right (hH n hn).1 h
        _ = _ := by ring
    · exact mul_nonneg (by positivity) (mul_nonneg (hH n hn).1
        (Real.log_nonneg (by exact_mod_cast (mem_positiveUpTo.mp hn).1)))
  linarith

private theorem harmonic_norm_term (g : ArithmeticSequence) {r : ℝ} {n : ℕ} (hn : 0 < n) :
    ‖LSeries.term g (onLine (1 + r) 0) n‖ = ‖g n‖ * (n : ℝ) ^ (-r) / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [LSeries.norm_term_eq, onLine_re, ite_eq_right hn.ne', Real.rpow_add hn0, Real.rpow_one,
    Real.rpow_neg hn0.le]
  ring

private theorem first_bound (hprod : PrimeEstimatesSpec.primeProductStatement) :
    ∃ C Y : ℝ, 0 < C ∧ Real.exp 4 ≤ Y ∧ ∀ y z : ℝ, Y ≤ y → 1 < z →
      ∀ f : ArithmeticSequence, OneBounded f →
        ‖firstRemainder f y z‖ ≤ C * (z * Real.log y / Real.log z) := by
  obtain ⟨Cs, Ys, hCs, _, hs⟩ := smooth_bound hprod
  obtain ⟨Cr, Yr, hCr, hYr, hr⟩ := rough_bound hprod
  let K : ℝ := Real.log 4 + 4
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨2 + 4 * K * Cs * Cr, max Ys Yr, by positivity, hYr.trans (le_max_right _ _), ?_⟩
  intro y z hy hz f hf
  have hy' : Real.exp 4 ≤ y := hYr.trans ((le_max_right _ _).trans hy)
  have hlogy : 1 ≤ Real.log y := by
    have hh := Real.log_le_log (Real.exp_pos 4) hy'
    rw [Real.log_exp] at hh
    linarith
  have hlogz := Real.log_pos hz
  have hη := (eta_bounds hy').1
  let a : ℕ → ℝ := fun m => ‖smoothPart unitSequence y m‖
  let b : ℕ → ℝ := fun n => ‖roughPart unitSequence y n‖ * (n : ℝ) ^ (-shiftLimit y)
  have ha (m : ℕ) (hm : 0 < m) : 0 ≤ a m ∧ a m ≤ 1 := by
    constructor
    · exact norm_nonneg _
    · unfold a smoothPart
      split_ifs <;> simp [unitSequence]
  have hb (n : ℕ) (hn : 0 < n) : 0 ≤ b n ∧ b n ≤ 1 := by
    constructor
    · exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · have hp : (n : ℝ) ^ (-shiftLimit y) ≤ 1 := by
        rw [← Real.rpow_zero (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
      exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (roughOneBounded unit_bounded y n hn)).trans hp
  have ham (m n : ℕ) (hm : 0 < m) (hn : 0 < n) : a (m * n) = a m * a n := by
    dsimp [a]
    rw [smoothMultiplicative unit_multiplicative y m n hm hn, norm_mul]
  have hbm (m n : ℕ) (hm : 0 < m) (hn : 0 < n) : b (m * n) = b m * b n := by
    dsimp [b]
    rw [roughMultiplicative unit_multiplicative y m n hm hn, norm_mul,
      Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring
  let H (j : ℕ) : ℝ := ∑ d ∈ j.divisors, a d * b (j / d)
  have hH j (hj : j ∈ positiveUpTo z) : 0 ≤ H j ∧ H j ≤ 1 := by
    have hj0 := (mem_positiveUpTo.mp hj).1
    constructor
    · exact Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · have hunit : (∑ d ∈ j.divisors,
          a d * ‖roughPart unitSequence y (j / d)‖) = 1 := by
        apply Complex.ofReal_injective
        push_cast
        simp_rw [a, norm_smooth_unit, norm_rough_unit]
        exact factorization_conditional unitSequence unit_multiplicative y j hj0
      rw [← hunit]
      refine Finset.sum_le_sum fun d hd => ?_
      have hdvd := Nat.dvd_of_mem_divisors hd
      have hjd := Nat.div_pos (Nat.le_of_dvd hj0 hdvd) (Nat.pos_of_dvd_of_pos hdvd hj0)
      have hp : (↑(j / d) : ℝ) ^ (-shiftLimit y) ≤ 1 := by
        rw [← Real.rpow_zero (↑(j / d) : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hjd) (by linarith)
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) hp) (norm_nonneg _)
  have hnorm : ‖firstRemainder f y z‖ ≤ ∑ j ∈ positiveUpTo z, H j := by
    unfold firstRemainder
    rw [show (∑ j ∈ positiveUpTo z, H j) =
      ∑ m ∈ positiveUpTo z, ∑ n ∈ positiveUpTo (z / m), a m * b n from
        (regroup_pairs z (fun m n => a m * b n)).symm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (smooth_norm_le hf y (mem_positiveUpTo.mp hm).1) (rough_norm_le hf y (mem_positiveUpTo.mp hn).1)
        (norm_nonneg _) (norm_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg n) _) |>.trans_eq
          (by dsimp [a, b]; ring)
  have haH : (∑ m ∈ positiveUpTo z, a m / (m : ℝ)) ≤ Cs * Real.log y := by
    obtain ⟨hsa, hsb⟩ := hs y ((le_max_left _ _).trans hy) unitSequence unit_bounded (onLine 1 0)
      (by rw [onLine_re]; linarith)
    refine le_trans ?_ hsb
    refine le_trans (Finset.sum_le_sum fun n hn => ?_) (hsa.sum_le_tsum _ fun _ _ => norm_nonneg _)
    simpa [a] using (harmonic_norm_term (smoothPart unitSequence y) (r := 0)
      (mem_positiveUpTo.mp hn).1).ge
  have hbH : (∑ n ∈ positiveUpTo z, b n / (n : ℝ)) ≤ Cr := by
    obtain ⟨hra, hrb⟩ := hr y ((le_max_right _ _).trans hy) unitSequence unit_bounded 1 le_rfl (by norm_num)
    refine le_trans ?_ hrb
    refine le_trans (Finset.sum_le_sum fun n hn => ?_) (hra.sum_le_tsum _ fun _ _ => norm_nonneg _)
    simpa [b] using (harmonic_norm_term (roughPart unitSequence y) (r := shiftLimit y)
      (mem_positiveUpTo.mp hn).1).ge
  have hmoment : (∑ j ∈ positiveUpTo z, H j * Real.log j) ≤ 2 * K * z * (Cs * Real.log y) * Cr := by
    dsimp [H]
    simp_rw [Finset.sum_mul]
    have he (j : ℕ) (d : ℕ) (hd : d ∈ j.divisors) :
        a d * b (j / d) * Real.log j =
          a d * b (j / d) * Real.log (↑(d * (j / d)) : ℝ) := by
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    calc
      _ = ∑ m ∈ positiveUpTo z, ∑ n ∈ positiveUpTo (z / m),
          a m * b n * Real.log (↑(m * n) : ℝ) := by
        rw [regroup_pairs]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl (he j)
      _ ≤ _ := (pair_log_moment a b ha hb ham hbm (by linarith)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left haH (by positivity)) hbH
          (Finset.sum_nonneg fun n hn => div_nonneg (hb n (mem_positiveUpTo.mp hn).1).1 (Nat.cast_nonneg _))
          (by positivity))
  have hsqrt : Real.sqrt z ≤ 2 * (z * Real.log y / Real.log z) := by
    have hp := Real.sqrt_pos.mpr (show 0 < z by linarith)
    have hl := Real.log_le_sub_one_of_pos hp
    have he := Real.log_sqrt (show 0 ≤ z by linarith)
    have hm := mul_le_mul_of_nonneg_left (show Real.log z ≤ 2 * Real.sqrt z by linarith) hp.le
    rw [show Real.sqrt z * (2 * Real.sqrt z) = 2 * z by nlinarith [Real.sq_sqrt (le_of_lt (zero_lt_one.trans hz))]] at hm
    rw [← mul_div_assoc, le_div_iff₀ hlogz]
    nlinarith
  calc
    _ ≤ Real.sqrt z + (2 / Real.log z) * ∑ j ∈ positiveUpTo z, H j * Real.log j :=
      hnorm.trans (log_of_cutoff z hz hH)
    _ ≤ 2 * (z * Real.log y / Real.log z) +
        (2 / Real.log z) * (2 * K * z * (Cs * Real.log y) * Cr) :=
      add_le_add hsqrt (mul_le_mul_of_nonneg_left hmoment (by positivity))
    _ = _ := by ring


open MeasureTheory in
private theorem weighted_psi_bound {V α : ℝ} (hV : 0 ≤ V) (hα : α ∈ Set.Icc 0 (1 / 2 : ℝ)) :
    (∑ k ∈ positiveUpTo V, vonMangoldt k * (k : ℝ) ^ (-α)) ≤
      2 * (Real.log 4 + 4) * V ^ (1 - α) := by
  let K : ℝ := Real.log 4 + 4
  have hK : 0 < K := by dsimp [K]; positivity
  by_cases hV2 : 2 ≤ V
  · let W (t : ℝ) := t ^ (-α)
    have hder t (ht : 0 < t) : HasDerivAt W ((-α) * t ^ (-α - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have hrpow_cont (r : ℝ) : ContinuousOn (fun t : ℝ => t ^ r) (Set.Icc 2 V) := by
      intro t ht
      exact (Real.continuousAt_rpow_const t r (Or.inl (show t ≠ 0 by linarith [ht.1]))).continuousWithinAt
    have hder_int : IntegrableOn (deriv W) (Set.Icc 2 V) := by
      refine (((continuousOn_const (c := -α)).mul (hrpow_cont (-α - 1))).integrableOn_compact isCompact_Icc).congr ?_
      exact (ae_restrict_mem measurableSet_Icc).mono fun t ht =>
        (hder t (by linarith [ht.1])).deriv.symm
    have hAbel := sum_mul_eq_sub_integral_mul₁ (fun n => vonMangoldt n)
      (f := W) (by simp) (by simp) V
      (fun t ht => (hder t (by linarith [ht.1])).differentiableAt) hder_int
    simp_rw [← Chebyshev.psi_eq_sum_Icc] at hAbel
    rw [← intervalIntegral.integral_of_le hV2] at hAbel
    have hsum :
        (∑ k ∈ positiveUpTo V, vonMangoldt k * (k : ℝ) ^ (-α)) =
          W V * Chebyshev.psi V - ∫ t in (2 : ℝ)..V, deriv W t * Chebyshev.psi t := by
      rw [← hAbel]
      have hzeros : (∑ k ∈ positiveUpTo V, W k * vonMangoldt k) =
          ∑ k ∈ Finset.Icc 0 ⌊V⌋₊, W k * vonMangoldt k := by
        apply Finset.sum_subset (Finset.Icc_subset_Icc_left (by norm_num))
        intro k hk hk'
        have hk0 : k = 0 := by
          simp only [Finset.mem_Icc] at hk hk'; omega
        simp [hk0]
      rw [← hzeros]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hint : IntervalIntegrable (fun t => deriv W t * Chebyshev.psi t) volume 2 V := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hV2]
      simpa only [Chebyshev.psi_eq_sum_Icc] using
        integrableOn_mul_sum_Icc (fun n => vonMangoldt n) (a := 2) (b := V) (by norm_num) hder_int
    have hlint :
        (∫ t in (2 : ℝ)..V, -(K * α * t ^ (-α))) ≤
          ∫ t in (2 : ℝ)..V, deriv W t * Chebyshev.psi t := by
      refine intervalIntegral.integral_mono_on hV2
        ((continuousOn_const.mul (hrpow_cont (-α))).neg.intervalIntegrable_of_Icc hV2) hint ?_
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hmul : t ^ (-α - 1) * t = t ^ (-α) := by
        rw [Real.rpow_sub_one ht0.ne', div_mul_cancel₀ _ ht0.ne']
      have hp := Chebyshev.psi_le_const_mul_self ht0.le
      have h := mul_le_mul_of_nonneg_left hp
        (mul_nonneg hα.1 (Real.rpow_nonneg ht0.le (-α - 1)))
      rw [(hder t ht0).deriv, ← hmul]
      linarith only [show α * t ^ (-α - 1) * (K * t) =
        K * α * (t ^ (-α - 1) * t) by ring, h]
    simp only [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hlint
    have hα' : α ≤ 1 / 2 := hα.2
    have hab : 0 < 1 - α := by linarith
    have hi : (∫ t in (2 : ℝ)..V, t ^ (-α)) ≤ V ^ (1 - α) / (1 - α) := by
      rw [integral_rpow (Or.inl (show -1 < -α by linarith)),
        show -α + 1 = 1 - α by ring]
      exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hab.le
    have hvpow : W V * V = V ^ (1 - α) := by
      dsimp [W]
      rw [show -α = (1 - α) - 1 by ring, Real.rpow_sub_one (by linarith : V ≠ 0),
        div_mul_cancel₀ _ (by linarith)]
    have hv : W V * Chebyshev.psi V ≤ K * V ^ (1 - α) := by
      calc
        _ ≤ W V * (K * V) := mul_le_mul_of_nonneg_left
          (Chebyshev.psi_le_const_mul_self hV) (by dsimp [W]; positivity)
        _ = _ := by rw [← hvpow]; ring
    have hiall : K * α * (∫ t in (2 : ℝ)..V, t ^ (-α)) ≤ K * V ^ (1 - α) := by
      refine (mul_le_mul_of_nonneg_left hi (mul_nonneg hK.le hα.1)).trans ?_
      rw [mul_assoc, ← mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hK.le
      apply (div_le_iff₀ hab).2
      exact (mul_le_mul_of_nonneg_right (show α ≤ 1 - α by linarith)
        (Real.rpow_nonneg hV (1 - α))).trans_eq (mul_comm _ _)
    rw [hsum]
    change _ ≤ 2 * K * V ^ (1 - α)
    linarith
  · have hz : (∑ k ∈ positiveUpTo V, vonMangoldt k * (k : ℝ) ^ (-α)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      obtain ⟨hk0, hkV⟩ := mem_positiveUpTo.mp hk
      have hklt : k < 2 := by exact_mod_cast hkV.trans_lt (lt_of_not_ge hV2)
      have hk1 : k = 1 := by omega
      simp [hk1]
    rw [hz]
    positivity

private theorem norm_term_rpow (g : ArithmeticSequence) {σ : ℝ} {n : ℕ} (hn : 0 < n) :
    ‖LSeries.term g (onLine σ 0) n‖ = ‖g n‖ * (n : ℝ) ^ (-σ) := by
  rw [LSeries.norm_term_eq, onLine_re, ite_eq_right hn.ne', Real.rpow_neg (Nat.cast_nonneg _),
    div_eq_mul_inv]

private theorem continuous_second_integrand (f : ArithmeticSequence) (y z : ℝ) :
    Continuous (fun α : ℝ =>
      ∑ m ∈ positiveUpTo z, ∑ k ∈ positiveUpTo (z / m), ∑ n ∈ positiveUpTo (z / (m * k)),
        smoothPart f y m * roughMangoldt f y k * roughPart f y n *
          Complex.ofReal ((k : ℝ) ^ (-α)) * Complex.ofReal ((n : ℝ) ^ (-2 * shiftLimit y - α))) := by
  refine continuous_cutSum _ _ fun m hm => continuous_cutSum _ _ fun k hk =>
    continuous_cutSum _ _ fun n hn => ?_
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (mem_positiveUpTo.mp hn).1.ne'
  exact (continuous_const.mul (continuous_powerShift k (mem_positiveUpTo.mp hk).1)).mul
    (Complex.continuous_ofReal.comp ((Real.continuous_const_rpow hn').comp
      (continuous_const.sub continuous_id)))

private theorem second_integrand_bound (hprod : PrimeEstimatesSpec.primeProductStatement) :
    ∃ C Y : ℝ, 0 < C ∧ Real.exp 4 ≤ Y ∧ ∀ y z : ℝ, Y ≤ y → 1 < z →
      ∀ f : ArithmeticSequence, OneBounded f → ∀ α ∈ Set.Icc 0 (shiftLimit y),
        ‖∑ m ∈ positiveUpTo z, ∑ k ∈ positiveUpTo (z / m), ∑ n ∈ positiveUpTo (z / (m * k)),
          smoothPart f y m * roughMangoldt f y k * roughPart f y n *
            Complex.ofReal ((k : ℝ) ^ (-α)) * Complex.ofReal ((n : ℝ) ^ (-2 * shiftLimit y - α))‖ ≤
          C * z ^ (1 - α) * Real.log y := by
  obtain ⟨Cs, Ys, hCs, _, hs⟩ := smooth_bound hprod
  obtain ⟨Cr, Yr, hCr, hYr, hr⟩ := rough_bound hprod
  let K : ℝ := 2 * (Real.log 4 + 4)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K * Cs * Cr, max Ys Yr, by positivity, hYr.trans (le_max_right _ _), ?_⟩
  intro y z hy hz f hf α hα
  have hy' : Real.exp 4 ≤ y := hYr.trans ((le_max_right _ _).trans hy)
  have hα' : α ∈ Set.Icc 0 (1 / 2 : ℝ) := ⟨hα.1, by linarith [hα.2, (eta_bounds hy').2]⟩
  have hz0 : 0 < z := by linarith
  have hl : 0 ≤ Real.log y := Real.log_nonneg (by linarith [Real.add_one_le_exp 4])
  let A (m : ℕ) := ‖smoothPart f y m‖ * (m : ℝ) ^ (-(1 - α))
  let B (n : ℕ) := ‖roughPart f y n‖ * (n : ℝ) ^ (-(1 + 2 * shiftLimit y))
  have hA m : 0 ≤ A m := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hB n : 0 ≤ B n := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨hsa, hsb⟩ := hs y ((le_max_left _ _).trans hy) f hf (onLine (1 - α) 0)
    (by rw [onLine_re]; linarith [hα.2, (eta_bounds hy').1])
  obtain ⟨hra, hrb⟩ := hr y ((le_max_right _ _).trans hy) f hf 2 (by norm_num) le_rfl
  have hAs : (∑ m ∈ positiveUpTo z, A m) ≤ Cs * Real.log y := by
    refine le_trans ?_ hsb
    exact (Finset.sum_le_sum (fun n hn =>
      (norm_term_rpow _ (mem_positiveUpTo.mp hn).1).ge)).trans
        (hsa.sum_le_tsum _ fun _ _ => norm_nonneg _)
  have hBs : (∑ n ∈ positiveUpTo z, B n) ≤ Cr := by
    refine le_trans ?_ hrb
    exact (Finset.sum_le_sum (fun n hn =>
      (norm_term_rpow _ (mem_positiveUpTo.mp hn).1).ge)).trans
        (hra.sum_le_tsum _ fun _ _ => norm_nonneg _)
  have hrnorm (k : ℕ) (hk : 0 < k) : ‖roughMangoldt f y k‖ ≤ vonMangoldt k := by
    rw [roughMangoldt, EulerSpec.mangoldtTwist, norm_mul, Complex.norm_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_left vonMangoldt_nonneg (roughOneBounded hf y k hk)
  let F (m k n : ℕ) :=
    ‖smoothPart f y m‖ * vonMangoldt k * ‖roughPart f y n‖ *
      (k : ℝ) ^ (-α) * (n : ℝ) ^ (-2 * shiftLimit y - α)
  have hnorm :
      ‖∑ m ∈ positiveUpTo z, ∑ k ∈ positiveUpTo (z / m), ∑ n ∈ positiveUpTo (z / (m * k)),
          smoothPart f y m * roughMangoldt f y k * roughPart f y n *
            Complex.ofReal ((k : ℝ) ^ (-α)) * Complex.ofReal ((n : ℝ) ^ (-2 * shiftLimit y - α))‖ ≤
        ∑ m ∈ positiveUpTo z, ∑ n ∈ positiveUpTo (z / m), ∑ k ∈ positiveUpTo (z / (m * n)),
          F m k n := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    simp only [← div_div]
    rw [← swap_pairs (z / m) (F m)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    simp only [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    unfold F
    gcongr
    exact hrnorm k (mem_positiveUpTo.mp hk).1
  refine hnorm.trans ?_
  have hbnd (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
      (∑ k ∈ positiveUpTo (z / (m * n)), F m k n) ≤ K * z ^ (1 - α) * A m * B n := by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hV : 0 ≤ z / ((m : ℝ) * n) := by positivity
    have h := weighted_psi_bound hV hα'
    have he :
        (∑ k ∈ positiveUpTo (z / (m * n)), F m k n) =
          (‖smoothPart f y m‖ * ‖roughPart f y n‖ * (n : ℝ) ^ (-2 * shiftLimit y - α)) *
            (∑ k ∈ positiveUpTo (z / (m * n)), vonMangoldt k * (k : ℝ) ^ (-α)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk => by unfold F; ring
    rw [he]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    change _ * (K * (z / ((m : ℝ) * n)) ^ (1 - α)) = _
    rw [Real.div_rpow hz0.le (mul_pos hm' hn').le, Real.mul_rpow hm'.le hn'.le]
    unfold A B
    rw [Real.rpow_neg hm'.le,
      show -(1 + 2 * shiftLimit y) = (-2 * shiftLimit y - α) + -(1 - α) by ring,
      Real.rpow_add hn', Real.rpow_neg hn'.le]
    ring
  calc
    _ ≤ ∑ m ∈ positiveUpTo z, K * z ^ (1 - α) * A m * ∑ n ∈ positiveUpTo (z / m), B n := by
      refine Finset.sum_le_sum fun m hm => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun n hn => hbnd m n (mem_positiveUpTo.mp hm).1 (mem_positiveUpTo.mp hn).1
    _ ≤ ∑ m ∈ positiveUpTo z, K * z ^ (1 - α) * A m * ∑ n ∈ positiveUpTo z, B n := by
      refine Finset.sum_le_sum fun m hm => ?_
      apply mul_le_mul_of_nonneg_left _ (by have := hA m; positivity)
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (mem_positiveUpTo.mp hm).1
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun n hn => mem_positiveUpTo.mpr ⟨(mem_positiveUpTo.mp hn).1,
          (mem_positiveUpTo.mp hn).2.trans (div_le_self hz0.le hm1)⟩) (fun n _ _ => hB n)
    _ = K * z ^ (1 - α) * (∑ m ∈ positiveUpTo z, A m) * (∑ n ∈ positiveUpTo z, B n) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ K * z ^ (1 - α) * (Cs * Real.log y) * Cr :=
      mul_le_mul (mul_le_mul_of_nonneg_left hAs (by positivity)) hBs
        (Finset.sum_nonneg fun n _ => hB n) (by positivity)
    _ = _ := by ring


private theorem integral_decaying_power {z η : ℝ} (hz : 1 < z) :
    (∫ α in (0 : ℝ)..η, z ^ (-α)) ≤ 1 / Real.log z := by
  have hl := Real.log_pos hz
  have h := integral_log_power (zero_lt_one.trans hz) η
  simp only [← Complex.ofReal_mul, intervalIntegral.integral_ofReal, ← Complex.ofReal_one,
    ← Complex.ofReal_sub] at h
  have he := Complex.ofReal_injective h
  rw [intervalIntegral.integral_const_mul] at he
  apply (le_div_iff₀ hl).2
  rw [mul_comm, he]
  exact sub_le_self _ (Real.rpow_nonneg (zero_lt_one.trans hz).le _)

private theorem second_bound (hprod : PrimeEstimatesSpec.primeProductStatement) :
    ∃ C Y : ℝ, 0 < C ∧ Real.exp 4 ≤ Y ∧ ∀ y z : ℝ, Y ≤ y → 1 < z →
      ∀ f : ArithmeticSequence, OneBounded f →
        ‖secondRemainder f y z‖ ≤ C * (z * Real.log y / Real.log z) := by
  obtain ⟨C, Y, hC, hY, H⟩ := second_integrand_bound hprod
  refine ⟨C, Y, hC, hY, ?_⟩
  intro y z hy hz f hf
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hy' : Real.exp 4 ≤ y := hY.trans hy
  have hη := (eta_bounds hy').1
  let G (α : ℝ) : ℂ :=
    ∑ m ∈ positiveUpTo z, ∑ k ∈ positiveUpTo (z / m), ∑ n ∈ positiveUpTo (z / (m * k)),
      smoothPart f y m * roughMangoldt f y k * roughPart f y n *
        Complex.ofReal ((k : ℝ) ^ (-α)) * Complex.ofReal ((n : ℝ) ^ (-2 * shiftLimit y - α))
  have hGc : Continuous G := continuous_second_integrand f y z
  have hmaj (α : ℝ) (hα : α ∈ Set.Icc 0 (shiftLimit y)) :
      ‖G α‖ ≤ (C * z * Real.log y) * z ^ (-α) := by
    refine (H y z hy hz f hf α hα).trans_eq ?_
    rw [show 1 - α = 1 + -α by ring, Real.rpow_add hz0, Real.rpow_one]
    ring
  have hc : Continuous (fun α : ℝ => (C * z * Real.log y) * z ^ (-α)) :=
    continuous_const.mul ((Real.continuous_const_rpow hz0.ne').comp continuous_neg)
  change ‖∫ α in (0 : ℝ)..shiftLimit y, G α‖ ≤ _
  calc
    _ ≤ ∫ α in (0 : ℝ)..shiftLimit y, ‖G α‖ :=
      intervalIntegral.norm_integral_le_integral_norm hη.le
    _ ≤ ∫ α in (0 : ℝ)..shiftLimit y, (C * z * Real.log y) * z ^ (-α) :=
      intervalIntegral.integral_mono_on hη.le (hGc.norm.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _) hmaj
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      have hly : 0 ≤ Real.log y := Real.log_nonneg (by linarith [Real.add_one_le_exp 4])
      exact (mul_le_mul_of_nonneg_left (integral_decaying_power hz)
        (by positivity : 0 ≤ C * z * Real.log y)).trans_eq (by ring)

theorem integralEstimate_conditional (hprod : PrimeEstimatesSpec.primeProductStatement) :
    integralEstimateStatement := by
  obtain ⟨C₁, Y₁, hC₁, hY₁, H₁⟩ := first_bound hprod
  obtain ⟨C₂, Y₂, hC₂, hY₂, H₂⟩ := second_bound hprod
  intro Δ hΔ _
  let Y := max Y₁ Y₂
  have hY : Real.exp 4 ≤ Y := hY₁.trans (le_max_left _ _)
  refine ⟨2 * (C₁ + C₂), Real.exp Y, by positivity,
    by linarith [Real.add_one_le_exp Y, Real.add_one_le_exp 4], ?_⟩
  intro X w hX hw hw' f hf hm _ z hz
  let y := splitPoint Δ X w
  have hXL : Y ≤ Real.log X := by
    rw [← Real.log_exp Y]
    exact Real.log_le_log (Real.exp_pos _) hX
  have hXL1 : 1 ≤ Real.log X := by linarith [Real.add_one_le_exp 4]
  have hρ : 0 < WidthSpec.rho0 Δ := by
    exact lt_min (by positivity) (by norm_num)
  have hρ' : WidthSpec.rho0 Δ ≤ 1 / 16 := min_le_right _ _
  have hy : Y ≤ y := hXL.trans (le_max_of_le_right (by
    conv_lhs => rw [← Real.rpow_one (Real.log X)]
    exact Real.rpow_le_rpow_of_exponent_le hXL1
      ((le_div_iff₀ hρ).2 (by linarith))))
  have hX0 : 0 < X := (Real.exp_pos Y).trans_le hX
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  have hlogz : Real.log X / 2 ≤ Real.log z := by
    rcases hz with rfl | rfl
    · linarith
    · rw [Real.log_div hX0.ne' hw0.ne']
      have hl := Real.log_le_log hw0 hw'
      rw [Real.log_rpow hX0] at hl
      linarith
  have hz0 : 0 < z := by rcases hz with rfl | rfl <;> positivity
  have hz1 : 1 < z := by
    by_contra! h
    have := Real.log_nonpos hz0.le h
    linarith
  have hy1 : 1 < y := by linarith [Real.add_one_le_exp 4, hY.trans hy]
  have hle : z * Real.log y / Real.log z ≤ 2 * (z * Real.log y / Real.log X) := by
    have hlx : 0 < Real.log X := by linarith
    have hlz : 0 < Real.log z := Real.log_pos hz1
    have hnum : 0 ≤ z * Real.log y := mul_nonneg hz0.le (Real.log_nonneg hy1.le)
    calc
      _ ≤ z * Real.log y / (Real.log X / 2) :=
        div_le_div_of_nonneg_left hnum (by positivity) hlogz
      _ = _ := by ring
  have h₁ := (H₁ y z ((le_max_left _ _).trans hy) hz1 f hf).trans
    (mul_le_mul_of_nonneg_left hle hC₁.le)
  have h₂ := (H₂ y z ((le_max_right _ _).trans hy) hz1 f hf).trans
    (mul_le_mul_of_nonneg_left hle hC₂.le)
  have he := integralIdentity_conditional f hm y z hy1 hz1.le
  let R := z * Real.log y / Real.log X
  have hR : 0 ≤ R := div_nonneg (mul_nonneg hz0.le (Real.log_nonneg hy1.le)) (by linarith)
  change ‖commonIntegral f y z - ∑ j ∈ positiveUpTo z, f j‖ ≤ 2 * (C₁ + C₂) * R ∧
    ‖firstRemainder f y z‖ ≤ 2 * (C₁ + C₂) * R ∧
    ‖secondRemainder f y z‖ ≤ 2 * (C₁ + C₂) * R
  refine ⟨?_, ?_, ?_⟩
  · rw [he, show (∑ j ∈ positiveUpTo z, f j) - firstRemainder f y z -
      secondRemainder f y z - (∑ j ∈ positiveUpTo z, f j) =
        -(firstRemainder f y z + secondRemainder f y z) by ring, norm_neg]
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by dsimp [R]; ring))
  · exact h₁.trans (by dsimp [R] at hR ⊢; nlinarith)
  · exact h₂.trans (by dsimp [R] at hR ⊢; nlinarith)

end LocalUniformity.LongConvolution

theorem _root_.«LocalUniformity».«LongConvolution».«factorization» : _root_.«LocalUniformity».«LongConvolutionSpec».«factorizationStatement» :=
  @_root_.«LocalUniformity».«LongConvolution».«factorization_conditional»
theorem _root_.«LocalUniformity».«LongConvolution».«integralEstimate» : _root_.«LocalUniformity».«LongConvolutionSpec».«integralEstimateStatement» :=
  @_root_.«LocalUniformity».«LongConvolution».«integralEstimate_conditional» (@_root_.«LocalUniformity».«PrimeEstimates».«primeProduct»)
theorem _root_.«LocalUniformity».«LongConvolution».«integralIdentity» : _root_.«LocalUniformity».«LongConvolutionSpec».«integralIdentityStatement» :=
  @_root_.«LocalUniformity».«LongConvolution».«integralIdentity_conditional»
theorem _root_.«LocalUniformity».«LongConvolution».«roughAbsolute» : _root_.«LocalUniformity».«LongConvolutionSpec».«roughAbsoluteStatement» :=
  @_root_.«LocalUniformity».«LongConvolution».«roughAbsolute_conditional» (@_root_.«LocalUniformity».«PrimeEstimates».«primeProduct»)
theorem _root_.«LocalUniformity».«LongConvolution».«smoothAbsolute» : _root_.«LocalUniformity».«LongConvolutionSpec».«smoothAbsoluteStatement» :=
  @_root_.«LocalUniformity».«LongConvolution».«smoothAbsolute_conditional» (@_root_.«LocalUniformity».«PrimeEstimates».«primeProduct»)
theorem _root_.«LocalUniformity».«LongConvolution».«smoothRatio» : _root_.«LocalUniformity».«LongConvolutionSpec».«smoothRatioStatement» :=
  @_root_.«LocalUniformity».«LongConvolution».«smoothRatio_conditional»
