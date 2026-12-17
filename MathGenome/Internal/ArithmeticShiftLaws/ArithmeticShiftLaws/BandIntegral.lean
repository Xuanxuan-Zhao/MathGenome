import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BandIntegral
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeEstimates
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RealFourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section

open MeasureTheory Set Complex
open scoped BigOperators ComplexConjugate
open LocalUniformity (primesUpTo mem_primesUpTo)

namespace ArithmeticShiftLaws.BandIntegral

abbrev bandSum := Specs.ArithmeticShiftLaws.BandIntegral.bandSum

open Specs.ArithmeticShiftLaws.BandIntegral (InBand)

/-- Convert a weighted Mertens estimate into reciprocal mass on a logarithmic interval. -/
private theorem reciprocalMass (K : ℝ)
    (hK : ∀ x y : ℝ, 3 ≤ x → x ≤ y →
      |(∑ p ∈ primesUpTo y \ primesUpTo x, Real.log (p : ℝ) / (p : ℝ)) -
        Real.log (y / x)| ≤ K)
    {A u v : ℝ} (hA : 0 < A) (h3 : Real.log 3 ≤ A) (hAu : A ≤ u) (huv : u ≤ v)
    (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ u < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ v) :
    (∑ p ∈ S, (1 : ℝ) / p) ≤ (v - u + K) / A := by
  have hsub : S ⊆ primesUpTo (Real.exp v) \ primesUpTo (Real.exp u) := by
    intro p hp
    obtain ⟨hprime, hlo, hhi⟩ := hS p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    rw [Finset.mem_sdiff, mem_primesUpTo, mem_primesUpTo]
    exact ⟨⟨hprime, (Real.log_le_iff_le_exp hp0).1 hhi⟩,
      fun h ↦ (not_le_of_gt hlo) ((Real.log_le_iff_le_exp hp0).2 h.2)⟩
  have hu : 3 ≤ Real.exp u := (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 3)).1 (h3.trans hAu)
  have h := hK (Real.exp u) (Real.exp v) hu (Real.exp_le_exp.mpr huv)
  rw [Real.log_div (Real.exp_ne_zero _) (Real.exp_ne_zero _), Real.log_exp, Real.log_exp] at h
  apply (le_div_iff₀ hA).2
  rw [mul_comm, Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hprime, hlo, _⟩ := hS p hp
      have hp0 : (0 : ℝ) ≤ p := by positivity
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (hAu.trans hlo.le) hp0
    _ ≤ ∑ p ∈ primesUpTo (Real.exp v) \ primesUpTo (Real.exp u),
        Real.log (p : ℝ) / (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      have hprime := ((mem_primesUpTo _ _).1 (Finset.mem_sdiff.1 hp).1).1
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)) (by positivity)
    _ ≤ v - u + K := by linarith [(abs_le.mp h).2]

/-- The index of the unique interval `(k, k + 1]` containing `x`. -/
private def bin (x : ℝ) : ℤ := ⌈x⌉ - 1

private theorem bin_lt (x : ℝ) : (bin x : ℝ) < x := by
  unfold bin
  push_cast
  linarith [Int.ceil_lt_add_one x]

private theorem le_bin_add_one (x : ℝ) : x ≤ (bin x : ℝ) + 1 := by
  unfold bin
  push_cast
  linarith [Int.le_ceil x]

private def kernel (k : ℤ) : ℝ := Real.exp (-|(k : ℝ)| / 2)

private theorem summable_kernel : Summable kernel := by
  have h : Summable fun n : ℕ ↦ Real.exp (-(n : ℝ) * (1 / 2)) := by
    simpa [mul_comm] using (Real.summable_pow_mul_exp_neg_nat_mul 0 (by norm_num : (0 : ℝ) < 1 / 2))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [kernel, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ _), div_eq_mul_inv]
    using h

private theorem gaussian_le_kernel (x : ℝ) :
    Real.exp (-(x ^ 2) / 4) ≤ Real.exp 1 * kernel (bin x) := by
  unfold kernel
  rw [← Real.exp_add, Real.exp_le_exp]
  have hk : |(bin x : ℝ)| ≤ |x| + 1 := by
    rw [abs_le]
    constructor <;> linarith [bin_lt x, le_bin_add_one x, le_abs_self x, neg_abs_le x]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

private theorem gaussianRow {ι : Type*} (S : Finset ι) (w : ι → ℝ) (d : ι → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hw : ∀ p ∈ S, 0 ≤ w p)
    (hmass : ∀ k : ℤ, (∑ p ∈ S.filter (fun p ↦ bin (d p) = k), w p) ≤ M) :
    (∑ p ∈ S, w p * Real.exp (-((d p) ^ 2) / 4)) ≤
      Real.exp 1 * M * ∑' k : ℤ, kernel k := by
  classical
  calc
    _ ≤ ∑ p ∈ S, w p * (Real.exp 1 * kernel (bin (d p))) :=
      Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (gaussian_le_kernel _) (hw p hp)
    _ = ∑ k ∈ S.image (fun p ↦ bin (d p)),
          (∑ p ∈ S.filter (fun p ↦ bin (d p) = k), w p) * (Real.exp 1 * kernel k) := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (fun p hp ↦ Finset.mem_image_of_mem (fun p ↦ bin (d p)) hp)
        (fun p ↦ w p * (Real.exp 1 * kernel (bin (d p))))]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    _ ≤ ∑ k ∈ S.image (fun p ↦ bin (d p)), M * (Real.exp 1 * kernel k) := by
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hmass k)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = Real.exp 1 * M * ∑ k ∈ S.image (fun p ↦ bin (d p)), kernel k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (summable_kernel.sum_le_tsum _ (fun k _ ↦ (Real.exp_pos _).le))
      (mul_nonneg (Real.exp_pos _).le hM)

private def character (t v : ℝ) : ℂ := Complex.exp (I * t * v)

private theorem norm_character (t v : ℝ) : ‖character t v‖ = 1 := by
  rw [character, Complex.norm_exp]
  simp [mul_re, mul_im]

private theorem conj_character (t v : ℝ) :
    conj (character t v) = character (-t) v := by
  unfold character
  rw [← Complex.exp_conj]
  simp

private theorem character_add (t u v : ℝ) :
    character (t + u) v = character t v * character u v := by
  simp only [character, ← exp_add, ofReal_add]
  congr 1
  ring

private theorem continuous_bandSum (B : Finset ℕ) (z : ℕ → ℂ) :
    Continuous (bandSum B z) := by
  unfold bandSum Specs.ArithmeticShiftLaws.BandIntegral.bandSum
  fun_prop

private theorem gaussianPair (c : ℂ) (t : ℝ) :
    Integrable (fun v : ℝ ↦ c * ((Real.exp (-v ^ 2) : ℂ) * character t v)) := by
  have hg : Integrable fun v : ℝ ↦ Real.exp (-v ^ 2) := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  apply (hg.const_mul ‖c‖).mono'
  · unfold character
    exact (by fun_prop : Continuous (fun v : ℝ ↦
      c * ((Real.exp (-v ^ 2) : ℂ) * exp (I * t * v)))).aestronglyMeasurable
  · filter_upwards [] with v
    change ‖c * ((Real.exp (-v ^ 2) : ℂ) * character t v)‖ ≤ ‖c‖ * Real.exp (-v ^ 2)
    rw [norm_mul, norm_mul, norm_character, mul_one, Complex.norm_of_nonneg (Real.exp_pos _).le]

/-- Majorize the unit interval by a Gaussian and expand the squared norm. -/
private theorem gaussianMean {ι : Type*} (S : Finset ι) (c : ι → ℂ) (t : ι → ℝ) :
    (∫ v in (0 : ℝ)..1, ‖∑ p ∈ S, c p * character (t p) v‖ ^ 2) ≤
      (Real.exp 1 * Real.sqrt Real.pi) *
        ∑ p ∈ S, ∑ q ∈ S, ‖c p‖ * ‖c q‖ * Real.exp (-((t p - t q) ^ 2) / 4) := by
  let F : ℝ → ℝ := fun v ↦ ‖∑ p ∈ S, c p * character (t p) v‖ ^ 2
  let G : ℝ → ℂ := fun v ↦ ∑ p ∈ S, ∑ q ∈ S,
    (c p * conj (c q)) * ((Real.exp (-v ^ 2) : ℂ) * character (t p - t q) v)
  have hF : Continuous F := by unfold F character; fun_prop
  have hterm := fun p q : ι ↦ gaussianPair (c p * conj (c q)) (t p - t q)
  have hGint : Integrable G := by
    apply integrable_finsetSum
    intro p _
    exact integrable_finsetSum _ fun q _ ↦ hterm p q
  have hexpand (v : ℝ) : (G v).re = Real.exp (-v ^ 2) * F v := by
    let Z : ℂ := ∑ p ∈ S, c p * character (t p) v
    have hg : G v = (Real.exp (-v ^ 2) : ℂ) * (Z * conj Z) := by
      unfold G Z
      rw [map_sum, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      simp only [map_mul, conj_character, sub_eq_add_neg, character_add]
      ring
    rw [hg, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← ofReal_mul, ofReal_re]
  have hGI : Integrable (fun v ↦ Real.exp (-v ^ 2) * F v) :=
    hGint.re.congr (ae_of_all _ hexpand)
  have hmon : (∫ v in (0 : ℝ)..1, F v) ≤
      ∫ v in (0 : ℝ)..1, Real.exp 1 * (Real.exp (-v ^ 2) * F v) := by
    apply intervalIntegral.integral_mono_on zero_le_one (hF.intervalIntegrable _ _)
      (hGI.const_mul _).intervalIntegrable
    intro v hv
    rw [← mul_assoc, ← Real.exp_add]
    nth_rw 1 [← one_mul (F v)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h : Real.exp 0 ≤ Real.exp (1 + -v ^ 2) := Real.exp_le_exp.mpr (by
      nlinarith [hv.1, hv.2, mul_nonneg hv.1 (sub_nonneg.mpr hv.2)])
    simpa only [Real.exp_zero] using h
  calc
    _ ≤ _ := hmon
    _ ≤ ∫ v : ℝ, Real.exp 1 * (Real.exp (-v ^ 2) * F v) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_le_integral (hGI.const_mul _)
        (ae_of_all _ fun v ↦ mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
    _ = Real.exp 1 * (∫ v : ℝ, G v).re := by
      rw [integral_const_mul, ← integral_congr_ae (ae_of_all _ hexpand)]
      congr 1
      exact integral_re hGint
    _ ≤ Real.exp 1 * ‖∫ v : ℝ, G v‖ :=
      mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (Real.exp_pos _).le
    _ ≤ _ := by
      have hGval : (∫ v : ℝ, G v) = ∑ p ∈ S, ∑ q ∈ S, (c p * conj (c q)) *
          (↑(Real.sqrt Real.pi * Real.exp (-((t p - t q) ^ 2) / 4)) : ℂ) := by
        unfold G
        rw [integral_finsetSum _ (fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hterm p q)]
        apply Finset.sum_congr rfl
        intro p _
        rw [integral_finsetSum _ (fun q _ ↦ hterm p q)]
        apply Finset.sum_congr rfl
        intro q _
        rw [integral_const_mul]
        congr 1
        exact ArithmeticShiftLaws.RealFourier.gaussian (t p - t q)
      rw [hGval, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj,
        Complex.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
      ring_nf
      exact le_rfl

private theorem bandSum_shift (B : Finset ℕ) (z : ℕ → ℂ) (j v : ℝ) :
    bandSum B z (v + j) =
      ∑ p ∈ B, ((z p * character (-Real.log (p : ℝ)) j) / (p : ℂ)) *
        character (-Real.log (p : ℝ)) v := by
  unfold bandSum Specs.ArithmeticShiftLaws.BandIntegral.bandSum
  apply Finset.sum_congr rfl
  intro p _
  have he : -(I * ↑(v + j) * (Real.log (p : ℝ) : ℂ)) =
      I * ↑(-Real.log (p : ℝ)) * ↑j + I * ↑(-Real.log (p : ℝ)) * ↑v := by
    push_cast
    ring
  rw [he, exp_add]
  unfold character
  ring

/-- The unit-interval bound is uniform in the prime subset, phases and interval location. -/
theorem unitIntervalEstimate : Specs.ArithmeticShiftLaws.BandIntegral.unitIntervalEstimate := by
  intro a α ha haα
  obtain ⟨K, hK, hprime⟩ := PrimeEstimates.weightedInterval
  let D := (α - a + K) / a
  let E := (1 + K) / a
  let R := ∑' k : ℤ, kernel k
  let C := (Real.exp 1 * Real.sqrt Real.pi) * D * (Real.exp 1 * E * R)
  have hD : 0 ≤ D := div_nonneg (by linarith) ha.le
  have hE : 0 ≤ E := div_nonneg (by linarith) ha.le
  have hR : 0 ≤ R := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  have hC : 0 ≤ C := by unfold C; positivity
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨C + 1, Real.exp (1 + Real.log 3 / a), by linarith,
    Real.one_lt_exp_iff.mpr (by positivity), ?_⟩
  intro N hN B z hB hz j
  have hNpos : 0 < N := (Real.exp_pos _).trans_le hN
  have hlog : 1 + Real.log 3 / a ≤ Real.log N := (Real.le_log_iff_exp_le hNpos).mpr hN
  have hlog1 : 1 ≤ Real.log N := by linarith [div_nonneg hlog3.le ha.le]
  have hlogpos : 0 < Real.log N := by linarith
  let A := a * Real.log N
  let U := α * Real.log N
  have hA : 0 < A := mul_pos ha hlogpos
  have h3 : Real.log 3 ≤ A := by
    have hh := mul_le_mul_of_nonneg_left hlog ha.le
    have he : a * (Real.log 3 / a) = Real.log 3 := by field_simp
    rw [mul_add, mul_one, he] at hh
    dsimp [A]
    linarith
  have hAU : A ≤ U := mul_le_mul_of_nonneg_right haα.le hlogpos.le
  have hband (p : ℕ) (hp : p ∈ B) :
      p.Prime ∧ A < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ U := by
    obtain ⟨hupper, hlower⟩ := Finset.mem_sdiff.mp (hB hp)
    obtain ⟨hpp, hhi⟩ := (mem_primesUpTo _ _).1 hupper
    have hlo : N ^ a < (p : ℝ) := lt_of_not_ge fun h ↦ hlower
      ((mem_primesUpTo _ _).2 ⟨hpp, h⟩)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlo' := Real.log_lt_log (Real.rpow_pos_of_pos hNpos _) hlo
    have hhi' := Real.log_le_log hp0 hhi
    rw [Real.log_rpow hNpos] at hlo' hhi'
    exact ⟨hpp, by simpa [A, mul_comm] using hlo', by simpa [U, mul_comm] using hhi'⟩
  have htotal : (∑ p ∈ B, (1 : ℝ) / p) ≤ D := by
    refine (reciprocalMass K hprime hA h3 le_rfl hAU B hband).trans ?_
    apply (div_le_iff₀ hA).2
    have hd : D * A = (α - a + K) * Real.log N := by
      dsimp [A, D]
      field_simp
    rw [hd]
    dsimp [U, A]
    nlinarith [mul_nonneg hK (sub_nonneg.mpr hlog1)]
  have hbins (x : ℝ) (k : ℤ) :
      (∑ p ∈ B.filter (fun p : ℕ ↦ bin (Real.log (p : ℝ) - x) = k),
        (1 : ℝ) / p) ≤ E / Real.log N := by
    let S := B.filter (fun p : ℕ ↦ bin (Real.log (p : ℝ) - x) = k)
    let u := max A (x + k)
    let v := x + k + 1
    have hu : A ≤ u := le_max_left _ _
    have hvu : v - u ≤ 1 := by
      have := le_max_right A (x + (k : ℝ))
      dsimp [u, v]
      linarith
    have hS (p : ℕ) (hp : p ∈ S) :
        p.Prime ∧ u < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ v := by
      obtain ⟨hpB, hpk⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpp, hpA, _⟩ := hband p hpB
      have hlow := bin_lt (Real.log (p : ℝ) - x)
      have hhigh := le_bin_add_one (Real.log (p : ℝ) - x)
      rw [hpk] at hlow hhigh
      exact ⟨hpp, max_lt hpA (by linarith), by dsimp [v]; linarith⟩
    by_cases huv : u ≤ v
    · change (∑ p ∈ S, (1 : ℝ) / p) ≤ _
      refine (reciprocalMass K hprime hA h3 hu huv S hS).trans ?_
      calc
        _ ≤ (1 + K) / A :=
          div_le_div_of_nonneg_right (by linarith) hA.le
        _ = E / Real.log N := by rw [div_mul_eq_div_div]
    · have he : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun p hp ↦ huv ((hS p hp).2.1.le.trans (hS p hp).2.2)
      change (∑ p ∈ S, (1 : ℝ) / p) ≤ _
      rw [he, Finset.sum_empty]
      positivity
  let c (p : ℕ) := z p * character (-Real.log (p : ℝ)) j / (p : ℂ)
  let t (p : ℕ) := -Real.log (p : ℝ)
  have hc (p : ℕ) (hp : p ∈ B) : ‖c p‖ = (1 : ℝ) / p := by
    dsimp [c]
    rw [norm_div, norm_mul, hz p hp, norm_character, one_mul, Complex.norm_natCast]
  have hr (p : ℕ) :
      (∑ q ∈ B, (1 : ℝ) / q * Real.exp (-((t p - t q) ^ 2) / 4)) ≤
        Real.exp 1 * (E / Real.log N) * R := by
    have ht (q : ℕ) : t p - t q = Real.log (q : ℝ) - Real.log (p : ℝ) := by
      dsimp [t]
      ring
    simp_rw [ht]
    exact gaussianRow B (fun q ↦ 1 / (q : ℝ))
      (fun q ↦ Real.log (q : ℝ) - Real.log (p : ℝ)) _ (by positivity)
      (fun q _ ↦ by positivity) (hbins (Real.log (p : ℝ)))
  have hsum :
      (∑ p ∈ B, ∑ q ∈ B, ‖c p‖ * ‖c q‖ * Real.exp (-((t p - t q) ^ 2) / 4)) ≤
        D * (Real.exp 1 * (E / Real.log N) * R) := by
    calc
      _ = ∑ p ∈ B, (1 : ℝ) / p *
          (∑ q ∈ B, (1 : ℝ) / q * Real.exp (-((t p - t q) ^ 2) / 4)) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q hq
        rw [hc p hp, hc q hq, mul_assoc]
      _ ≤ ∑ p ∈ B, (1 : ℝ) / p * (Real.exp 1 * (E / Real.log N) * R) :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hr p) (by positivity)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right htotal (by positivity)
  calc
    _ = ∫ v in (0 : ℝ)..1, ‖bandSum B z (v + j)‖ ^ 2 := by
      simpa only [zero_add, add_comm (1 : ℝ) j] using
        (intervalIntegral.integral_comp_add_right (fun v ↦ ‖bandSum B z v‖ ^ 2)
          (a := 0) (b := 1) j).symm
    _ = ∫ v in (0 : ℝ)..1, ‖∑ p ∈ B, c p * character (t p) v‖ ^ 2 := by
      simp_rw [bandSum_shift]
      rfl
    _ ≤ (Real.exp 1 * Real.sqrt Real.pi) *
        (∑ p ∈ B, ∑ q ∈ B, ‖c p‖ * ‖c q‖ * Real.exp (-((t p - t q) ^ 2) / 4)) :=
      gaussianMean B c t
    _ ≤ (Real.exp 1 * Real.sqrt Real.pi) * (D * (Real.exp 1 * (E / Real.log N) * R)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = C / Real.log N := by dsimp [C]; ring
    _ ≤ (C + 1) / Real.log N := div_le_div_of_nonneg_right (by linarith) hlogpos.le

/-- A unit-interval bound gives a one-sided weighted tail by summing a telescoping majorant. -/
private theorem rightTail {F : ℝ → ℝ} (hF : Continuous F) (hF0 : ∀ v, 0 ≤ F v)
    (hI : Integrable (fun v ↦ F v / (1 + v ^ 2))) {D : ℝ} (hD : 0 ≤ D)
    (hunit : ∀ j : ℝ, (∫ v in j..j + 1, F v) ≤ D) {T : ℝ} (hT : 0 ≤ T) :
    (∫ v in Ioi T, F v / (1 + v ^ 2)) ≤ 4 * D / (1 + T) := by
  let G : ℝ → ℝ := fun v ↦ F v / (1 + v ^ 2)
  have hstep (u : ℝ) (hu : 0 ≤ u) :
      (∫ v in u..u+1, G v) ≤ 4 * D * ((1 + u)⁻¹ - (1 + (u+1))⁻¹) := by
    have hle : u ≤ u + 1 := by linarith
    have hquad : 0 < 1 + u ^ 2 := by positivity
    have hcomp : (1 + u) * (1 + (u+1)) ≤ 4 * (1 + u ^ 2) := by
      nlinarith [sq_nonneg (2*u - 1)]
    have hweight : (1 + u ^ 2)⁻¹ ≤ 4 * ((1 + u)⁻¹ - (1 + (u+1))⁻¹) := by
      have h1 : 0 < 1 + u := by positivity
      have h2 : 0 < 1 + (u+1) := by positivity
      have he : (1 + u)⁻¹ - (1 + (u+1))⁻¹ =
          ((1 + u) * (1 + (u+1)))⁻¹ := by field_simp; ring
      rw [he, ← one_div, ← one_div, mul_one_div]
      exact (div_le_div_iff₀ hquad (mul_pos h1 h2)).mpr (by simpa using hcomp)
    calc
      _ ≤ ∫ v in u..u+1, (1 + u ^ 2)⁻¹ * F v := by
        apply intervalIntegral.integral_mono_on hle hI.intervalIntegrable
          ((continuous_const.mul hF).intervalIntegrable _ _)
        intro v hv
        have hden : 1 + u ^ 2 ≤ 1 + v ^ 2 := by
          have huv := hv.1
          nlinarith [mul_nonneg (sub_nonneg.mpr huv) (add_nonneg (hu.trans huv) hu)]
        dsimp [G]
        rw [div_eq_mul_inv, mul_comm (F v)]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hquad hden) (hF0 v)
      _ = (1 + u ^ 2)⁻¹ * (∫ v in u..u+1, F v) := intervalIntegral.integral_const_mul _ _
      _ ≤ (1 + u ^ 2)⁻¹ * D :=
        mul_le_mul_of_nonneg_left (hunit u) (inv_nonneg.mpr hquad.le)
      _ ≤ _ := by
        calc
          _ ≤ (4 * ((1 + u)⁻¹ - (1 + (u+1))⁻¹)) * D :=
            mul_le_mul_of_nonneg_right hweight hD
          _ = _ := by ring
  have hfinite (n : ℕ) : (∫ v in T..T + (n : ℝ), G v) ≤
      4 * D * ((1 + T)⁻¹ - (1 + (T + (n : ℝ)))⁻¹) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc,
        ← intervalIntegral.integral_add_adjacent_intervals hI.intervalIntegrable hI.intervalIntegrable]
      have hs := hstep (T + n) (by positivity)
      refine (add_le_add ih hs).trans ?_
      apply le_of_eq
      ring
  have htend : Filter.Tendsto (fun n : ℕ ↦ T + (n : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [Filter.tendsto_atTop.1 tendsto_natCast_atTop_atTop b] with n hn
    linarith
  apply le_of_tendsto (intervalIntegral_tendsto_integral_Ioi T hI.integrableOn htend)
  filter_upwards [] with n
  apply (hfinite n).trans
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

private theorem weightedIntegrable {F : ℝ → ℝ} (hF : Continuous F)
    (hF0 : ∀ v, 0 ≤ F v) {M : ℝ} (hbound : ∀ v, F v ≤ M) :
    Integrable (fun v ↦ F v / (1 + v ^ 2)) := by
  apply (integrable_inv_one_add_sq.const_mul M).mono'
  · exact (hF.div (by fun_prop) (fun _ ↦ by positivity)).aestronglyMeasurable
  · filter_upwards [] with v
    have hpos : 0 < 1 + v ^ 2 := by positivity
    change ‖F v / (1 + v ^ 2)‖ ≤ M * (1 + v ^ 2)⁻¹
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hF0 v) hpos.le), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hbound v) hpos.le

/-- The two-sided weighted tail, including integrability on the tail set. -/
theorem tailEstimate : Specs.ArithmeticShiftLaws.BandIntegral.tailEstimate := by
  intro a α ha haα
  obtain ⟨C, N₀, hC, hN₀, hunit⟩ := unitIntervalEstimate a α ha haα
  refine ⟨8 * C, N₀, by positivity, hN₀, ?_⟩
  intro N hN B z hB hz T hT
  have hlog : 0 < Real.log N := Real.log_pos (hN₀.trans_le hN)
  let F : ℝ → ℝ := fun v ↦ ‖bandSum B z v‖ ^ 2
  let Fr : ℝ → ℝ := fun v ↦ F (-v)
  let D := C / Real.log N
  let M := (∑ p ∈ B, (1 : ℝ) / p) ^ 2
  have hD : 0 ≤ D := div_nonneg hC.le hlog.le
  have hF : Continuous F := (continuous_bandSum B z).norm.pow 2
  have hF0 (v : ℝ) : 0 ≤ F v := sq_nonneg _
  have hM (v : ℝ) : F v ≤ M := by
    have hn : ‖bandSum B z v‖ ≤ ∑ p ∈ B, (1 : ℝ) / p := by
      rw [← add_zero v, bandSum_shift]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
      rw [norm_mul, norm_div, norm_mul, hz p hp, norm_character, norm_character,
        Complex.norm_natCast, mul_one, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hI := weightedIntegrable hF hF0 hM
  have hr : Continuous Fr := hF.comp continuous_neg
  have hrI := weightedIntegrable hr (fun v ↦ hF0 (-v)) (fun v ↦ hM (-v))
  have hrunit (j : ℝ) : (∫ v in j..j+1, Fr v) ≤ D := by
    change (∫ v in j..j+1, F (-v)) ≤ _
    rw [intervalIntegral.integral_comp_neg F]
    have he : -j = -(j+1) + 1 := by ring
    simpa only [← he] using hunit N hN B z hB hz (-(j+1))
  have hpos := rightTail hF hF0 hI hD (hunit N hN B z hB hz) hT
  have hneg := rightTail hr (fun v ↦ hF0 (-v)) hrI hD hrunit hT
  have hreflect :
      (∫ v in Ioi T, Fr v / (1 + v ^ 2)) = ∫ v in Iio (-T), F v / (1 + v ^ 2) := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
    simp [Fr]
  rw [hreflect] at hneg
  refine ⟨hI.integrableOn, ?_⟩
  have he : {v : ℝ | T < |v|} = Iio (-T) ∪ Ioi T := by
    ext v
    simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs, lt_neg, or_comm]
  have hd : Disjoint (Iio (-T)) (Ioi T) :=
    disjoint_left.mpr fun v hv hw ↦ by
      have hv' : v < -T := hv
      have hw' : T < v := hw
      linarith
  change (∫ v in {v : ℝ | T < |v|}, F v / (1 + v ^ 2)) ≤ _
  rw [he, setIntegral_union hd measurableSet_Ioi hI.integrableOn hI.integrableOn]
  calc
    _ ≤ 4 * D / (1 + T) + 4 * D / (1 + T) := add_le_add hneg hpos
    _ = _ := by
      dsimp [D]
      rw [div_mul_eq_div_div]
      ring

end ArithmeticShiftLaws.BandIntegral
