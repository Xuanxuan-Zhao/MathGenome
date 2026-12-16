import MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.Marks
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.MarkTruncation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Basic

open Filter Finset
open scoped BigOperators Topology

namespace ShiftLimits

open MarkTruncationSpec

noncomputable section

private theorem mem_primesUpTo_nat {N p : ℕ} :
    p ∈ primesUpTo N ↔ p.Prime ∧ p ≤ N := by
  simp only [primesUpTo, MarksSpec.primesUpTo, mem_filter, mem_range, Nat.lt_succ_iff]
  exact and_comm

private theorem discardedPrimes_eq_sdiff {N : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    discardedPrimes N x = primesUpTo N \ primesUpTo ⌊x⌋₊ := by
  ext p
  simp only [discardedPrimes, mem_filter, Finset.mem_sdiff, mem_primesUpTo_nat, Nat.le_floor_iff hx, ← not_le]
  tauto

private theorem discardedPrimes_eq_real_sdiff {N : ℕ} (x : ℝ) :
    discardedPrimes N x =
      LocalUniformity.primesUpTo N \ LocalUniformity.primesUpTo x := by
  ext p
  have memReal (y : ℝ) : p ∈ LocalUniformity.primesUpTo y ↔ p.Prime ∧ (p : ℝ) ≤ y :=
    LocalUniformity.mem_primesUpTo y p
  simp only [discardedPrimes, mem_filter, Finset.mem_sdiff, mem_primesUpTo_nat,
    memReal, Nat.cast_le, ← not_le]
  tauto

theorem reciprocalMass_discardedPrimes : reciprocalMassStatement := by
  intro δ hδ hδ₁
  obtain ⟨C, hC, hInterval⟩ := OrdinaryV89.PrimeCounts.reciprocalPrimeInterval
  refine ⟨Real.log (1 / δ) + C / Real.log 3, ?_, fun N x hThree hx => ?_⟩
  · have h : 1 ≤ 1 / δ := (le_div_iff₀ hδ).2 (by simpa using hδ₁.le)
    exact add_nonneg (Real.log_nonneg h) (div_nonneg hC (Real.log_nonneg (by norm_num)))
  have hN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast N.pos
  have hPower : (N : ℝ) ^ δ ≤ (N : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN hδ₁.le
  have hNlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hThreeLog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hPowerLog : 0 < Real.log ((N : ℝ) ^ δ) :=
    Real.log_pos (by linarith)
  have hRatio : Real.log (N : ℝ) / Real.log ((N : ℝ) ^ δ) = 1 / δ := by
    rw [Real.log_rpow (by positivity : 0 < (N : ℝ))]
    field_simp
  have hBound := hInterval ((N : ℝ) ^ δ) (N : ℝ) hThree hPower
  rw [← discardedPrimes_eq_real_sdiff, hRatio] at hBound
  have hSub : discardedPrimes N x ⊆ discardedPrimes N ((N : ℝ) ^ δ) := by
    intro p hp
    obtain ⟨hpN, hpx⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpN, hx.trans_lt hpx⟩
  have hSum := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ)⁻¹) hSub
    (fun p _ _ => by positivity)
  have hErr := div_le_div_of_nonneg_left hC hThreeLog
    (Real.log_le_log (by norm_num) hThree)
  unfold MarksSpec.reciprocalPrimeMass
  have hEndpoint : (∑ p ∈ discardedPrimes N ((N : ℝ) ^ δ), (p : ℝ)⁻¹) ≤
      Real.log (1 / δ) + C / Real.log 3 := by
    have := (le_abs_self _).trans (hBound.trans hErr)
    linarith only [this]
  rw [show (∑ p ∈ discardedPrimes N x, (1 : ℝ) / p) =
    ∑ p ∈ discardedPrimes N x, (p : ℝ)⁻¹ by simp only [one_div]]
  exact hSum.trans hEndpoint

theorem card_discardedPrimeDivisors : divisorCountStatement := by
  intro δ hδ N n x hn hnN hx
  let B := (discardedPrimes N x).filter (fun p => p ∣ n)
  change (B.card : ℝ) ≤ 1 / δ
  by_cases hN : 1 < (N : ℕ)
  · have hsub : B ⊆ n.primeFactors := by
      intro p hp
      obtain ⟨hpN, hpd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr
        ⟨(mem_primesUpTo_nat.mp (mem_filter.mp hpN).1).1, hpd, by omega⟩
    have hprod : ∏ p ∈ B, p ∣ n :=
      (prod_dvd_prod_of_subset B n.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd n)
    have hle : (∏ p ∈ B, (p : ℝ)) ≤ (N : ℝ) := by
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr ((Nat.le_of_dvd (by omega : 0 < n) hprod).trans hnN)
    have hpow : ((N : ℝ) ^ δ) ^ B.card ≤ ∏ p ∈ B, (p : ℝ) := by
      rw [← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun p hp => hx.trans (mem_filter.mp (mem_filter.mp hp).1).2.le)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
    rw [← Real.rpow_one (N : ℝ)] at hle
    -- Compare the exponents after combining the bounds on the product.
    exact (le_div_iff₀ hδ).2
      (by simpa only [mul_comm δ] using
        (Real.rpow_le_rpow_left_iff (by exact_mod_cast hN)).mp (hpow.trans hle))
  · have hEmpty : B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have h := mem_primesUpTo_nat.mp (mem_filter.mp (mem_filter.mp hp).1).1
      have := h.1.two_le
      omega
    rw [hEmpty, card_empty, Nat.cast_zero]
    positivity

private theorem maxPrimeMarkNorm_nonneg {d : ℕ} (N : ℕ) (b : ℕ → MarkVector d) :
    0 ≤ maxPrimeMarkNorm N b :=
  NNReal.coe_nonneg _

private theorem norm_mark_le_max {d N p : ℕ} (b : ℕ → MarkVector d)
    (hp : p ∈ primesUpTo N) : ‖b p‖ ≤ maxPrimeMarkNorm N b := by
  exact_mod_cast (le_sup (f := fun q => ‖b q‖₊) hp)

private theorem maxPrimeMarkNorm_mono {d : ℕ} (b : ℕ → MarkVector d) {M N : ℕ}
    (hMN : M ≤ N) : maxPrimeMarkNorm M b ≤ maxPrimeMarkNorm N b := by
  apply NNReal.coe_le_coe.mpr
  apply sup_mono
  intro p hp
  obtain ⟨hpp, hpM⟩ := mem_primesUpTo_nat.mp hp
  exact mem_primesUpTo_nat.mpr ⟨hpp, hpM.trans hMN⟩

private theorem cutoffPower_tendsto {N : ℕ → ℕ+} {δ : ℝ}
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (hδ : 0 < δ) :
    Tendsto (fun j => (N j : ℝ) ^ δ) atTop atTop :=
  (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop.comp hN)


theorem MarkData.uniform_truncation : uniformTruncationStatement := by
  intro N d data δ hδ hδ₁ ε hε
  obtain ⟨C, hC, hMass⟩ := reciprocalMass_discardedPrimes δ hδ hδ₁
  let m : ℕ → ℝ := fun j => maxPrimeMarkNorm (N j) (data.marks j)
  have hm : Tendsto m atTop (𝓝 0) := data.max_norm_tendsto
  have hLinear : Tendsto (fun j => (1 / δ + C) * m j) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hm
  have hQuadratic : Tendsto (fun j => m j ^ 2 * C) atTop (𝓝 0) := by
    simpa only [pow_two, mul_zero, zero_mul] using (hm.mul hm).mul
      (tendsto_const_nhds (x := C))
  have hThree := (cutoffPower_tendsto data.cutoff_tendsto hδ).eventually_ge_atTop 3
  filter_upwards [hThree, hLinear.eventually_lt_const hε, hQuadratic.eventually_lt_const hε]
    with j hj hjLinear hjQuadratic
  intro x hx hxN
  let B := discardedPrimes (N j) x
  have hx₀ : 0 ≤ x := by linarith
  have hfloor : ⌊x⌋₊ ≤ (N j : ℕ) :=
    Nat.cast_le.mp ((Nat.floor_le hx₀).trans hxN)
  have hsub : primesUpTo ⌊x⌋₊ ⊆ primesUpTo (N j) := by
    intro p hp
    obtain ⟨hpp, hpx⟩ := mem_primesUpTo_nat.mp hp
    exact mem_primesUpTo_nat.mpr ⟨hpp, hpx.trans hfloor⟩
  have hSplit {E : Type} [AddCommGroup E] (f : ℕ → E) :
      ∑ p ∈ primesUpTo (N j), f p - ∑ p ∈ primesUpTo ⌊x⌋₊, f p =
        ∑ p ∈ B, f p := by
    change _ = ∑ p ∈ discardedPrimes (N j) x, f p
    rw [discardedPrimes_eq_sdiff hx₀]
    exact (eq_sub_of_add_eq (sum_sdiff hsub : _ + _ = ∑ p ∈ primesUpTo (N j), f p)).symm
  have hMark (p : ℕ) (hp : p ∈ B) : ‖data.marks j p‖ ≤ m j :=
    norm_mark_le_max _ (mem_filter.mp hp).1
  have hm₀ : 0 ≤ m j := maxPrimeMarkNorm_nonneg _ _
  have hMassB : (∑ p ∈ B, (1 : ℝ) / p) ≤ C := hMass (N j) x hj hx
  have hCenter :
      ‖∑ p ∈ B, ((1 : ℝ) / p) • data.marks j p‖ ≤ C * m j := calc
    _ ≤ ∑ p ∈ B, ‖((1 : ℝ) / p) • data.marks j p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ B, ((1 : ℝ) / p) * m j := by
      refine sum_le_sum fun p hp => ?_
      have hDiv : 0 ≤ (1 : ℝ) / p := by positivity
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hDiv]
      exact mul_le_mul_of_nonneg_left (hMark p hp) hDiv
    _ ≤ C * m j := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hMassB hm₀
  refine ⟨?_, hCenter.trans_lt ?_, ?_⟩
  · intro n hn hnN
    unfold MarksSpec.centeredMarkSum
    rw [hSplit (fun p => ((if p ∣ n then (1 : ℝ) else 0) - (1 : ℝ) / p) • data.marks j p),
      show (∑ p ∈ B,
        ((if p ∣ n then (1 : ℝ) else 0) - (1 : ℝ) / p) • data.marks j p) =
        (∑ p ∈ B.filter (fun p => p ∣ n), data.marks j p) -
          ∑ p ∈ B, ((1 : ℝ) / p) • data.marks j p by
      simp only [sub_smul, sum_sub_distrib, sum_filter, ite_smul, one_smul, zero_smul]]
    have hCount : ((B.filter (fun p => p ∣ n)).card : ℝ) ≤ 1 / δ :=
      card_discardedPrimeDivisors δ hδ (N j) n x hn hnN hx
    have hDivisors : ‖∑ p ∈ B.filter (fun p => p ∣ n), data.marks j p‖ ≤ (1 / δ) * m j := calc
      _ ≤ ∑ p ∈ B.filter (fun p => p ∣ n), ‖data.marks j p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ B.filter (fun p => p ∣ n), m j :=
        sum_le_sum fun p hp => hMark p (mem_filter.mp hp).1
      _ ≤ (1 / δ) * m j := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hCount hm₀
    exact ((norm_sub_le _ _).trans (add_le_add hDivisors hCenter)).trans_lt
      (by simpa only [add_mul] using hjLinear)
  · exact (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity : 0 ≤ 1 / δ)) hm₀).trans_lt hjLinear
  · intro i k
    change |(∑ p ∈ primesUpTo (N j), data.marks j p i * data.marks j p k / (p : ℝ)) -
      ∑ p ∈ primesUpTo ⌊x⌋₊, data.marks j p i * data.marks j p k / (p : ℝ)| < ε
    rw [hSplit (fun p => data.marks j p i * data.marks j p k / (p : ℝ))]
    calc
      _ ≤ ∑ p ∈ B, |data.marks j p i * data.marks j p k / (p : ℝ)| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le B (fun p =>
          data.marks j p i * data.marks j p k / (p : ℝ))
      _ ≤ ∑ p ∈ B, m j ^ 2 * ((1 : ℝ) / p) := by
        refine sum_le_sum fun p hp => ?_
        have hb (a : Fin d) : |data.marks j p a| ≤ m j :=
          (PiLp.norm_apply_le (data.marks j p) a).trans (hMark p hp)
        rw [abs_div, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (p : ℝ) from Nat.cast_nonneg p), ← div_eq_mul_one_div, pow_two]
        exact div_le_div_of_nonneg_right
          (mul_le_mul (hb i) (hb k) (abs_nonneg _) hm₀) (Nat.cast_nonneg p)
      _ ≤ m j ^ 2 * C := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hMassB (sq_nonneg _)
      _ < ε := hjQuadratic

theorem MarkData.moving_cutoff : movingCutoffStatement := by
  intro N d data δ hδ hδ₁ M hM
  have hCutoff : Tendsto (fun j => (M j : ℕ)) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [(cutoffPower_tendsto data.cutoff_tendsto hδ).eventually_ge_atTop (m : ℝ),
      hM] with j h jM
    exact Nat.cast_le.mp (h.trans jM.1)
  have hMax : Tendsto (fun j => maxPrimeMarkNorm (M j) (data.marks j)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun j => maxPrimeMarkNorm_nonneg _ _)
      (hM.mono fun j h => maxPrimeMarkNorm_mono _ (show (M j : ℕ) ≤ (N j : ℕ) from h.2))
      data.max_norm_tendsto
  have hUniform ε hε := MarkData.uniform_truncation data δ hδ hδ₁ ε hε
  refine ⟨⟨⟨data.marks, data.covariance, hCutoff, hMax, ?_⟩, rfl, rfl⟩, ?_⟩
  · intro i k
    have hDiff : Tendsto (fun j => primeMarkSecondMoment (N j) (data.marks j) i k -
        primeMarkSecondMoment (M j) (data.marks j) i k) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.2
      intro ε hε
      filter_upwards [hUniform ε hε, hM] with j h hj
      simpa only [Nat.floor_natCast, Real.dist_eq, sub_zero] using
        (h (M j : ℝ) hj.1 (by exact_mod_cast (show (M j : ℕ) ≤ (N j : ℕ) from hj.2))).2.2 i k
    convert (data.second_moment_tendsto i k).sub hDiff using 1
    · ext j
      ring
    · simp
  · apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hUniform ε hε, hM] with j h hj
    simpa only [dist_zero_right] using
      (h (M j : ℝ) hj.1 (by exact_mod_cast (show (M j : ℕ) ≤ (N j : ℕ) from hj.2))).2.1

end

end ShiftLimits
