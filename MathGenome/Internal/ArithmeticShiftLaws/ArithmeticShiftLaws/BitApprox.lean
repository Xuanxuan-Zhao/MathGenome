import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BitData
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PAClosure
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeEstimates
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BitApprox
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.RootsOfUnity.Complex

open Filter
open scoped BigOperators

namespace ArithmeticShiftLaws

noncomputable section

open private meanError error_limsup_le error_le_const phaseSum pa_of_eventual
  pa_continuous_of_separatesPoints from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PAClosure

private def primeHits (Q : Finset ℕ) (n : ℕ) : ℕ :=
  (Q.filter (fun p => p ∣ n)).card

private theorem primeHits_mul {Q : Finset ℕ} (hQ : IsPrimeSet Q)
    {m n : ℕ} (h : m.Coprime n) :
    primeHits Q (m * n) = primeHits Q m + primeHits Q n := by
  classical
  have heq : Q.filter (fun p => p ∣ m * n) =
      Q.filter (fun p => p ∣ m) ∪ Q.filter (fun p => p ∣ n) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp, hd⟩
      exact ((hQ p hp).dvd_mul.mp hd).imp (fun h => ⟨hp, h⟩) (fun h => ⟨hp, h⟩)
    · rintro (⟨hp, hd⟩ | ⟨hp, hd⟩)
      · exact ⟨hp, dvd_mul_of_dvd_left hd n⟩
      · exact ⟨hp, dvd_mul_of_dvd_right hd m⟩
  have hd : Disjoint (Q.filter (fun p => p ∣ m)) (Q.filter (fun p => p ∣ n)) := by
    refine Finset.disjoint_left.mpr fun p hp hpn => ?_
    have hdvd := Nat.dvd_gcd (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hpn).2
    rw [h.gcd_eq_one] at hdvd
    exact (hQ p (Finset.mem_filter.mp hp).1).not_dvd_one hdvd
  unfold primeHits
  rw [heq, Finset.card_union_of_disjoint hd]

private theorem primeHits_one {Q : Finset ℕ} (hQ : IsPrimeSet Q) : primeHits Q 1 = 0 := by
  exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
    (hQ p (Finset.mem_filter.mp hp).1).not_dvd_one (Finset.mem_filter.mp hp).2)

private theorem primeHits_eq_zero (Q : Finset ℕ) (n : ℕ) :
    primeHits Q n = 0 ↔ Avoids n Q := by
  simp [primeHits, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, Avoids, CoreSpec.Avoids]

private theorem prefixAverage_primeHits (Q : Finset ℕ) (hQ : IsPrimeSet Q)
    (m : ℕ) (hm : 0 < m) :
    prefixAverage m (fun n => (primeHits Q n : ℝ)) ≤ ∑ p ∈ Q, 1 / (p : ℝ) := by
  classical
  have hits (n : ℕ) : (primeHits Q n : ℝ) = ∑ p ∈ Q, if p ∣ n then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [primeHits]
  have multiples (p : ℕ) :
      (∑ n ∈ Finset.Icc 1 m, if p ∣ n then (1 : ℝ) else 0) = (↑(m / p) : ℝ) := by
    have hs : Finset.Icc 1 m = Finset.Ioc 0 m := by ext n; simp [Nat.succ_le_iff]
    rw [hs, ← Finset.sum_filter]
    simp [Nat.Ioc_filter_dvd_card_eq_div]
  simp only [prefixAverage, CoreSpec.prefixAverage, hits]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [multiples]
  have hpos : (0 : ℝ) < p := by exact_mod_cast (hQ p hp).pos
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  apply (div_le_div_iff₀ hmpos hpos).2
  simpa only [one_mul, ← Nat.cast_mul] using
    (show (((m / p) * p : ℕ) : ℝ) ≤ (m : ℝ) by exact_mod_cast Nat.div_mul_le_self m p)

private theorem primeBand_eq_sdiff (x y : ℝ) :
    primeBand x y = LocalUniformity.primesUpTo y \ LocalUniformity.primesUpTo x := by
  ext p
  rw [mem_primeBand, Finset.mem_sdiff, LocalUniformity.mem_primesUpTo,
    LocalUniformity.mem_primesUpTo]
  constructor
  · rintro ⟨hp, hx, hy⟩
    exact ⟨⟨hp, hy⟩, fun h => hx.not_ge h.2⟩
  · rintro ⟨⟨hp, hy⟩, hx⟩
    exact ⟨hp, lt_of_not_ge (fun h => hx ⟨hp, h⟩), hy⟩

private theorem band_reciprocals_bounded :
    ∃ B : ℝ, ∀ m j, (∑ p ∈ bitPrimeBand m j, 1 / (p : ℝ)) ≤ B := by
  obtain ⟨C, hC, h⟩ := PrimeEstimates.reciprocalInterval
  refine ⟨Real.log 2 + C / Real.log 3, fun m j => ?_⟩
  let k : ℕ := 2 ^ ((j : ℕ) - 1)
  let x : ℝ := bitBase m ^ k
  have hbase : (3 : ℝ) ≤ bitBase m := le_max_left _ _
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  have hx : 3 ≤ x := hbase.trans (by
    simpa [x] using (pow_le_pow_right₀ (show 1 ≤ bitBase m by linarith) hk))
  have hx1 : 1 < x := by linarith
  have hxy : x ≤ x ^ 2 := by simpa using pow_le_pow_right₀ hx1.le (show 1 ≤ (2 : ℕ) by decide)
  have heq : bitPrimeBand m j = primeBand x (x ^ 2) := by
    have hj : (j : ℕ) = ((j : ℕ) - 1) + 1 := by have := j.pos; omega
    have he : (2 : ℕ) ^ (j : ℕ) = k * 2 := by
      change 2 ^ (j : ℕ) = 2 ^ ((j : ℕ) - 1) * 2
      rw [← pow_succ, ← hj]
    change BitDataSpec.primeBand (bitBase m ^ k) (bitBase m ^ (2 ^ (j : ℕ))) = _
    rw [he, pow_mul]
  rw [heq, primeBand_eq_sdiff]
  have hlog : Real.log (x ^ 2) / Real.log x = 2 := by
    rw [Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos hx1).ne']
    norm_num
  have hbound := (abs_le.mp (h x (x ^ 2) hx hxy)).2
  rw [hlog] at hbound
  have hden := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx
  have hc : C / Real.log x ≤ C / Real.log 3 :=
    div_le_div_of_nonneg_left hC (Real.log_pos (by norm_num)) hden
  linarith

private def countPhase (Q : Finset ℕ) (z : Circle) : Phase :=
  fun n => z ^ primeHits Q n

private theorem countPhase_multiplicative {Q : Finset ℕ} (hQ : IsPrimeSet Q) (z : Circle) :
    IsMultiplicative (countPhase Q z) := by
  refine ⟨?_, fun m n _ _ h => ?_⟩
  · simp [countPhase, primeHits_one hQ]
  · rw [countPhase, countPhase, countPhase, primeHits_mul hQ h, pow_add]

private def circleRoot (M : ℕ) : Circle := Circle.exp (2 * Real.pi / M)

private theorem circleRoot_primitive {M : ℕ} (hM : M ≠ 0) :
    IsPrimitiveRoot (circleRoot M : ℂ) M := by
  rw [circleRoot, Circle.coe_exp]
  push_cast
  convert Complex.isPrimitiveRoot_exp M hM using 2
  ring

private theorem root_average (M a : ℕ) (hM : M ≠ 0) :
    (∑ i : Fin M, (M : ℂ)⁻¹ * (circleRoot M : ℂ) ^ (i.val * a)) =
      if M ∣ a then 1 else 0 := by
  let z : ℂ := circleRoot M
  have hz : IsPrimitiveRoot z M := circleRoot_primitive hM
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM
  classical
  change (∑ i : Fin M, (M : ℂ)⁻¹ * z ^ (i.val * a)) = _
  simp only [← Finset.mul_sum, Fin.sum_univ_eq_sum_range, Nat.mul_comm _ a, pow_mul]
  split_ifs with hd
  · obtain ⟨b, rfl⟩ := hd
    simp [pow_mul, hz.pow_eq_one, hMc]
  · have hne : z ^ a ≠ 1 := fun h => hd (hz.dvd_of_pow_eq_one a h)
    have hpow : (z ^ a) ^ M = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have hs : ∑ i ∈ Finset.range M, (z ^ a) ^ i = 0 := by
      apply eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero_of_ne hne.symm)
      rw [mul_neg_geom_sum, hpow, sub_self]
    simp [hs]

private theorem divisibilityBit_phaseApproximable (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    (d : ℕ+) :
    IsPhaseApproximable N (fun j n => (divisibilityBit (N j) d n : ℂ)) := by
  classical
  let Q := fun j => bitPrimeBand (N j) d
  have hQ (j : ℕ) : IsPrimeSet (Q j) := fun p hp => (mem_primeBand _ _ _ |>.mp hp).1
  obtain ⟨B, hB⟩ := band_reciprocals_bounded
  refine pa_of_eventual N _ ⟨1, fun j n _ => ?_⟩ fun ε hε => ?_
  · dsimp only
    unfold divisibilityBit BitDataSpec.divisibilityBit
    split <;> simp
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (B / ε))
  have hm : 0 < M := by
    have := (le_max_left (1 : ℝ) (B / ε)).trans_lt hM
    exact_mod_cast (show (0 : ℝ) < M by linarith)
  refine ⟨Fin M, inferInstance, fun _ _ => (M : ℂ)⁻¹,
    fun j i => countPhase (Q j) (circleRoot M ^ i.val), ‖(M : ℂ)⁻¹‖,
    fun _ _ => le_rfl, fun j i => countPhase_multiplicative (hQ j) _, ?_⟩
  refine Eventually.of_forall fun j => ?_
  have hpoint (n : ℕ) :
      ‖(divisibilityBit (N j) d n : ℂ) -
        phaseSum (fun _ (_ : Fin M) => (M : ℂ)⁻¹)
          (fun j i => countPhase (Q j) (circleRoot M ^ i.val)) j n‖ ≤
        (primeHits (Q j) n : ℝ) / M := by
    rw [phaseSum]
    simp only [countPhase, Circle.coe_pow, ← pow_mul]
    rw [root_average M _ hm.ne']
    by_cases hz : primeHits (Q j) n = 0
    · have hv := (primeHits_eq_zero (Q j) n).mp hz
      simp [divisibilityBit, BitDataSpec.divisibilityBit, Q, hz, hv]
    · have hv := fun h => hz ((primeHits_eq_zero (Q j) n).mpr h)
      have hv' : ¬ CoreSpec.Avoids n (bitPrimeBand (N j) d) := hv
      simp only [divisibilityBit, BitDataSpec.divisibilityBit, ite_eq_right hv', Complex.ofReal_zero]
      split_ifs with hd
      · have hh : M ≤ primeHits (Q j) n := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd
        simpa using (le_div_iff₀ (show (0 : ℝ) < M by exact_mod_cast hm)).mpr
          (show (1 : ℝ) * M ≤ (primeHits (Q j) n : ℝ) by exact_mod_cast (by simpa using hh))
      · simp only [sub_zero, norm_zero]
        positivity
  calc
    meanError N _ _ j ≤ prefixAverage (N j) (fun n => (primeHits (Q j) n : ℝ) / M) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => hpoint n) (Nat.cast_nonneg _)
    _ = prefixAverage (N j) (fun n => (primeHits (Q j) n : ℝ)) / M := by
      simp only [prefixAverage, CoreSpec.prefixAverage, Finset.sum_div, div_right_comm]
    _ ≤ B / M := div_le_div_of_nonneg_right
      ((prefixAverage_primeHits (Q j) (hQ j) (N j) (hN.1 j)).trans (hB _ _))
      (Nat.cast_nonneg _)
    _ ≤ ε := by
      apply (div_le_iff₀ (show (0 : ℝ) < M by exact_mod_cast hm)).2
      have := (div_lt_iff₀ hε).mp ((le_max_right (1 : ℝ) (B / ε)).trans_lt hM)
      simpa only [mul_comm] using this.le

private theorem binaryRow_tail (m k l n : ℕ) (hkl : k ≤ l) :
    0 ≤ binaryRow m l n - binaryRow m k n ∧
      binaryRow m l n - binaryRow m k n ≤ (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ l := by
  induction l, hkl using Nat.le_induction with
  | base => simp
  | succ l _ ih =>
    have hbit : 0 ≤ divisibilityBit m ⟨l + 1, l.succ_pos⟩ n ∧
        divisibilityBit m ⟨l + 1, l.succ_pos⟩ n ≤ 1 := by
      unfold divisibilityBit BitDataSpec.divisibilityBit
      split <;> norm_num
    have hstep : binaryRow m (l + 1) n = binaryRow m l n +
        (1 / 2 : ℝ) ^ (l + 1) * divisibilityBit m ⟨l + 1, l.succ_pos⟩ n :=
      Finset.sum_range_succ _ _
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ (l + 1) := by positivity
    have hlow := mul_nonneg hpow hbit.1
    have hhigh := mul_le_of_le_one_right hpow hbit.2
    have hp : (1 / 2 : ℝ) ^ l = 2 * (1 / 2 : ℝ) ^ (l + 1) := by
      rw [pow_succ]
      ring
    rw [hstep]
    constructor <;> linarith [ih.1, ih.2]

private theorem binaryRow_fixed_phaseApproximable (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    (k : ℕ) : IsPhaseApproximable N (fun j n => (binaryRow (N j) k n : ℂ)) := by
  let a : Fin k → ℂ := fun i => ((1 / 2 : ℝ) ^ (i.val + 1) : ℂ)
  let T : Fin k → ℕ → ℕ → ℂ := fun i j n =>
    (divisibilityBit (N j) ⟨i.val + 1, i.val.succ_pos⟩ n : ℂ)
  have h := phaseApproximable_linearCombination N hN k a T
    (fun i => divisibilityBit_phaseApproximable N hN ⟨i.val + 1, i.val.succ_pos⟩)
  convert h using 1
  funext j n
  simp only [binaryRow, BitDataSpec.binaryRow, a, T, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  exact (Fin.sum_univ_eq_sum_range (fun i => ((1 / 2 : ℝ) ^ (i + 1) : ℂ) *
    (divisibilityBit (N j) ⟨i + 1, i.succ_pos⟩ n : ℂ)) k).symm

theorem binaryRow_phaseApproximable : BitApproxSpec.binaryRow_phaseApproximableStatement := by
  intro N J hN hJ
  refine phaseApproximable_of_meanApprox N hN _ ⟨1, fun j n _ => ?_⟩ fun ε hε => ?_
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (binaryRow_mem_Icc _ _ _).1]
    exact (binaryRow_mem_Icc _ _ _).2
  have ht : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨k, hk⟩ := ((tendsto_order.mp ht).2 ε hε).exists
  refine ⟨fun j n => (binaryRow (N j) k n : ℂ),
    binaryRow_fixed_phaseApproximable N hN k, ?_⟩
  apply (error_limsup_le N _ _ (a := (1 / 2 : ℝ) ^ k) ?_).trans_lt hk
  filter_upwards [(tendsto_atTop.mp hJ) k] with j hj
  refine error_le_const N hN _ _ _ j fun n _ => ?_
  obtain ⟨hlo, hhi⟩ := binaryRow_tail (N j) k (J j) n hj
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlo]
  exact hhi.trans (sub_le_self _ (by positivity))

theorem binaryRow_tests_phaseApproximable :
    BitApproxSpec.binaryRow_tests_phaseApproximableStatement := by
  intro N J hN hJ ψ h
  let X : ℕ → ℕ → Set.Icc (0 : ℝ) 1 := fun j n => ⟨binaryRow (N j) (J j) n, h j n⟩
  let f : C(Set.Icc (0 : ℝ) 1, ℂ) :=
    ⟨fun x => (x.val : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩
  exact pa_continuous_of_separatesPoints N hN X {f}
    (fun g hg => by
      rw [Set.mem_singleton_iff.mp hg]
      exact binaryRow_phaseApproximable N J hN hJ)
    (fun x y hxy => ⟨f, rfl, fun he => hxy (Subtype.ext (Complex.ofReal_injective he))⟩) ψ

end

end ArithmeticShiftLaws
