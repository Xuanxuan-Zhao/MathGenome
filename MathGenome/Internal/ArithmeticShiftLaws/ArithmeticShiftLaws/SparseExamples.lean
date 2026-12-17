import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SparseExamples
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeEstimates
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace ArithmeticShiftLaws

noncomputable section

private abbrev primePowersUpTo (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter IsPrimePow

private theorem higher_prime_power_sum (N : ℕ) :
    Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) =
      ∑ n ∈ (Icc 1 N).filter (fun n => IsPrimePow n ∧ ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n := by
  have hprefix : Ioc 0 N = Icc 1 N := by ext n; simp [Nat.succ_le_iff]
  simp only [Chebyshev.psi, Chebyshev.theta, Nat.floor_natCast, hprefix,
    sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  by_cases hp : n.Prime
  · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · by_cases hpow : IsPrimePow n
    · simp [hp, hpow]
    · simp [hp, hpow, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow]

private theorem prime_power_count_le (N : ℕ) :
    ((primePowersUpTo N).card : ℝ) ≤
      (Nat.primeCounting N : ℝ) +
        (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) / Real.log 2 := by
  let q := (Icc 1 N).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
  have hsplit : primePowersUpTo N = Nat.primesLE N ∪ q := by
    ext n
    simp only [primePowersUpTo, q, Nat.primesLE_eq_filter_Icc_one, mem_union, mem_filter]
    by_cases hp : n.Prime
    · simp [hp, hp.isPrimePow]
    · simp [hp]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbound : (q.card : ℝ) * Real.log 2 ≤
      Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) := by
    rw [higher_prime_power_sum, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro n hn
    have hpow := (mem_filter.mp hn).2.1
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  rw [hsplit]
  calc
    _ ≤ (((Nat.primesLE N).card + q.card : ℕ) : ℝ) := by
      exact_mod_cast card_union_le (Nat.primesLE N) q
    _ ≤ _ := by
      rw [Nat.cast_add, Nat.primesLE_card_eq_primeCounting]
      exact add_le_add_right ((le_div_iff₀ hlog).mpr hbound) _

theorem primePowers_densityZero : SparseExamplesSpec.primePowers_densityZeroStatement := by
  obtain ⟨C, _, hp⟩ := PrimeEstimates.primeCounting
  obtain ⟨D, hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpLim : Tendsto (fun n : ℕ => C / Real.log (n : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp hcast).const_div_atTop C
  have hqLim : Tendsto (fun n : ℕ => (D / Real.log 2) * (n : ℝ) ^ (-(1 / 2) : ℝ))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hcast).const_mul
        (D / Real.log 2)
  unfold SparseExamplesSpec.primePowers_densityZeroStatement
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hpLim.add hqLim)
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn₃ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hprime : (Nat.primeCounting n : ℝ) ≤ C * ((n : ℝ) / Real.log n) := by
    simpa only [Nat.floor_natCast] using hp (n : ℝ) hn₃
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    _ ≤ (C * ((n : ℝ) / Real.log n) +
        (D * Real.sqrt n) / Real.log 2) / n := by
      exact div_le_div_of_nonneg_right
        ((prime_power_count_le n).trans (add_le_add hprime
          (div_le_div_of_nonneg_right (hD n) hlog.le))) hn₀.le
    _ = C / Real.log n + (D / Real.log 2) * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
      have hpow : Real.sqrt (n : ℝ) / n = (n : ℝ) ^ (-(1 / 2) : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn₀]
        norm_num
      rw [add_div, show C * ((n : ℝ) / Real.log n) / n = C / Real.log n by
        field_simp, show D * Real.sqrt (n : ℝ) / Real.log 2 / n =
        (D / Real.log 2) * (Real.sqrt (n : ℝ) / n) by ring, hpow]

private theorem prefix_event_probability (N : ℕ) (hN : 0 < N) (E : Set ℕ)
    [DecidablePred (· ∈ E)] :
    (CoreSpec.uniformPrefix N hN : Measure ℕ).real E =
      (((Icc 1 N).filter (· ∈ E)).card : ℝ) / N := by
  let support := Icc 1 N
  let hits := support.filter (· ∈ E)
  have hhits : (hits : Set ℕ) = Set.Icc 1 N ∩ E := by
    ext n
    simp [hits, support]
  have hprefix : Set.Icc 1 N = (support : Set ℕ) := by simp [support]
  have hsub : support ∩ hits = hits := inter_eq_right.mpr (filter_subset _ _)
  change (ProbabilityTheory.uniformOn (Set.Icc 1 N) E).toReal = _
  rw [← ProbabilityTheory.uniformOn_inter_self (Set.finite_Icc _ _), ← hhits, hprefix,
    ProbabilityTheory.uniformOn_apply_finset, hsub, ENNReal.toReal_div]
  simp [support, hits]

private def shiftedPrimePowerEvent (h : ℤ) : Set ℕ :=
  {n | (n : ℤ) + h ≤ 0} ∪ {n | 0 < (n : ℤ) + h ∧ IsPrimePow ((n : ℤ) + h).toNat}

open scoped Classical in
private theorem shifted_prime_power_count_le (N : ℕ) (h : ℤ) :
    ((Icc 1 N).filter (· ∈ shiftedPrimePowerEvent h)).card ≤
      h.natAbs + (primePowersUpTo (N + h.natAbs)).card := by
  classical
  have habs : -(h.natAbs : ℤ) ≤ h ∧ h ≤ (h.natAbs : ℤ) :=
    abs_le.mp (Int.abs_eq_natAbs h).le
  let boundary := (Icc 1 N).filter (fun n : ℕ => (n : ℤ) + h ≤ 0)
  let positive := (Icc 1 N).filter
    (fun n : ℕ => 0 < (n : ℤ) + h ∧ IsPrimePow ((n : ℤ) + h).toNat)
  have hunion : (Icc 1 N).filter (· ∈ shiftedPrimePowerEvent h) = boundary ∪ positive := by
    ext n
    simp [shiftedPrimePowerEvent, boundary, positive, and_or_left]
  have hb : boundary.card ≤ h.natAbs := by
    calc
      _ ≤ (Icc 1 h.natAbs).card := by
        apply card_le_card
        intro n hn
        obtain ⟨hn, hh⟩ := mem_filter.mp hn
        have hn₁ := (mem_Icc.mp hn).1
        exact mem_Icc.mpr ⟨hn₁, by omega⟩
      _ = _ := by simp
  have hp : positive.card ≤ (primePowersUpTo (N + h.natAbs)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => ((n : ℤ) + h).toNat)
    · intro n hn
      obtain ⟨hn, hpos, hpow⟩ := mem_filter.mp hn
      have hnN := (mem_Icc.mp hn).2
      change 0 < (n : ℤ) + h at hpos
      change ((n : ℤ) + h).toNat ∈ (Icc 1 (N + h.natAbs)).filter IsPrimePow
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hpow⟩
    · intro a ha b hb' hab
      have ha₁ := (mem_filter.mp ha).2.1
      have hb₁ := (mem_filter.mp hb').2.1
      change ((a : ℤ) + h).toNat = ((b : ℤ) + h).toNat at hab
      omega
  rw [hunion]
  exact (card_union_le _ _).trans (Nat.add_le_add hb hp)

private theorem shifted_prime_power_probability (N : ℕ → ℕ)
    (hN : CoreSpec.IsCutoffSequence N) (h : ℤ) :
    Tendsto (fun j => (CoreSpec.uniformPrefix (N j) (hN.1 j) : Measure ℕ).real
      (shiftedPrimePowerEvent h)) atTop (𝓝 0) := by
  classical
  have hcast : Tendsto (fun j => (N j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN.2
  have hboundary : Tendsto (fun j => (h.natAbs : ℝ) / (N j : ℝ)) atTop (𝓝 0) :=
    hcast.const_div_atTop _
  have hdensity := primePowers_densityZero
  unfold SparseExamplesSpec.primePowers_densityZeroStatement at hdensity
  have hshift := hdensity.comp ((tendsto_add_atTop_nat h.natAbs).comp hN.2)
  have hratio : Tendsto (fun j => 1 + (h.natAbs : ℝ) / (N j : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hboundary
  have hlimit := hboundary.add (hshift.mul hratio)
  simp only [zero_mul, add_zero] at hlimit
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimit
    (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun j => ?_)
  rw [prefix_event_probability]
  have hj : (0 : ℝ) < N j := by exact_mod_cast hN.1 j
  have hj' : (0 : ℝ) < N j + (h.natAbs : ℝ) := by positivity
  simp only [Function.comp_apply, Nat.cast_add]
  rw [show 1 + (h.natAbs : ℝ) / (N j : ℝ) =
      ((N j : ℝ) + h.natAbs) / N j by rw [add_div, div_self hj.ne'],
    div_mul_div_cancel₀ hj'.ne', ← add_div]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast shifted_prime_power_count_le (N j) h) hj.le

theorem sparse_translates_tendstoInProbability :
    SparseExamplesSpec.sparse_translates_tendstoInProbabilityStatement := by
  intro N hN k h default f hf ε hε
  have hsupp (i : Fin k) (n : ℕ) (hn : 0 < n) (hp : ¬ IsPrimePow n) : f i n = 0 := by
    rcases hf i with hp' | hΛ
    · have hnprime : ¬ n.Prime := fun hn' => hp hn'.isPrimePow
      simpa [PrimeConvolutionsSpec.primeIndicator, hnprime] using hp' n hn
    · simpa [CountingFunctionsSpec.vonMangoldt, hp] using hΛ n hn
  have hsub :
      {n : ℕ | ∃ i, ε ≤ ‖CoreSpec.signedExtension (default i) (f i) ((n : ℤ) + h i)‖} ⊆
        ⋃ i, shiftedPrimePowerEvent (h i) := by
    rintro n ⟨i, hi⟩
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    by_cases hz : 0 < (n : ℤ) + h i
    · refine Or.inr ⟨hz, ?_⟩
      by_contra hp
      have hn : 0 < ((n : ℤ) + h i).toNat := by omega
      simp [CoreSpec.signedExtension, hz, hsupp i _ hn hp, not_le.mpr hε] at hi
    · exact Or.inl (le_of_not_gt hz)
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => shifted_prime_power_probability N hN (h i))
  simp only [sum_const_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun j => ?_)
  exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)

end

end ArithmeticShiftLaws
