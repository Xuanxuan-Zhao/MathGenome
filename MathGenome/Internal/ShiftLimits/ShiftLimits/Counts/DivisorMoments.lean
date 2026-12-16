import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.DivisorMoments
import MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.MarkTruncation
import MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.MarkCovariance
import MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.BernoulliMoments

open Filter Finset Matrix MeasureTheory
open scoped Topology RealInnerProductSpace

namespace ShiftLimits

open DivisorMomentsSpec

noncomputable section

/-- The finite average is expectation under the shared uniform prefix law. -/
theorem prefixAverage_eq_integral_uniformPrefix (N : ℕ+) (f : ℕ → ℝ) :
    prefixAverage N f = ∫ n, f n ∂(ProcessSpec.uniformPrefix N : Measure ℕ) := by
  let s := Ioc 0 (N : ℕ)
  have hs : (s : Set ℕ) = Set.Icc 1 (N : ℕ) := by
    rw [coe_Ioc]
    ext n
    simp only [Set.mem_Ioc, Set.mem_Icc]
    omega
  have hcount : Measure.count (s : Set ℕ) = (N : ℕ) := by
    rw [Measure.count_apply_finset]
    simp [s]
  have hi : IntegrableOn f (s : Set ℕ) Measure.count := by
    rw [← (s : Set ℕ).biUnion_of_singleton, integrableOn_finite_biUnion s.finite_toSet]
    intro n _
    exact integrableOn_singleton (by finiteness) (by simp)
  change prefixAverage N f = ∫ n, f n ∂(ProbabilityTheory.uniformOn (Set.Icc 1 (N : ℕ)))
  rw [← hs, ProbabilityTheory.uniformOn, ProbabilityTheory.cond, integral_smul_measure,
    hcount, setIntegral_finset s hi]
  simp only [count_real_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul]
  have h := sum_Ico_add' f 0 (N : ℕ) (c := 1)
  rw [Ico_add_one_add_one_eq_Ioc] at h
  rw [prefixAverage, range_eq_Ico, h]
  simp [s, div_eq_mul_inv, mul_comm]

/-- The indicator of simultaneous success at the distinct primes in `S`. -/
private def success (S A : Finset ℕ) : ℝ := if S ⊆ A then 1 else 0

private def weight (P A : Finset ℕ) : ℝ :=
  (∏ p ∈ A, (1 : ℝ) / p) * ∏ p ∈ P \ A, (1 - (1 : ℝ) / p)

/-- The difference of the empirical and independent expectations on success sets. -/
private def divisorError (N : ℕ+) (P : Finset ℕ) : (Finset ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := prefixAverage N (fun n => f (P.filter (· ∣ n))) -
    ∑ A ∈ P.powerset, weight P A * f A
  map_add' f g := by
    simp only [prefixAverage, Pi.add_apply, sum_add_distrib, mul_add, add_div]
    ring
  map_smul' r f := by
    simp only [prefixAverage, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm (weight P _), ← mul_sum, mul_sub, mul_div_assoc]

private lemma bernoulli_success (P S : Finset ℕ) (hS : S ⊆ P) :
    (∑ A ∈ P.powerset, weight P A * success S A) = ∏ p ∈ S, (1 : ℝ) / p := by
  classical
  let f : ℕ → ℝ := fun p => 1 / (p : ℝ)
  let g : ℕ → ℝ := fun p => if p ∈ S then 0 else 1 - f p
  calc
    _ = ∑ A ∈ P.powerset, (∏ p ∈ A, f p) * ∏ p ∈ P \ A, g p := by
      apply sum_congr rfl
      intro A hA
      by_cases h : S ⊆ A
      · simp only [weight, success, ite_eq_left h, mul_one]
        congr 1
        apply prod_congr rfl
        intro p hp
        exact (ite_eq_right (fun hmem => (mem_sdiff.mp hp).2 (h hmem))).symm
      · obtain ⟨p, hpS, hpA⟩ := not_subset.mp h
        have hzero : ∏ p ∈ P \ A, g p = 0 :=
          prod_eq_zero (mem_sdiff.mpr ⟨hS hpS, hpA⟩) (ite_eq_left hpS)
        simp [success, h, hzero]
    _ = ∏ p ∈ P, (f p + g p) := (prod_add f g P).symm
    _ = ∏ p ∈ S, f p := by
      rw [← prod_sdiff hS (f := fun p => f p + g p)]
      have h₁ : (∏ p ∈ P \ S, (f p + g p)) = 1 := by
        apply prod_eq_one
        intro p hp
        simp [g, (mem_sdiff.mp hp).2]
      rw [h₁, one_mul]
      apply prod_congr rfl
      intro p hp
      simp [g, hp]

private lemma prime_product_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {n : ℕ} (hn : 0 < n) : (∏ p ∈ S, p) ∣ n ↔ ∀ p ∈ S, p ∣ n := by
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem id hp).trans h
  · intro h
    have hsub : S ⊆ n.primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨hS p hp, h p hp, hn.ne'⟩
    exact (prod_dvd_prod_of_subset S n.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd n)

private lemma prefix_divisibility (N : ℕ+) (D : ℕ) :
    prefixAverage N (fun n => if D ∣ n then 1 else 0) =
      ((N : ℕ) / D : ℕ) / (N : ℝ) := by
  unfold prefixAverage
  congr 1
  rw [range_eq_Ico]
  have h := sum_Ico_add' (fun n : ℕ => if D ∣ n then (1 : ℝ) else 0) 0 (N : ℕ) (c := 1)
  rw [Ico_add_one_add_one_eq_Ioc] at h
  rw [h, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    Nat.Ioc_filter_dvd_card_eq_div]

private lemma divisorError_success (N : ℕ+) (P S : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hS : S ⊆ P) :
    |divisorError N P (success S)| ≤ 1 / (N : ℝ) := by
  let D := ∏ p ∈ S, p
  have hD : 0 < D := prod_pos fun p hp => (hP p (hS hp)).pos
  have hprod : (∏ p ∈ S, (1 : ℝ) / p) = 1 / (D : ℝ) := by
    simp [D, Nat.cast_prod]
  have heq : prefixAverage N (fun n => success S (P.filter (· ∣ n))) =
      prefixAverage N (fun n => if D ∣ n then 1 else 0) := by
    unfold prefixAverage
    congr 1
    apply sum_congr rfl
    intro n hn
    unfold success
    have hiff : (S ⊆ P.filter (· ∣ n + 1)) ↔ D ∣ n + 1 := by
      constructor
      · intro h
        exact (prime_product_dvd (fun p hp => hP p (hS hp)) (Nat.succ_pos n)).2
          fun p hp => (mem_filter.mp (h hp)).2
      · intro h p hp
        exact mem_filter.mpr ⟨hS hp,
          (prime_product_dvd (fun p hp => hP p (hS hp)) (Nat.succ_pos n)).1 h p hp⟩
    simp only [hiff]
  change |prefixAverage N _ - _| ≤ _
  rw [heq, bernoulli_success P S hS, prefix_divisibility, hprod]
  have hNR : (0 : ℝ) < N := by exact_mod_cast N.pos
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hfloor₁ : (((N : ℕ) / D : ℕ) : ℝ) ≤ (N : ℝ) / D := Nat.cast_div_le
  have hlt : (N : ℝ) / D ≤ (((N : ℕ) / D : ℕ) : ℝ) + 1 := by
    apply (div_le_iff₀ hDR).2
    exact_mod_cast (Nat.div_lt_iff_lt_mul hD |>.mp (Nat.lt_succ_self ((N : ℕ) / D))).le
  have heqR : (1 : ℝ) / D = ((N : ℝ) / D) / (N : ℝ) := by field_simp
  rw [heqR]
  rw [← sub_div, abs_div, abs_of_pos hNR, div_le_div_iff_of_pos_right hNR]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def bernoulliSum (P : Finset ℕ) (c : ℕ → ℝ) (A : Finset ℕ) : ℝ :=
  ∑ p ∈ P, c p * (success {p} A - (1 : ℝ) / p)

/-- Multiplying by one more divisibility indicator inserts a prime into the success set. -/
private lemma divisorError_mul_sum (N : ℕ+) (P S : Finset ℕ)
    (c : ℕ → ℝ) (k : ℕ) :
    divisorError N P (fun A => success S A * bernoulliSum P c A ^ (k + 1)) =
      ∑ p ∈ P, c p *
        (divisorError N P (fun A => success (insert p S) A * bernoulliSum P c A ^ k) -
          (1 / (p : ℝ)) *
            divisorError N P (fun A => success S A * bernoulliSum P c A ^ k)) := by
  classical
  have heq :
      (fun A => success S A * bernoulliSum P c A ^ (k + 1)) =
        ∑ p ∈ P, c p •
          ((fun A => success (insert p S) A * bernoulliSum P c A ^ k) -
            (1 / (p : ℝ)) • (fun A => success S A * bernoulliSum P c A ^ k)) := by
    ext A
    rw [Finset.sum_apply, pow_succ, ← mul_assoc]
    conv_lhs =>
      congr
      · skip
      · unfold bernoulliSum
    rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have hins : success (insert p S) A = success S A * success {p} A := by
      by_cases hs : S ⊆ A <;> by_cases hpA : p ∈ A <;>
        simp [success, insert_subset_iff, hs, hpA]
    rw [hins]
    ring
  rw [heq]
  simp only [map_sum, map_smul, map_sub, smul_eq_mul]

private lemma divisorError_bound (N : ℕ+) (P : Finset ℕ) (c : ℕ → ℝ)
    (hP : ∀ p ∈ P, Nat.Prime p) (k : ℕ) (S : Finset ℕ) (hS : S ⊆ P) :
    |divisorError N P (fun A => success S A * bernoulliSum P c A ^ k)| ≤
      (∑ p ∈ P, 2 * |c p|) ^ k / (N : ℝ) := by
  induction k generalizing S with
  | zero => simpa using divisorError_success N P S hP hS
  | succ k ih =>
    let B := (∑ p ∈ P, 2 * |c p|) ^ k / (N : ℝ)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    rw [divisorError_mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ p ∈ P, (2 * |c p|) * B := by
        apply sum_le_sum
        intro p hp
        rw [abs_mul, mul_comm (2 : ℝ), mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hq : 0 ≤ (1 : ℝ) / p := by positivity
        have hq' : (1 : ℝ) / p ≤ 1 := by
          have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).one_lt.le
          exact div_le_one_of_le₀ hp' (by positivity)
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hq]
        have h₁ := ih (insert p S) (insert_subset_iff.mpr ⟨hp, hS⟩)
        have h₂ := ih S hS
        have h₃ := mul_le_mul hq' h₂ (abs_nonneg _) zero_le_one
        dsimp [B] at *
        linarith
      _ = _ := by rw [← sum_mul, pow_succ]; dsimp [B]; ring

private lemma finite_moment_comparison (N : ℕ+) (P : Finset ℕ) (c : ℕ → ℝ)
    (hP : ∀ p ∈ P, Nat.Prime p) (k : ℕ) :
    |prefixAverage N (fun n => divisorSum P c n ^ k) -
      BernoulliMomentsSpec.moment P c k| ≤ (∑ p ∈ P, 2 * |c p|) ^ k / (N : ℝ) := by
  have h := divisorError_bound N P c hP k ∅ (empty_subset _)
  simp only [success, empty_subset, ite_true, one_mul] at h
  change |prefixAverage N (fun n => bernoulliSum P c (P.filter (· ∣ n)) ^ k) -
    ∑ A ∈ P.powerset, weight P A * bernoulliSum P c A ^ k| ≤ _ at h
  have heq : ∀ n, bernoulliSum P c (P.filter (· ∣ n)) = divisorSum P c n := by
    intro n
    apply sum_congr rfl
    intro p hp
    simp [success, hp]
  simp_rw [heq] at h
  simpa [BernoulliMomentsSpec.moment, bernoulliSum, success, weight] using h

private lemma mem_primes {m p : ℕ} : p ∈ primesUpTo m ↔ p.Prime ∧ p ≤ m := by
  rw [primesUpTo, MarksSpec.primesUpTo, mem_filter, mem_range, Nat.lt_succ_iff, and_comm]

private lemma cutoff_le (N : ℕ+) {δ : ℝ} (hδ : δ ≤ 1) :
    (N : ℝ) ^ δ ≤ N := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast N.pos
  simpa using Real.rpow_le_rpow_of_exponent_le hN hδ

private lemma retained_subset (N : ℕ+) {δ : ℝ} (hδ : δ ≤ 1) :
    retainedPrimes N δ ⊆ primesUpTo N := by
  intro p hp
  rcases mem_primes.mp hp with ⟨hprime, hle⟩
  exact mem_primes.mpr ⟨hprime, hle.trans (Nat.floor_le_of_le (cutoff_le N hδ))⟩

private lemma card_retained (N : ℕ+) (δ : ℝ) :
    ((retainedPrimes N δ).card : ℝ) ≤ (N : ℝ) ^ δ := by
  let x := (N : ℝ) ^ δ
  have hsub : retainedPrimes N δ ⊆ Ioc 0 ⌊x⌋₊ := by
    intro p hp
    exact mem_Ioc.mpr ⟨(mem_primes.mp hp).1.pos, (mem_primes.mp hp).2⟩
  have hcard : (retainedPrimes N δ).card ≤ ⌊x⌋₊ := by
    simpa using card_le_card hsub
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by dsimp [x]; positivity))

private lemma delta_lt_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {δ : ℝ}
    (hδ : δ < 1 / (4 * (ℓ : ℝ))) : δ < 1 := by
  have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  exact hδ.trans_le (div_le_one_of_le₀ (by linarith) (by positivity))

/-- The uniform-in-sample divisibility comparison at each fixed moment order. -/
theorem divisorMoments_comparison : comparisonStatement := by
  intro N d data v ℓ hℓ δ hδ₀ hδ j hj
  let M : ℕ → ℝ := fun i => ↑((primesUpTo (N i)).sup (fun p => ‖⟪v, data.marks i p⟫‖₊))
  have hM : Tendsto M atTop (𝓝 0) := MarkData.max_directionalMark_tendsto data v
  refine ⟨(2 : ℝ) ^ j, by positivity, ?_⟩
  filter_upwards [(tendsto_order.1 hM).2 1 zero_lt_one] with i hi
  dsimp only
  let P := retainedPrimes (N i) δ
  let c := fun p => ⟪v, data.marks i p⟫
  have hP : P ⊆ primesUpTo (N i) := retained_subset _ (delta_lt_one hℓ hδ).le
  have hb : (∑ p ∈ P, 2 * |c p|) ≤ 2 * (N i : ℝ) ^ δ := by
    calc
      _ ≤ ∑ _p ∈ P, (2 : ℝ) := by
        apply sum_le_sum
        intro p hp
        have hcp : |c p| ≤ M i := by
          rw [← Real.norm_eq_abs]
          exact
            (NNReal.coe_le_coe.mpr (le_sup (f := fun p => ‖⟪v, data.marks i p⟫‖₊) (hP hp)) :
              ‖c p‖ ≤ M i)
        linarith [hcp.trans hi.le]
      _ = 2 * (P.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (card_retained _ _) (by positivity)
  calc
    _ ≤ (∑ p ∈ P, 2 * |c p|) ^ j / (N i : ℝ) :=
      finite_moment_comparison (N i) P c (fun p hp => (mem_primes.mp hp).1) j
    _ ≤ (2 * (N i : ℝ) ^ δ) ^ j / (N i : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb _) (by positivity)
    _ = _ := by
      rw [mul_pow, mul_div_assoc, Real.rpow_sub (by positivity), Real.rpow_one,
        mul_comm (j : ℝ) δ, Real.rpow_mul_natCast (by positivity)]

private lemma retained_independent_limits {N : ℕ → ℕ+} {d : ℕ} (data : MarkData N d)
    (v : MarkVector d) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    let moments := fun j i =>
      BernoulliMomentsSpec.moment (retainedPrimes (N i) δ)
        (fun p => ⟪v, data.marks i p⟫) j
    (∀ k : ℕ, Tendsto (moments (2 * k + 1)) atTop (𝓝 0)) ∧
    (∀ k : ℕ, Tendsto (moments (2 * k)) atTop
      (𝓝 (((2 * k).factorial : ℝ) * (v ⬝ᵥ data.covariance *ᵥ v) ^ k /
        (2 ^ k * (k.factorial : ℝ))))) := by
  let M : ℕ → ℕ+ := fun i => ⟨⌊(N i : ℝ) ^ δ⌋₊, by
    apply (Nat.one_le_floor_iff _).mpr
    exact Real.one_le_rpow (by exact_mod_cast (N i).pos) hδ.le⟩
  have hN : Tendsto (fun i => (N i : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp data.cutoff_tendsto
  have hhalf : 0 < δ / 2 := by positivity
  have hM : ∀ᶠ i in atTop, (N i : ℝ) ^ (δ / 2) ≤ (M i : ℝ) ∧ M i ≤ N i := by
    filter_upwards [((tendsto_rpow_atTop hhalf).comp hN).eventually_ge_atTop 2] with i hi
    have hi' : 2 ≤ (N i : ℝ) ^ (δ / 2) := hi
    refine ⟨?_, Nat.floor_le_of_le (cutoff_le _ hδ'.le)⟩
    have hsquare : ((N i : ℝ) ^ (δ / 2)) ^ 2 = (N i : ℝ) ^ δ := by
      rw [← Real.rpow_mul_natCast (by positivity) (δ / 2) 2]
      ring_nf
    have hfloor := Nat.lt_floor_add_one ((N i : ℝ) ^ δ)
    change (N i : ℝ) ^ (δ / 2) ≤ (⌊(N i : ℝ) ^ δ⌋₊ : ℝ)
    nlinarith [sq_nonneg ((N i : ℝ) ^ (δ / 2) - 1)]
  obtain ⟨⟨truncated, hm, hc⟩, _⟩ :=
    MarkData.moving_cutoff data (δ / 2) hhalf (by linarith) M hM
  have hvar := (MarkData.directional_secondMoment_tendsto truncated v).sub
    (MarkData.directional_squareDenominator_tendsto truncated v)
  simp only [hm, hc, sub_zero] at hvar
  have hv :
      Tendsto (fun i => ∑ p ∈ primesUpTo (M i),
        ⟪v, data.marks i p⟫ ^ 2 * (1 / (p : ℝ)) * (1 - 1 / (p : ℝ)))
        atTop (𝓝 (v ⬝ᵥ data.covariance *ᵥ v)) := by
    apply hvar.congr
    intro i
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    ring
  exact bernoulliMoments_tendsto M (fun i => primesUpTo (M i))
    (fun i p => ⟪v, data.marks i p⟫) _ truncated.cutoff_tendsto
    (fun _ => Subset.rfl) (NNReal.tendsto_coe.mp (by
      simpa only [hm, NNReal.coe_zero] using MarkData.max_directionalMark_tendsto truncated v)) hv

private lemma retained_moment_limit {N : ℕ → ℕ+} {d : ℕ} (data : MarkData N d)
    (v : MarkVector d) {ℓ j : ℕ} (hℓ : 1 ≤ ℓ) (hj : j ≤ 2 * ℓ) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1 / (4 * (ℓ : ℝ))) {L : ℝ}
    (hL : Tendsto (fun i => BernoulliMomentsSpec.moment (retainedPrimes (N i) δ)
      (fun p => ⟪v, data.marks i p⟫) j) atTop (𝓝 L)) :
    Tendsto (fun i => prefixAverage (N i) (fun n =>
      divisorSum (retainedPrimes (N i) δ) (fun p => ⟪v, data.marks i p⟫) n ^ j)) atTop (𝓝 L) := by
  obtain ⟨C, hC, he⟩ := divisorMoments_comparison data v ℓ hℓ δ hδ hδ' j hj
  have hN : Tendsto (fun i => (N i : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp data.cutoff_tendsto
  have hjR : (j : ℝ) ≤ 2 * (ℓ : ℝ) := by exact_mod_cast hj
  have he' := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (ℓ : ℝ))).mp hδ'
  have hneg : 0 < 1 - (j : ℝ) * δ := by
    linarith [mul_le_mul_of_nonneg_right hjR hδ.le]
  have ht := ((tendsto_rpow_neg_atTop hneg).comp hN).const_mul C
  rw [mul_zero] at ht
  have heq : -(1 - (j : ℝ) * δ) = (j : ℝ) * δ - 1 := by ring
  simp only [Function.comp_apply, heq] at ht
  have hd : Tendsto (fun i =>
      prefixAverage (N i) (fun n =>
        divisorSum (retainedPrimes (N i) δ) (fun p => ⟪v, data.marks i p⟫) n ^ j) -
      BernoulliMomentsSpec.moment (retainedPrimes (N i) δ)
        (fun p => ⟪v, data.marks i p⟫) j) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ht
    simpa only [Real.norm_eq_abs] using he
  simpa only [sub_add_cancel, zero_add] using hd.add hL

private lemma abs_pow_diff_bound (a b : ℝ) (k : ℕ) (h : |a - b| ≤ 1) :
    |a ^ k - b ^ k| ≤ (k : ℝ) * 2 ^ (k - 1) * |a - b| * (1 + b ^ (2 * k)) := by
  have hm : max |a| |b| ≤ 2 * max 1 |b| := by
    have ha : |a| ≤ |a - b| + |b| := by simpa using abs_sub_le a b 0
    have h₁ : 1 ≤ max 1 |b| := le_max_left _ _
    have h₂ : |b| ≤ max 1 |b| := le_max_right _ _
    exact max_le (by linarith) (by linarith)
  have hpow : (max 1 |b|) ^ (k - 1) ≤ 1 + b ^ (2 * k) := by
    have hsq : 0 ≤ b ^ (2 * k) := by rw [pow_mul]; positivity
    by_cases hb : |b| ≤ 1
    · rw [max_eq_left hb, one_pow]
      linarith
    · rw [max_eq_right (le_of_not_ge hb)]
      calc
        _ ≤ |b| ^ (2 * k) := pow_le_pow_right₀ (le_of_not_ge hb) (by omega)
        _ = b ^ (2 * k) := by rw [pow_mul, pow_mul, sq_abs]
        _ ≤ _ := by linarith
  calc
    _ ≤ |a - b| * (k : ℝ) * (max |a| |b|) ^ (k - 1) := abs_pow_sub_pow_le a b k
    _ ≤ |a - b| * (k : ℝ) * (2 * max 1 |b|) ^ (k - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hm _)
        (by positivity)
    _ ≤ _ := by
      rw [mul_pow]
      calc
        _ = ((k : ℝ) * 2 ^ (k - 1) * |a - b|) * (max 1 |b|) ^ (k - 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma average_pow_diff_bound (N : ℕ+) (X Y : ℕ → ℝ) (k : ℕ)
    {η : ℝ} (hη : η ≤ 1) (h : ∀ n : ℕ, 1 ≤ n → n ≤ (N : ℕ) → |X n - Y n| ≤ η) :
    |prefixAverage N (fun n => X n ^ k) - prefixAverage N (fun n => Y n ^ k)| ≤
      (k : ℝ) * 2 ^ (k - 1) * η * (1 + prefixAverage N (fun n => Y n ^ (2 * k))) := by
  let C := (k : ℝ) * 2 ^ (k - 1)
  have hN : (0 : ℝ) < N := by exact_mod_cast N.pos
  unfold prefixAverage
  rw [← sub_div, abs_div, abs_of_pos hN, ← sum_sub_distrib]
  calc
    _ ≤ (∑ n ∈ range (N : ℕ), C * η * (1 + Y (n + 1) ^ (2 * k))) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hN.le
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro n hn
      have he := h (n + 1) (by omega) (by simpa using Nat.succ_le_of_lt (mem_range.mp hn))
      refine (abs_pow_diff_bound _ _ k (he.trans hη)).trans ?_
      have hY : 0 ≤ Y (n + 1) ^ (2 * k) := by rw [pow_mul]; positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by positivity)) (by linarith)
    _ = _ := by
      rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
      dsimp [C]
      field_simp

private lemma directional_truncation {N : ℕ → ℕ+} {d : ℕ} (data : MarkData N d)
    (v : MarkVector d) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, ∀ n : ℕ, 1 ≤ n → n ≤ (N i : ℕ) →
      |⟪v, centeredMarkSum (N i) (data.marks i) n⟫ -
        divisorSum (retainedPrimes (N i) δ) (fun p => ⟪v, data.marks i p⟫) n| ≤ η := by
  have hη' : 0 < η / (‖v‖ + 1) := by positivity
  filter_upwards [MarkData.uniform_truncation data δ hδ hδ' _ hη'] with i hi
  intro n hn hn'
  have h := (hi _ le_rfl (cutoff_le _ hδ'.le)).1 n hn hn'
  have hinner :
      ⟪v, centeredMarkSum ⌊(N i : ℝ) ^ δ⌋₊ (data.marks i) n⟫ =
        divisorSum (retainedPrimes (N i) δ) (fun p => ⟪v, data.marks i p⟫) n := by
    simp only [centeredMarkSum, MarksSpec.centeredMarkSum, inner_sum, real_inner_smul_right,
      divisorSum, retainedPrimes]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [← hinner, ← inner_sub_right, ← Real.norm_eq_abs]
  refine (norm_inner_le_norm _ _).trans ?_
  have hnonneg := norm_nonneg (centeredMarkSum (N i) (data.marks i) n -
    centeredMarkSum ⌊(N i : ℝ) ^ δ⌋₊ (data.marks i) n)
  have hprod := (lt_div_iff₀ (by positivity : 0 < ‖v‖ + 1)).mp h
  nlinarith

private lemma restore_moment {N : ℕ → ℕ+} {d : ℕ} (data : MarkData N d)
    (v : MarkVector d) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (Y : ℕ → ℕ → ℝ)
    (hY : Y = fun i n => divisorSum (retainedPrimes (N i) δ) (fun p => ⟪v, data.marks i p⟫) n)
    {L B : ℝ}
    (hm : Tendsto (fun i => prefixAverage (N i) (fun n => Y i n ^ k)) atTop (𝓝 L))
    (hb : Tendsto (fun i => prefixAverage (N i) (fun n => Y i n ^ (2 * k))) atTop (𝓝 B)) :
    Tendsto (fun i => prefixAverage (N i) (fun n =>
      ⟪v, centeredMarkSum (N i) (data.marks i) n⟫ ^ k)) atTop (𝓝 L) := by
  let X := fun i n => ⟪v, centeredMarkSum (N i) (data.marks i) n⟫
  let C := (k : ℝ) * 2 ^ (k - 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB : 0 < |B| + 2 := by positivity
  have hdiff : Tendsto (fun i =>
      prefixAverage (N i) (fun n => X i n ^ k) -
        prefixAverage (N i) (fun n => Y i n ^ k)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let η := min 1 (ε / (C * (|B| + 2) + 1))
    have hη : 0 < η := lt_min zero_lt_one (by positivity)
    have hη₁ : η ≤ 1 := min_le_left _ _
    have hη₂ : η * (C * (|B| + 2) + 1) ≤ ε :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hbound := (tendsto_order.1 hb).2 (|B| + 1) (by linarith [le_abs_self B])
    have hu := directional_truncation data v hδ hδ' hη
    filter_upwards [hu, hbound] with i hi hiB
    rw [Real.dist_eq, sub_zero]
    have hd := average_pow_diff_bound (N i) (X i) (Y i) k hη₁
      (fun n hn hn' => by simpa only [X, hY] using hi n hn hn')
    refine hd.trans_lt ?_
    calc
      _ ≤ C * η * (|B| + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC hη.le)
      _ = η * (C * (|B| + 2) + 1) - η := by ring
      _ < ε := by linarith
  simpa only [X, sub_add_cancel, zero_add] using hdiff.add hm

private lemma full_moment_limit {N : ℕ → ℕ+} {d : ℕ} (data : MarkData N d)
    (v : MarkVector d) (k : ℕ) (hk : 1 ≤ k) {L : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 →
      Tendsto (fun i => BernoulliMomentsSpec.moment (retainedPrimes (N i) δ)
        (fun p => ⟪v, data.marks i p⟫) k) atTop (𝓝 L)) :
    Tendsto (fun i => prefixAverage (N i)
      (fun n => ⟪v, centeredMarkSum (N i) (data.marks i) n⟫ ^ k)) atTop (𝓝 L) := by
  let δ := 1 / (8 * (k : ℝ))
  have hδ : 0 < δ := by positivity
  have hδ' : δ < 1 / (4 * (k : ℝ)) :=
    div_lt_div_of_pos_left zero_lt_one (by positivity) (by
      have hkR : (0 : ℝ) < k := by exact_mod_cast hk
      linarith)
  have hδ₁ := delta_lt_one hk hδ'
  have hm := retained_moment_limit data v hk (show k ≤ 2 * k by omega) hδ hδ' (h δ hδ hδ₁)
  have hb := retained_moment_limit data v hk (show 2 * k ≤ 2 * k from le_rfl) hδ hδ'
    ((retained_independent_limits data v hδ hδ₁).2 k)
  exact restore_moment data v k hδ hδ₁ _ rfl hm hb

/-- All directional moments of the full centered mark sum converge to the Gaussian values. -/
theorem divisorMoments_tendsto : convergenceStatement := by
  intro N d data v
  constructor
  · intro k
    exact full_moment_limit data v (2 * k + 1) (by omega)
      (fun _ hp hq => (retained_independent_limits data v hp hq).1 k)
  · intro k
    cases k with
    | zero =>
      simp [prefixAverage]
    | succ k =>
      exact full_moment_limit data v (2 * (k + 1)) (by omega)
        (fun _ hp hq => (retained_independent_limits data v hp hq).2 (k + 1))

end

end ShiftLimits
