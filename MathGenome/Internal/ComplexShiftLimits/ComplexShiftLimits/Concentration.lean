import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Concentration
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConcentrationFrequencies
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConcentrationSlope
import Batteries.Tactic.OpenPrivate

open Filter Finset MeasureTheory
open scoped Topology

namespace ComplexShiftLimits

open ConcentrationFrequenciesSpec ConcentrationSlopeSpec

open private prefix_concentration_count from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConcentrationFrequencies

private theorem phaseFrequencyCost_le_tsum (a : ℕ → ℝ) (s t : ℝ)
    (hs : Summable (primeError a s t)) (N : ℕ) :
    phaseFrequencyCost a s t N ≤ ∑' p, primeError a s t p := by
  classical
  let P : Finset Nat.Primes := ((Icc 1 N).filter Nat.Prime).subtype Nat.Prime
  have hP : P.map (Function.Embedding.subtype Nat.Prime) = (Icc 1 N).filter Nat.Prime :=
    subtype_map_of_mem fun _ hp ↦ (mem_filter.mp hp).2
  unfold phaseFrequencyCost
  rw [← hP, sum_map]
  change (∑ p ∈ P, primeError a s t p) ≤ ∑' p, primeError a s t p
  exact hs.sum_le_tsum P (fun p _ ↦ by unfold primeError; positivity)

private theorem card_multiples_union_le {ι : Type*} (S : Finset ι) (d : ι → ℕ) (N : ℕ) :
    (((S.biUnion fun p ↦ (Icc 1 N).filter fun n ↦ d p ∣ n).card : ℕ) : ℝ) ≤
      (N : ℝ) * ∑ p ∈ S, 1 / (d p : ℝ) := by
  have hI : Icc 1 N = Ioc 0 N := by ext n; simp; omega
  calc
    _ ≤ ((∑ p ∈ S, ((Icc 1 N).filter fun n ↦ d p ∣ n).card : ℕ) : ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ _ := by
      rw [Nat.cast_sum, mul_sum]
      apply sum_le_sum
      intro p _
      rw [hI, Nat.Ioc_filter_dvd_card_eq_div, mul_one_div]
      exact Nat.cast_div_le

/-- The prime increments above any fixed positive absolute threshold have
summable reciprocal prime weights. -/
private theorem summable_large_increments (b : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hb : Summable fun p : Nat.Primes ↦ min 1 (|b p| ^ 2) / ((p : ℕ) : ℝ)) :
    Summable fun p : Nat.Primes ↦ if ε < |b p| then 1 / ((p : ℕ) : ℝ) else 0 := by
  let u := min 1 (ε ^ 2)
  have hu : 0 < u := lt_min zero_lt_one (sq_pos_of_pos hε)
  apply (hb.mul_left u⁻¹).of_nonneg_of_le
  · intro p
    split <;> positivity
  · intro p
    split
    · rename_i hp
      calc
        _ = u⁻¹ * (u / ((p : ℕ) : ℝ)) := by rw [← mul_div_assoc, inv_mul_cancel₀ hu.ne']
        _ ≤ _ := by
          gcongr
          dsimp [u]
          exact min_le_min_left _ (by nlinarith [abs_nonneg (b p)])
    · positivity

private theorem additiveValue_sub_log (a : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    additiveValue a n - c * Real.log n =
      additiveValue (fun p ↦ a p - c * Real.log p) n := by
  rw [Real.log_nat_eq_sum_factorization n]
  simp only [additiveValue, Finsupp.sum, mul_sum, mul_sub, sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun _ _ ↦ by ring

/-- If the valuation of each retained prime is bounded, and all other
dividing primes have small residual increments, the residual is at most a
constant plus a small multiple of the logarithm. -/
private theorem residual_bound (b : ℕ → ℝ) (S : Finset ℕ) (K n : ℕ) {u : ℝ}
    (hu : 0 ≤ u)
    (hS : ∀ p ∈ S, n.factorization p ≤ K)
    (hrest : ∀ p ∈ n.primeFactors, p ∉ S → |b p| ≤ u * Real.log p) :
    |additiveValue b n| ≤ (K : ℝ) * (∑ p ∈ S, |b p|) + u * Real.log n := by
  classical
  rw [Real.log_nat_eq_sum_factorization n]
  simp only [additiveValue, Finsupp.sum, Nat.support_factorization, mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ n.primeFactors, ((if p ∈ S then (K : ℝ) * |b p| else 0) +
        u * ((n.factorization p : ℝ) * Real.log p)) := by
      apply sum_le_sum
      intro p hp
      have hlog : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      by_cases hs : p ∈ S
      · rw [ite_eq_left hs]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hS p hs) (abs_nonneg _)).trans
          (le_add_of_nonneg_right (by positivity))
      · rw [ite_eq_right hs, zero_add, ← mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hrest p hp hs) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter]
      gcongr
      exact fun _ hp ↦ (mem_filter.mp hp).2

private theorem slope_eq_zero (a : ℕ → ℝ) (c R δ : ℝ) (hδ : 0 < δ)
    (hconc : ∀ M : ℕ, ∃ N : ShiftSpec.Positive, M ≤ (N : ℕ) ∧
      ENNReal.ofReal δ ≤ (ShiftSpec.uniformPrefix N : Measure ℕ)
        {n | |additiveValue a n| ≤ R})
    (hb : Summable (fun p : Nat.Primes ↦
      min 1 (|a p - c * Real.log (p : ℕ)| ^ 2) / ((p : ℕ) : ℝ))) : c = 0 := by
  classical
  by_contra hc
  let u := |c| / 2
  have hu : 0 < u := half_pos (abs_pos.mpr hc)
  let ε := u * Real.log 2
  have hε : 0 < ε := mul_pos hu (Real.log_pos (by norm_num))
  let b (p : ℕ) := a p - c * Real.log p
  let f (p : Nat.Primes) := if ε < |b p| then 1 / ((p : ℕ) : ℝ) else 0
  have hf : Summable f := summable_large_increments b hε hb
  obtain ⟨S, hS⟩ := (summable_iff_vanishing_norm.mp hf)
    (δ / 4) (by positivity)
  obtain ⟨K : ℕ, hK⟩ := exists_nat_gt ((S.card : ℝ) / (δ / 4))
  have hKpos : 0 < (K : ℝ) :=
    (div_nonneg (Nat.cast_nonneg _) (by positivity)).trans_lt hK
  have hsmall : (∑ p ∈ S, 1 / (((p : ℕ) ^ K : ℕ) : ℝ)) ≤ δ / 4 := by
    calc
      _ ≤ ∑ _p ∈ S, 1 / (K : ℝ) := by
        apply sum_le_sum
        intro p _
        have hk : K < (p : ℕ) ^ K := Nat.lt_pow_self p.property.one_lt
        exact one_div_le_one_div_of_le hKpos (by exact_mod_cast hk.le)
      _ = (S.card : ℝ) / K := by simp [div_eq_mul_inv]
      _ ≤ _ := by
        exact (div_le_iff₀ hKpos).mpr (by
          have := (div_lt_iff₀ (show 0 < δ / 4 by positivity)).mp hK
          linarith)
  let T := S.image (Subtype.val : Nat.Primes → ℕ)
  let C := (K : ℝ) * ∑ p ∈ T, |b p|
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ n : ℕ, L ≤ n → R + C < u * Real.log n := by
    have ht : Tendsto (fun n : ℕ ↦ u * Real.log n) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hu).mpr (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    exact eventually_atTop.mp (ht.eventually_gt_atTop (R + C))
  obtain ⟨M : ℕ, hM⟩ := exists_nat_gt ((L : ℝ) / (δ / 4))
  obtain ⟨N, hN, hmass⟩ := hconc M
  let Q := ((Icc 1 (N : ℕ)).subtype Nat.Prime).filter (fun p ↦ p ∉ S ∧ ε < |b p|)
  have hQ : (∑ p ∈ Q, 1 / ((p : ℕ) : ℝ)) ≤ δ / 4 := by
    have hd : Disjoint Q S := disjoint_left.mpr fun p hp ↦ (mem_filter.mp hp).2.1
    have ht := hS Q hd
    rw [Real.norm_eq_abs] at ht
    refine le_of_lt (lt_of_le_of_lt ?_ ht)
    calc
      _ = ∑ p ∈ Q, f p := sum_congr rfl fun p hp ↦ by simp [f, (mem_filter.mp hp).2.2]
      _ ≤ _ := le_abs_self _
  let D₁ := S.biUnion fun p ↦ (Icc 1 (N : ℕ)).filter fun n ↦ (p : ℕ) ^ K ∣ n
  let D₂ := Q.biUnion fun p ↦ (Icc 1 (N : ℕ)).filter fun n ↦ (p : ℕ) ∣ n
  have hD₁ : (D₁.card : ℝ) ≤ (N : ℕ) * (δ / 4) :=
    (card_multiples_union_le S (fun p ↦ (p : ℕ) ^ K) N).trans (by gcongr)
  have hD₂ : (D₂.card : ℝ) ≤ (N : ℕ) * (δ / 4) :=
    (card_multiples_union_le Q Subtype.val N).trans (by gcongr)
  have hLcard : ((range L).card : ℝ) < (N : ℕ) * (δ / 4) := by
    rw [card_range]
    exact (div_lt_iff₀ (show 0 < δ / 4 by positivity)).mp
      (hM.trans_le (by exact_mod_cast hN))
  let A := (Icc 1 (N : ℕ)).filter fun n ↦ |additiveValue a n| ≤ R
  have hA : δ * (N : ℕ) ≤ (A.card : ℝ) := prefix_concentration_count a R δ N hmass
  have hex : ∃ n ∈ A, n ∉ (D₁ ∪ D₂) ∪ range L := by
    by_contra! h
    have hcard : (A.card : ℝ) ≤ ((D₁ ∪ D₂) ∪ range L).card := by
      exact_mod_cast card_le_card h
    have hcard' : (((D₁ ∪ D₂) ∪ range L).card : ℝ) ≤
        (D₁.card : ℝ) + D₂.card + (range L).card := by
      exact_mod_cast (card_union_le (D₁ ∪ D₂) (range L)).trans
        (Nat.add_le_add_right (card_union_le D₁ D₂) _)
    have hN₀ : (0 : ℝ) ≤ (N : ℕ) := Nat.cast_nonneg _
    nlinarith
  obtain ⟨n, hn, hnD⟩ := hex
  have hnI := (mem_filter.mp hn).1
  have hnpos : 0 < n := (mem_Icc.mp hnI).1
  have hn₀ : n ≠ 0 := hnpos.ne'
  have hnL : L ≤ n := by
    by_contra! hx
    exact hnD (mem_union.mpr (Or.inr (mem_range.mpr hx)))
  have hvaluation (p : ℕ) (hp : p ∈ T) : n.factorization p ≤ K := by
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    apply le_of_lt
    rw [lt_iff_not_ge, ← q.property.pow_dvd_iff_le_factorization hn₀]
    intro hd
    have hm : n ∈ D₁ := mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨hnI, hd⟩⟩
    exact hnD (mem_union_left _ (mem_union_left _ hm))
  have hrest (p : ℕ) (hp : p ∈ n.primeFactors) (hpT : p ∉ T) :
      |b p| ≤ u * Real.log p := by
    let q : Nat.Primes := ⟨p, Nat.prime_of_mem_primeFactors hp⟩
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast q.property.two_le
    have hlog : ε ≤ u * Real.log p :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hp₂) hu.le
    apply le_trans _ hlog
    by_contra! hbig
    have hq : q ∈ Q := mem_filter.mpr ⟨mem_subtype.mpr (mem_Icc.mpr
      ⟨q.property.one_lt.le, (Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hnI).2⟩),
      fun hq ↦ hpT (mem_image_of_mem _ hq), hbig⟩
    have hm : n ∈ D₂ :=
      mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨hnI, Nat.dvd_of_mem_primeFactors hp⟩⟩
    exact hnD (mem_union_left _ (mem_union_right _ hm))
  have hres := residual_bound b T K n hu.le hvaluation hrest
  have htri := abs_sub_le (additiveValue a n) 0 (additiveValue b n)
  have heq : additiveValue a n - additiveValue b n = c * Real.log n := by
    rw [← additiveValue_sub_log a c n]
    ring
  have hlog : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hnI).1)
  simp only [sub_zero, zero_sub, abs_neg, heq, abs_mul, abs_of_nonneg hlog] at htri
  have hnR := (mem_filter.mp hn).2
  have hlarge := hL n hnL
  change |additiveValue b n| ≤ C + u * Real.log n at hres
  dsimp [u] at hlarge hres
  nlinarith only [htri, hnR, hlarge, hres]

/-- A fixed positive concentration of the completely additive statistic
implies summability of the truncated squared prime increments. -/
theorem concentration : ConcentrationSpec.concentrationStatement := by
  intro a R δ hR hδ hconc
  obtain ⟨C, hC⟩ := concentrationFrequencies δ hδ
  obtain ⟨E, hEb, hEm, hEp, hE⟩ := hC a R hR hconc
  obtain ⟨c, _, hc⟩ := concentrationSlope a E C hEb hEm hEp (by
    intro s hs
    obtain ⟨t, ht, hsum, hbound⟩ := hE s hs
    exact ⟨t, ht, fun N ↦ (phaseFrequencyCost_le_tsum a s t hsum N).trans hbound⟩)
  have hz := slope_eq_zero a c R δ hδ hconc hc
  rw [hz] at hc
  simp only [zero_mul, sub_zero, sq_abs] at hc
  exact hc

end ComplexShiftLimits
