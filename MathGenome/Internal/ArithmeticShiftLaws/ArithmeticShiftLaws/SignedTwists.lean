import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SignedTwists
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CountRows
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleReduction
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeEstimates
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CharacterPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.PSeries

open Filter
open scoped BigOperators Topology
open ArithmeticShiftLaws.SignedTwistsSpec

namespace ArithmeticShiftLaws

noncomputable section

abbrev bandMultiplicity := SignedTwistsSpec.bandMultiplicity
abbrev countTwist := SignedTwistsSpec.countTwist
abbrev signedCountTwist := SignedTwistsSpec.signedCountTwist
abbrev gridSite := SignedTwistsSpec.gridSite
abbrev signedCountTest := SignedTwistsSpec.signedCountTest
abbrev gridPhase := SignedTwistsSpec.gridPhase
abbrev CommonGrid := SignedTwistsSpec.CommonGrid
abbrev repeatedBandPrime := SignedTwistsSpec.repeatedBandPrime

private theorem grid_multiplier {q : ℕ} {s : ℚ} (hs : s.den ∣ q) :
    (q / s.den) * s.den = q := Nat.div_mul_cancel hs

private theorem gridSite_cast {q : ℕ} {s : ℚ} (hs : s.den ∣ q) :
    (gridSite q s : ℚ) = (q : ℚ) * s := by
  have hd : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.den_ne_zero
  have hq : ((q / s.den : ℕ) : ℚ) * (s.den : ℚ) = (q : ℚ) := by
    exact_mod_cast grid_multiplier hs
  have hs' := (primitiveReduced s).2
  change (s.num : ℚ) / (s.den : ℚ) = s at hs'
  change (((((q / s.den : ℕ) : ℤ) * s.num) : ℤ) : ℚ) = _
  rw [Int.cast_mul, Int.cast_natCast]
  calc
    _ = (q : ℚ) * ((s.num : ℚ) / (s.den : ℚ)) := by
      rw [← hq, ← mul_div_assoc, mul_right_comm _ (s.den : ℚ), mul_div_cancel_right₀ _ hd]
    _ = _ := congrArg (fun t : ℚ => (q : ℚ) * t) hs'

theorem commonGridExists : commonGridExistsStatement := by
  intro S
  exact ⟨∏ s ∈ S, s.den, Finset.prod_pos (fun s _ => s.den_pos),
    fun s hs => Finset.dvd_prod_of_mem Rat.den hs⟩

theorem gridGeometry : gridGeometryStatement := by
  intro q S h
  rcases h with ⟨hq, hS⟩
  constructor
  · intro s hs t ht eq
    have he := congrArg (fun z : ℤ => (z : ℚ)) eq
    rw [gridSite_cast (hS s hs), gridSite_cast (hS t ht)] at he
    exact mul_left_cancel₀ (by exact_mod_cast hq.ne') he
  · intro s hs n
    have hm : (((q / s.den : ℕ) : ℤ) * (s.den : ℤ)) = (q : ℤ) := by
      exact_mod_cast grid_multiplier (hS s hs)
    change (q : ℤ) * n + ((q / s.den : ℕ) : ℤ) * s.num =
      ((q / s.den : ℕ) : ℤ) * ((s.den : ℤ) * n + s.num)
    rw [mul_add, ← mul_assoc, hm]

private theorem sum_multiples {K : Type*} [AddCommMonoid K] (q M : ℕ) (hq : 0 < q)
    (f : ℕ → K) :
    (∑ j ∈ Finset.Icc 1 M, if q ∣ j then f j else 0) =
      ∑ n ∈ Finset.Icc 1 (M / q), f (q * n) := by
  classical
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun n _ => q * n)
  · intro n hn
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hn
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hq hn₁,
      (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hq).mp hn₂)⟩, dvd_mul_right _ _⟩
  · intro n hn k hk e
    exact Nat.eq_of_mul_eq_mul_left hq e
  · intro j hj
    obtain ⟨hj, k, rfl⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hq).mpr ?_⟩, rfl⟩
    · exact Nat.pos_of_ne_zero (fun e => by simp [e] at hj₁)
    · simpa [Nat.mul_comm] using hj₂
  · intros
    rfl

theorem gridTests : gridTestsStatement := by
  intro q d N r a b hq hd hN f
  classical
  let g : ℕ → ℂ := fun j =>
    if j % (q * d) = q * (r % d) ∧ (j : ℝ) / ↑(q * N) ∈ Set.Ioc a b then f j else 0
  have hg (j : ℕ) : (if q ∣ j then g j else 0) = g j := by
    by_cases hj : q ∣ j
    · simp [hj]
    · simp only [hj, ite_false, g]
      split
      next h =>
        exfalso
        apply hj
        have he := Nat.mod_add_div j (q * d)
        rw [h.1, Nat.mul_assoc, ← Nat.mul_add] at he
        exact ⟨_, he.symm⟩
      next => rfl
  have he (n : ℕ) : g (q * n) =
      if n % d = r % d ∧ (n : ℝ) / N ∈ Set.Ioc a b then f (q * n) else 0 := by
    have hcast : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    simp only [g, Nat.mul_mod_mul_left, Nat.mul_right_inj hq.ne', Nat.cast_mul]
    rw [mul_div_mul_left _ _ hcast]
  have H := sum_multiples q (q * N) hq g
  simp only [hg, Nat.mul_div_cancel_left _ hq, he] at H
  unfold CoreSpec.prefixAverage
  change _ = (q : ℂ) * ((∑ j ∈ Finset.Icc 1 (q * N), g j) / ↑(q * N))
  rw [H, Nat.cast_mul]
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp

private theorem bandMultiplicity_mul (θ : ℝ) (N m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    bandMultiplicity θ N (m * n) = bandMultiplicity θ N m + bandMultiplicity θ N n := by
  simp [bandMultiplicity, SignedTwistsSpec.bandMultiplicity, CoreSpec.primeExponent,
    Nat.factorization_mul hm.ne' hn.ne', Finset.sum_add_distrib]

theorem countTwistsMultiplicative : countTwistsMultiplicativeStatement := by
  intro θ N e v w
  have h : CoreSpec.IsCompletelyMultiplicative (countTwist θ N v w) := by
    constructor
    · simp [countTwist, SignedTwistsSpec.countTwist,
        SignedTwistsSpec.bandMultiplicity, CountingFunctionsSpec.bigOmega, CoreSpec.primeExponent]
    · intro m n hm hn
      simp only [countTwist, SignedTwistsSpec.countTwist]
      rw [← Circle.exp_add, show CountingFunctionsSpec.bigOmega (m * n) = _ from bigOmega_mul m n hm hn,
        show SignedTwistsSpec.bandMultiplicity θ N (m * n) = _ from bandMultiplicity_mul θ N m n hm hn,
        Nat.cast_add, Nat.cast_add]
      congr 1
      ring
  refine ⟨h, ?_, ?_⟩
  · simp [SignedTwistsSpec.signedCountTwist,
      liouvillePhase_completelyMultiplicative.1, h.1]
  · intro m n hm hn
    simp only [SignedTwistsSpec.signedCountTwist,
      liouvillePhase_completelyMultiplicative.2 m n hm hn, mul_pow, h.2 m n hm hn]
    ac_rfl

private theorem mem_poissonBand {θ : ℝ} {N p : ℕ} :
    p ∈ poissonPrimeBand θ N ↔ p.Prime ∧ BitDataSpec.bitBase N < (p : ℝ) ∧
      (p : ℝ) ≤ (BitDataSpec.bitBase N) ^ (Real.exp θ) := by
  simp only [poissonPrimeBand, CountRowsSpec.poissonPrimeBand, BitDataSpec.primeBand,
    Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun ⟨hh, hp, hl⟩ => ⟨hp, hl, (Nat.le_floor_iff' hp.ne_zero).mp hh⟩,
    fun ⟨hp, hl, hh⟩ => ⟨Nat.le_floor hh, hp, hl⟩⟩

private theorem bitBase_tendsto : Tendsto BitDataSpec.bitBase atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_right _ _)
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem fixedMultiplierCounts : fixedMultiplierCountsStatement := by
  intro m hm
  constructor
  · intro n hn e
    refine ⟨by simp only [liouvillePhase_completelyMultiplicative.2 m n hm hn, mul_pow], ?_, ?_⟩
    · change n.primeFactors.card ≤ (m * n).primeFactors.card
      rw [Nat.primeFactors_mul hm.ne' hn.ne']
      exact Finset.card_le_card Finset.subset_union_right
    · change (m * n).primeFactors.card ≤ n.primeFactors.card + m.primeFactors.card
      rw [Nat.primeFactors_mul hm.ne' hn.ne', add_comm]
      exact Finset.card_union_le _ _
  · intro θ
    filter_upwards [(tendsto_atTop.1 bitBase_tendsto) (m : ℝ)] with N hN n hn
    have hnot (p : ℕ) (hp : p ∈ poissonPrimeBand θ N) : ¬ p ∣ m := by
      intro h
      exact ((mem_poissonBand.mp hp).2.1.not_ge)
        ((show (p : ℝ) ≤ m by exact_mod_cast Nat.le_of_dvd hm h).trans hN)
    have hzero : bandMultiplicity θ N m = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      exact Nat.factorization_eq_zero_of_not_dvd (hnot p hp)
    refine ⟨by simp only [bandMultiplicity_mul θ N m n hm hn, hzero, zero_add], ?_⟩
    simp only [CountRowsSpec.poissonPrimeCount, (Nat.mul_pos hm hn).ne',
      hn.ne', ite_false]
    apply Finset.sum_congr rfl
    intro p hp
    have H : p ∣ m * n ↔ p ∣ n :=
      ⟨fun h => ((mem_poissonBand.mp hp).1.dvd_mul.mp h).resolve_left (hnot p hp),
        fun h => dvd_mul_of_dvd_right h m⟩
    simp only [H]

private theorem mem_primesUpTo (x : ℝ) (p : ℕ) :
    p ∈ LocalUniformity.primesUpTo x ↔ p.Prime ∧ (p : ℝ) ≤ x :=
  LocalUniformity.mem_primesUpTo x p

private theorem sum_B_eq (M : ℕ) :
    countPrimeReciprocalSum M = ∑ p ∈ LocalUniformity.primesUpTo (M : ℝ), (1 : ℝ) / p := by
  unfold countPrimeReciprocalSum CountRowsSpec.countPrimeReciprocalSum
  congr 1
  ext p
  simp only [ Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff, mem_primesUpTo, Nat.cast_le]
  exact and_comm

private theorem B_tendsto : Tendsto countPrimeReciprocalSum atTop atTop := by
  obtain ⟨B, C, hC0, h⟩ := PrimeEstimates.reciprocalMertens
  have hl : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hl
  apply tendsto_atTop_mono' atTop
    (f₂ := countPrimeReciprocalSum) (f₁ := fun N : ℕ => Real.log (Real.log (N : ℝ)) + B - C)
  · filter_upwards [eventually_ge_atTop (3 : ℕ), (tendsto_atTop.1 hl) 1] with N hN hlog
    have H := (abs_le.mp (h (N : ℝ) (by exact_mod_cast hN))).1
    rw [← sum_B_eq] at H
    have hC := (div_le_iff₀ (show 0 < Real.log (N : ℝ) by linarith)).2
      (show C ≤ C * Real.log (N : ℝ) from le_mul_of_one_le_right
        hC0 hlog)
    linarith
  · exact tendsto_atTop_add_const_right _ (-C) (tendsto_atTop_add_const_right _ B hll)

theorem countPrimeReciprocalRatio : countPrimeReciprocalRatioStatement := by
  intro q hq
  have ht : Tendsto (fun N => 1 + ((q : ℝ) + 1) / countPrimeReciprocalSum N) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (q : ℝ) + 1)).div_atTop B_tendsto)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [(tendsto_atTop.1 B_tendsto) 1] with N hN
    have hB : 0 < countPrimeReciprocalSum N := by linarith
    change 1 ≤ countPrimeReciprocalSum (q * N) / countPrimeReciprocalSum N
    apply (le_div_iff₀ hB).2
    rw [one_mul, sum_B_eq, sum_B_eq]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      have H := (mem_primesUpTo _ _).1 hp
      have hcut : (N : ℝ) ≤ ((q * N : ℕ) : ℝ) := by
        exact_mod_cast le_mul_of_one_le_left (Nat.zero_le N) hq
      exact (mem_primesUpTo _ _).2 ⟨H.1, H.2.trans hcut⟩
    · intro p _ _
      positivity
  · filter_upwards [(tendsto_atTop.1 B_tendsto) 1, eventually_ge_atTop (1 : ℕ)] with N hBN hN
    have hB : 0 < countPrimeReciprocalSum N := by linarith
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    change countPrimeReciprocalSum (q * N) / countPrimeReciprocalSum N ≤
      1 + ((q : ℝ) + 1) / countPrimeReciprocalSum N
    apply (div_le_iff₀ hB).2
    rw [add_mul, one_mul, div_mul_cancel₀ _ hB.ne']
    rw [add_comm (countPrimeReciprocalSum N)]
    apply sub_le_iff_le_add.mp
    rw [sum_B_eq, sum_B_eq]
    let P := LocalUniformity.primesUpTo (q * N : ℕ)
    let T := LocalUniformity.primesUpTo (N : ℝ)
    change (∑ p ∈ P, (1 : ℝ) / p) - (∑ p ∈ T, (1 : ℝ) / p) ≤ _
    have hTP : T ⊆ P := by
      intro p hp
      have H := (mem_primesUpTo _ _).1 hp
      have hcut : (N : ℝ) ≤ ((q * N : ℕ) : ℝ) := by
        exact_mod_cast le_mul_of_one_le_left (Nat.zero_le N) hq
      exact (mem_primesUpTo _ _).2 ⟨H.1, H.2.trans hcut⟩
    rw [← Finset.sum_sdiff_eq_sub hTP]
    have hcard : (P \ T).card ≤ q * N + 1 := by
      rw [← Finset.card_range (q * N + 1)]
      apply Finset.card_le_card
      intro p hp
      have H := (mem_primesUpTo _ _).1 (Finset.mem_sdiff.mp hp).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast H.2))
    calc
      _ ≤ ∑ _p ∈ P \ T, (1 : ℝ) / N := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hp, ht⟩ := Finset.mem_sdiff.mp hp
        have hprime := ((mem_primesUpTo _ _).1 hp).1
        have hlt : (N : ℝ) < p :=
          lt_of_not_ge (fun he => ht ((mem_primesUpTo _ _).2 ⟨hprime, he⟩))
        exact one_div_le_one_div_of_le hN' hlt.le
      _ = ((P \ T).card : ℝ) / N := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ _ := by
        apply (div_le_iff₀ hN').2
        have hc : ((P \ T).card : ℝ) ≤ (q : ℝ) * N + 1 := by exact_mod_cast hcard
        have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
        linarith

private theorem band_reciprocal_bound {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, ∀ N : ℕ, (∑ p ∈ poissonPrimeBand θ N, (1 : ℝ) / p) ≤
      θ + C / Real.log (BitDataSpec.bitBase N) := by
  obtain ⟨C, _, h⟩ := PrimeEstimates.reciprocalInterval
  refine ⟨C, fun N => ?_⟩
  let x := BitDataSpec.bitBase N
  have hx : 3 ≤ x := le_max_left _ _
  have hx0 : 0 < x := by linarith
  have hxlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hxy : x ≤ x ^ Real.exp θ := by
    nth_rw 1 [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Real.one_le_exp_iff.mpr hθ.le)
  have hband : poissonPrimeBand θ N =
      LocalUniformity.primesUpTo (x ^ Real.exp θ) \ LocalUniformity.primesUpTo x := by
    ext p
    simp only [mem_poissonBand, Finset.mem_sdiff, mem_primesUpTo]
    constructor
    · rintro ⟨hp, hl, hu⟩
      exact ⟨⟨hp, hu⟩, fun hh => hl.not_ge hh.2⟩
    · rintro ⟨⟨hp, hu⟩, hl⟩
      exact ⟨hp, lt_of_not_ge (fun hh => hl ⟨hp, hh⟩), hu⟩
  rw [hband]
  have H := (abs_le.mp (h x _ hx hxy)).2
  rw [Real.log_rpow hx0, mul_div_cancel_right₀ _ hxlog.ne', Real.log_exp] at H
  linarith

private theorem norm_circle_sub_le_two (a b : Circle) : ‖(a : ℂ) - (b : ℂ)‖ ≤ 2 := by
  simpa [one_add_one_eq_two] using norm_sub_le (a : ℂ) (b : ℂ)

private theorem circle_exp_lipschitz (a b : ℝ) :
    ‖(Circle.exp a : ℂ) - (Circle.exp b : ℂ)‖ ≤ |a - b| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)
  rw [mul_comm Complex.I] at h
  rw [← Circle.coe_exp, Real.norm_eq_abs] at h
  have he : (Circle.exp a : ℂ) - (Circle.exp b : ℂ) =
      (Circle.exp b : ℂ) * ((Circle.exp (a - b) : ℂ) - 1) := by
    rw [mul_sub, mul_one, ← Circle.coe_mul, ← Circle.exp_add]
    congr 3
    ring
  rw [he, norm_mul, Circle.norm_coe, one_mul]
  exact h

private theorem bandMultiplicity_prime {θ : ℝ} {N p : ℕ} (hp : p.Prime) :
    bandMultiplicity θ N p = if p ∈ poissonPrimeBand θ N then 1 else 0 := by
  classical
  simp [bandMultiplicity, SignedTwistsSpec.bandMultiplicity, CoreSpec.primeExponent,
    hp.factorization, Finsupp.single_apply]

theorem countTwistDistance : countTwistDistanceStatement := by
  intro θ hθ q hq v w
  obtain ⟨C, hC⟩ := band_reciprocal_bound hθ
  refine ⟨fun N => 4 * (C / Real.log (BitDataSpec.bitBase N)), ?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul
      (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp bitBase_tendsto) (a := C))
  · filter_upwards [(tendsto_atTop.1 B_tendsto) 1] with N hN
    let P := (Finset.Icc 1 (q * N)).filter Nat.Prime
    let T := poissonPrimeBand θ N
    let k := v ^ 2 / countPrimeReciprocalSum N
    have hB : 0 < countPrimeReciprocalSum N := by linarith
    have hsB : 0 < Real.sqrt (countPrimeReciprocalSum N) := Real.sqrt_pos.2 hB
    have hsum : (∑ p ∈ P, (1 : ℝ) / p) = countPrimeReciprocalSum (q * N) := by
      rw [sum_B_eq]
      congr 1
      ext p
      simp only [P, Finset.mem_filter, Finset.mem_Icc, mem_primesUpTo, Nat.cast_le]
      exact ⟨fun ⟨h, hp⟩ => ⟨hp, h.2⟩, fun ⟨hp, h⟩ => ⟨⟨hp.one_lt.le, h⟩, hp⟩⟩
    change (∑ p ∈ P, ‖(countTwist θ N v w p : ℂ) - 1‖ ^ 2 / (p : ℝ)) ≤ _
    calc
      _ ≤ ∑ p ∈ P, (k * (1 / (p : ℝ)) + if p ∈ T then 4 * (1 / (p : ℝ)) else 0) := by
        apply Finset.sum_le_sum
        intro p hp
        have hprime := (Finset.mem_filter.mp hp).2
        have hK : 0 ≤ k := div_nonneg (sq_nonneg _) hB.le
        split_ifs with ht
        · have H := norm_circle_sub_le_two (countTwist θ N v w p) 1
          rw [Circle.coe_one] at H
          have H' : ‖(countTwist θ N v w p : ℂ) - 1‖ ^ 2 ≤ 4 := by
            nlinarith [norm_nonneg ((countTwist θ N v w p : ℂ) - 1)]
          have HH := div_le_div_of_nonneg_right H' (Nat.cast_nonneg p)
          simp only [mul_one_div]
          exact HH.trans (le_add_of_nonneg_left (div_nonneg hK (Nat.cast_nonneg p)))
        · have hO := (bigOmega_eq_one_iff p hprime.pos).mpr hprime
          have H := circle_exp_lipschitz (v / Real.sqrt (countPrimeReciprocalSum N)) 0
          rw [Circle.exp_zero, Circle.coe_one, sub_zero] at H
          have H' : ‖(countTwist θ N v w p : ℂ) - 1‖ ≤
              |v / Real.sqrt (countPrimeReciprocalSum N)| := by
            simpa [countTwist, SignedTwistsSpec.countTwist, hO,
              bandMultiplicity_prime hprime, show p ∉ poissonPrimeBand θ N from ht] using H
          have HH := pow_le_pow_left₀ (norm_nonneg _) H' 2
          rw [sq_abs, div_pow, Real.sq_sqrt hB.le] at HH
          rw [add_zero, mul_one_div]
          exact div_le_div_of_nonneg_right HH (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, ← Finset.sum_filter,
          ← Finset.mul_sum]
        have H := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset (fun p => p ∈ P) T)
          (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)) (fun p _ _ => by positivity)
        have H' : (P.filter fun p => p ∈ T) = T.filter fun p => p ∈ P := by
          ext p
          simp [and_comm]
        have hst := hC N
        rw [H']
        dsimp [k]
        linarith [show v ^ 2 / countPrimeReciprocalSum N * countPrimeReciprocalSum (q * N) =
          v ^ 2 * countPrimeReciprocalSum (q * N) / countPrimeReciprocalSum N by ring]


private theorem factorization_pos_of_mem {n p : ℕ} (hp : p ∈ n.primeFactors) :
    1 ≤ n.factorization p := by
  obtain ⟨hprime, hd, hn⟩ := Nat.mem_primeFactors.mp hp
  exact hprime.factorization_pos_of_dvd hn hd

private theorem omega_le_bigOmega (n : ℕ) : omega n ≤ bigOmega n := by
  change n.primeFactors.card ≤ ∑ p ∈ n.primeFactors, n.factorization p
  calc
    _ = ∑ _p ∈ n.primeFactors, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun p hp => factorization_pos_of_mem hp

private theorem excess_le_square_divisors {n M : ℕ} (hn : 0 < n) (hnM : n ≤ M) :
    bigOmega n - omega n ≤
      2 * ∑ d ∈ Finset.Icc 2 M, if d ^ 2 ∣ n then (1 : ℕ) else 0 := by
  classical
  let S := n.primeFactors.sigma (fun p => Finset.Icc 1 (n.factorization p / 2))
  have hcard : S.card = ∑ p ∈ n.primeFactors, n.factorization p / 2 := by
    simp [S, Finset.card_sigma, Nat.card_Icc]
  have hle : bigOmega n - omega n ≤ 2 * S.card := by
    rw [hcard]
    change (∑ p ∈ n.primeFactors, n.factorization p) - n.primeFactors.card ≤ _
    have hs : n.primeFactors.card = ∑ _p ∈ n.primeFactors, (1 : ℕ) := by simp
    rw [hs, ← Finset.sum_tsub_distrib _ (fun _ => factorization_pos_of_mem),
      Finset.mul_sum]
    exact Finset.sum_le_sum (fun p _ => by omega)
  refine hle.trans (Nat.mul_le_mul_left 2 ?_)
  rw [← Finset.card_filter]
  apply Finset.card_le_card_of_injOn (fun x : Sigma (fun _ : ℕ => ℕ) => x.1 ^ x.2)
  · rintro ⟨p, j⟩ hj
    obtain ⟨hp, hj⟩ := Finset.mem_sigma.mp hj
    have hj' : j ∈ Finset.Icc 1 (n.factorization p / 2) := hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj'
    have hprime := (Nat.mem_primeFactors.mp hp).1
    have hd : (p ^ j) ^ 2 ∣ n := by
      rw [← pow_mul, hprime.pow_dvd_iff_le_factorization hn.ne']
      change j * 2 ≤ n.factorization p
      omega
    have hdiv : p ^ j ∣ n := (dvd_pow dvd_rfl (by decide : 2 ≠ 0)).trans hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hprime.two_le.trans (Nat.le_self_pow (show 0 < j from hj1).ne' _), (Nat.le_of_dvd hn hdiv).trans hnM⟩, hd⟩
  · rintro ⟨p, j⟩ hj ⟨r, k⟩ hk he
    obtain ⟨hp, hj⟩ := Finset.mem_sigma.mp hj
    obtain ⟨hr, hk⟩ := Finset.mem_sigma.mp hk
    have hp' := (Nat.mem_primeFactors.mp hp).1
    have hr' := (Nat.mem_primeFactors.mp hr).1
    have hj' : 0 < j := (Finset.mem_Icc.mp hj).1
    have hk' : 0 < k := (Finset.mem_Icc.mp hk).1
    change p ^ j = r ^ k at he
    have hpr : p = r := by
      have h : p ∣ r ^ k := he ▸ (dvd_pow dvd_rfl hj'.ne' : p ∣ p ^ j)
      exact (Nat.prime_dvd_prime_iff_eq hp' hr').mp (hp'.dvd_of_dvd_pow h)
    subst r
    have hjk : j = k := (pow_right_injective₀ hp'.pos hp'.ne_one) he
    subst k
    rfl

private theorem sum_square_divisors_le (M : ℕ) (T : Finset ℕ)
    (hT : ∀ d ∈ T, 0 < d) :
    (∑ n ∈ Finset.Icc 1 M, ∑ d ∈ T, if d ^ 2 ∣ n then (1 : ℝ) else 0) ≤
      (M : ℝ) * ∑ d ∈ T, (1 : ℝ) / (d : ℝ) ^ 2 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  rw [sum_multiples (d ^ 2) M (Nat.pow_pos (hT d hd)), Finset.sum_const, nsmul_eq_mul,
    mul_one, Nat.card_Icc]
  simp only [Nat.add_sub_cancel]
  have hpos : (0 : ℝ) < (d : ℝ) ^ 2 := by exact_mod_cast Nat.pow_pos (hT d hd) (n := 2)
  rw [mul_one_div, le_div_iff₀ hpos]
  exact_mod_cast Nat.div_mul_le_self M (d ^ 2)

private theorem square_reciprocals_summable :
    Summable (fun d : ℕ => (1 : ℝ) / (d : ℝ) ^ 2) :=
  Real.summable_one_div_nat_pow.mpr (by decide)

theorem excessMeanBound : excessMeanBoundStatement := by
  intro A
  let C := ∑' d : ℕ, (1 : ℝ) / (d : ℝ) ^ 2
  refine ⟨2 * (A : ℝ) * C, fun N => ?_⟩
  have hC : 0 ≤ C := tsum_nonneg (fun d => by positivity)
  by_cases hN : N = 0
  · simp [hN]
    positivity
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hN)).2
  calc
    _ ≤ 2 * ∑ n ∈ Finset.Icc 1 (A * N),
        ∑ d ∈ Finset.Icc 2 (A * N), if d ^ 2 ∣ n then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      have H := excess_le_square_divisors (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
      exact_mod_cast H
    _ ≤ 2 * ((A * N : ℕ) * ∑ d ∈ Finset.Icc 2 (A * N), (1 : ℝ) / (d : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_square_divisors_le _ _
        (fun _ hd => by have := (Finset.mem_Icc.mp hd).1; omega)) (by norm_num)
    _ ≤ _ := by
      push_cast
      have H := square_reciprocals_summable.sum_le_tsum (Finset.Icc 2 (A * N))
        (fun _ _ => by positivity)
      calc
        _ ≤ 2 * ((A : ℝ) * N * C) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (by positivity)) (by norm_num)
        _ = _ := by ring

open Classical in
private theorem repeatedBand_le_square_sum (θ : ℝ) (N n : ℕ) :
    (if repeatedBandPrime θ N n then (1 : ℝ) else 0) ≤
      ∑ p ∈ poissonPrimeBand θ N, if p ^ 2 ∣ n then (1 : ℝ) else 0 := by
  classical
  split_ifs with h
  · obtain ⟨_, p, hp, hd⟩ := h
    calc
      1 = (if p ^ 2 ∣ n then (1 : ℝ) else 0) := (ite_eq_left hd).symm
      _ ≤ _ := Finset.single_le_sum (f := fun p : ℕ => if p ^ 2 ∣ n then (1 : ℝ) else 0)
        (fun p _ => by split <;> norm_num) hp
  · exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)

private theorem band_square_sum_tendsto (θ : ℝ) :
    Tendsto (fun N : ℕ => ∑ p ∈ poissonPrimeBand θ N, (1 : ℝ) / (p : ℝ) ^ 2)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨S, hS⟩ := square_reciprocals_summable.vanishing (Metric.ball_mem_nhds 0 hε)
  filter_upwards [(tendsto_atTop.1 bitBase_tendsto) (↑(S.sup id) : ℝ)] with N hN
  apply hS
  apply Finset.disjoint_left.mpr
  intro p hp hps
  have H : (p : ℝ) ≤ (S.sup id : ℕ) := by exact_mod_cast Finset.le_sup (f := id) hps
  exact (mem_poissonBand.mp hp).2.1.not_ge (H.trans hN)

theorem repeatedBandRare : repeatedBandRareStatement := by
  classical
  intro θ A
  refine squeeze_zero' ?_ ?_ (g := fun N : ℕ =>
    (A : ℝ) * ∑ p ∈ poissonPrimeBand θ N, (1 : ℝ) / (p : ℝ) ^ 2) ?_
  · exact Eventually.of_forall (fun N => div_nonneg
      (Finset.sum_nonneg (fun n _ => by split <;> norm_num)) (Nat.cast_nonneg N))
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hn : (0 : ℝ) < N := by exact_mod_cast hN
    apply (div_le_iff₀ hn).2
    have hle := sum_square_divisors_le (A * N) (poissonPrimeBand θ N)
      (fun p hp => (mem_poissonBand.mp hp).1.pos)
    refine (Finset.sum_le_sum (fun n _ => repeatedBand_le_square_sum θ N n)).trans
      (hle.trans_eq ?_)
    push_cast
    ring
  · simpa using (tendsto_const_nhds (x := (A : ℝ))).mul (band_square_sum_tendsto θ)


private theorem bandMultiplicity_eq_count {θ : ℝ} {N n : ℕ} (hn : 0 < n)
    (h : ¬ repeatedBandPrime θ N n) :
    bandMultiplicity θ N n = poissonPrimeCount θ N n := by
  simp only [bandMultiplicity, SignedTwistsSpec.bandMultiplicity, CoreSpec.primeExponent,
    poissonPrimeCount, CountRowsSpec.poissonPrimeCount, hn.ne', ite_false]
  apply Finset.sum_congr rfl
  intro p hp
  have hprime := (mem_poissonBand.mp hp).1
  split_ifs with hd
  · have hlo := hprime.factorization_pos_of_dvd hn.ne' hd
    have hhi : ¬ 2 ≤ n.factorization p :=
      fun H => h ⟨hn, p, hp, (hprime.pow_dvd_iff_le_factorization hn.ne').2 H⟩
    omega
  · exact Nat.factorization_eq_zero_of_not_dvd hd

private theorem gridPhase_at_mul (θ : ℝ) (N q : ℕ) (s : ℚ) (e : Bool) (v w : ℝ)
    (n : ℕ) (hm : 0 < q / s.den) (hn : 0 < n)
    (hband : bandMultiplicity θ N ((q / s.den) * n) = bandMultiplicity θ N n) :
    gridPhase q s N e v * signedCountTwist θ N e v w ((q / s.den) * n) =
      liouvillePhase n ^ e.toNat * Circle.exp
        (v * ((bigOmega n : ℝ) - countPrimeReciprocalSum N) /
          Real.sqrt (countPrimeReciprocalSum N) + w * bandMultiplicity θ N n) := by
  have hsign := ((fixedMultiplierCounts (q / s.den) hm).1 n hn e).1
  have hΩ := bigOmega_mul (q / s.den) n hm hn
  simp only [gridPhase, SignedTwistsSpec.gridPhase, signedCountTwist,
    SignedTwistsSpec.signedCountTwist, SignedTwistsSpec.countTwist]
  change _ * (liouvillePhase ((q / s.den) * n) ^ e.toNat * Circle.exp
    (v * (bigOmega ((q / s.den) * n) : ℝ) / Real.sqrt (countPrimeReciprocalSum N) +
      w * bandMultiplicity θ N ((q / s.den) * n))) = _
  rw [hsign, hΩ, hband, Nat.cast_add]
  rw [show ∀ a b c d : Circle, a⁻¹ * b * (a * c * d) = c * (b * d) from
    fun a b c d => by
      calc
        _ = (a⁻¹ * a) * (c * (b * d)) := by ac_rfl
        _ = _ := by simp, ← Circle.exp_add]
  congr 2
  ring

private theorem primitiveArgument_enlargement (s : ℚ) {N n : ℕ}
    (hn : n ∈ Finset.Icc 1 N) (hpos : 0 < (primitiveArgument s n).toNat) :
    (primitiveArgument s n).toNat ∈ Finset.Icc 1 ((s.den + s.num.natAbs) * N) := by
  obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
  have hN : 0 < N := hn1.trans hnN
  apply Finset.mem_Icc.mpr
  refine ⟨hpos, ?_⟩
  have hbound : primitiveArgument s n ≤ (((s.den + s.num.natAbs) * N : ℕ) : ℤ) := by
    change (s.den : ℤ) * (n : ℤ) + s.num ≤ _
    simp only [Nat.cast_mul, Nat.cast_add]
    have hnum : s.num ≤ (s.num.natAbs : ℤ) := Int.le_natAbs
    have hnN' : (n : ℤ) ≤ (N : ℤ) := by exact_mod_cast hnN
    have hN' : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hnN' (Int.natCast_nonneg _))
      (hnum.trans (le_mul_of_one_le_right (Int.natCast_nonneg _) hN'))
  exact Int.toNat_le.mpr hbound

private theorem primitive_sum_le (s : ℚ) (N : ℕ) (f : ℕ → ℝ)
    (h0 : f 0 = 0) (hf : ∀ k, 0 ≤ f k) :
    (∑ n ∈ Finset.Icc 1 N, f (primitiveArgument s n).toNat) ≤
      ∑ k ∈ Finset.Icc 1 ((s.den + s.num.natAbs) * N), f k := by
  classical
  let a : ℕ → ℕ := fun n => (primitiveArgument s n).toNat
  have he : (∑ n ∈ Finset.Icc 1 N, f (a n)) =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => 0 < a n), f (a n) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : 0 < a n
    · simp [hn]
    · simpa [hn, Nat.eq_zero_of_not_pos hn] using h0
  rw [he]
  apply Finset.sum_le_sum_of_injOn a
  · intro n hn k hk h
    have hn' : 0 < a n := (Finset.mem_filter.mp hn).2
    have hk' : 0 < a k := (Finset.mem_filter.mp hk).2
    have H := congrArg (fun t : ℕ => (t : ℤ)) h
    change ((primitiveArgument s n).toNat : ℤ) = ((primitiveArgument s k).toNat : ℤ) at H
    have hn'' : 0 ≤ primitiveArgument s n := by dsimp [a] at hn'; omega
    have hk'' : 0 ≤ primitiveArgument s k := by dsimp [a] at hk'; omega
    rw [Int.toNat_of_nonneg hn'', Int.toNat_of_nonneg hk''] at H
    change (s.den : ℤ) * (n : ℤ) + s.num = (s.den : ℤ) * (k : ℤ) + s.num at H
    exact_mod_cast mul_left_cancel₀ (by exact_mod_cast s.den_ne_zero) (add_right_cancel H)
  · intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    exact primitiveArgument_enlargement s (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2
  · intros
    exact le_rfl
  · intro k _ _
    exact hf k

private theorem nonpositive_primitive_count (s : ℚ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, if (primitiveArgument s n).toNat = 0 then (1 : ℝ) else 0) ≤
      (s.num.natAbs : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc : ((Finset.Icc 1 N).filter
      (fun n : ℕ => (primitiveArgument s n).toNat = 0)).card ≤ (Finset.Icc 1 s.num.natAbs).card := by
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hn, hzero⟩ := Finset.mem_filter.mp hn
    have hnonpos : primitiveArgument s n ≤ 0 := by omega
    change (s.den : ℤ) * (n : ℤ) + s.num ≤ 0 at hnonpos
    have hden : (1 : ℤ) ≤ (s.den : ℤ) := by exact_mod_cast s.den_pos
    have hmul : (n : ℤ) ≤ (s.den : ℤ) * (n : ℤ) :=
      le_mul_of_one_le_left (by positivity) hden
    have hnum : -s.num ≤ (s.num.natAbs : ℤ) := by
      simpa using (Int.le_natAbs (a := -s.num))
    have H : (n : ℤ) ≤ (s.num.natAbs : ℤ) := by linarith
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, by exact_mod_cast H⟩
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact_mod_cast hc

private theorem norm_prod_circle_sub_le {ι : Type*} (S : Finset ι) (f g : ι → Circle) :
    ‖((∏ s ∈ S, f s : Circle) : ℂ) - ((∏ s ∈ S, g s : Circle) : ℂ)‖ ≤
      ∑ s ∈ S, ‖(f s : ℂ) - (g s : ℂ)‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha, Circle.coe_mul]
    let F : Circle := ∏ s ∈ S, f s
    let G : Circle := ∏ s ∈ S, g s
    change ‖(f a : ℂ) * F - (g a : ℂ) * G‖ ≤ _
    rw [show (f a : ℂ) * F - (g a : ℂ) * G =
        ((f a : ℂ) - (g a : ℂ)) * F + (g a : ℂ) * ((F : ℂ) - G) by ring]
    exact (norm_add_le _ _).trans (by simpa only [norm_mul, Circle.norm_coe, mul_one, one_mul]
      using (add_le_add_right ih (‖(f a : ℂ) - (g a : ℂ)‖)))

open Classical in
private theorem signedFourierSiteMean (θ : ℝ) (q : ℕ) (s : ℚ) (hq : 0 < q)
    (hs : s.den ∣ q) (e : Bool) (v w : ℝ) :
    Tendsto (fun N : ℕ => CoreSpec.prefixAverage N (fun n =>
      ‖(signedCountTest θ N e v w (primitiveArgument s n).toNat : ℂ) -
        ((gridPhase q s N e v * signedCountTwist θ N e v w
          ((q : ℤ) * n + gridSite q s).toNat : Circle) : ℂ)‖)) atTop (𝓝 0) := by
  let A := s.den + s.num.natAbs
  let k : ℕ → ℕ := fun n => (primitiveArgument s n).toNat
  let D : ℕ → ℝ := fun n => ((bigOmega n - omega n : ℕ) : ℝ)
  let R : ℕ → ℕ → ℝ := fun N n => if repeatedBandPrime θ N n then 1 else 0
  let rep : ℕ → ℝ := fun N => (∑ n ∈ Finset.Icc 1 (A * N), R N n) / (N : ℝ)
  obtain ⟨C, hC⟩ := excessMeanBound A
  have hm : 0 < q / s.den := Nat.div_pos (Nat.le_of_dvd hq hs) s.den_pos
  have hgeom := (gridGeometry q {s} ⟨hq, by simpa using hs⟩).2 s (Finset.mem_singleton_self s)
  have hrep : Tendsto rep atTop (𝓝 0) := repeatedBandRare θ A
  have hroot := Real.tendsto_sqrt_atTop.comp B_tendsto
  let majorant : ℕ → ℝ := fun N =>
    2 * (s.num.natAbs : ℝ) / N + 2 * rep N + |v| * C / Real.sqrt (countPrimeReciprocalSum N)
  have hmajorant : Tendsto majorant atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := 2 * (s.num.natAbs : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 := (tendsto_const_nhds (x := (2 : ℝ))).mul hrep
    have h3 := (tendsto_const_nhds (x := |v| * C)).div_atTop hroot
    simpa [majorant] using (h1.add h2).add h3
  refine squeeze_zero' (g := majorant) ?_ ?_ hmajorant
  · exact Eventually.of_forall fun N => div_nonneg
      (Finset.sum_nonneg (fun n _ => norm_nonneg _)) (Nat.cast_nonneg N)
  filter_upwards [((fixedMultiplierCounts (q / s.den) hm).2 θ), eventually_ge_atTop (1 : ℕ)]
    with N hband hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpoint (n : ℕ) :
      ‖(signedCountTest θ N e v w (k n) : ℂ) -
        ((gridPhase q s N e v * signedCountTwist θ N e v w
          ((q : ℤ) * n + gridSite q s).toNat : Circle) : ℂ)‖ ≤
      2 * (if k n = 0 then 1 else 0) + 2 * R N (k n) +
        |v| * D (k n) / Real.sqrt (countPrimeReciprocalSum N) := by
    have hD : 0 ≤ |v| * D (k n) / Real.sqrt (countPrimeReciprocalSum N) := by
      dsimp [D]
      positivity
    have hR : 0 ≤ R N (k n) := by dsimp [R]; split <;> norm_num
    by_cases hk : k n = 0
    · exact (norm_circle_sub_le_two _ _).trans (by rw [ite_eq_left hk]; linarith)
    by_cases hr : repeatedBandPrime θ N (k n)
    · exact (norm_circle_sub_le_two _ _).trans (by simp only [R, ite_eq_left hr, ite_eq_right hk]; linarith)
    have hk' := Nat.pos_of_ne_zero hk
    have hnat : ((q : ℤ) * n + gridSite q s).toNat = (q / s.den) * k n := by
      have hnonneg : 0 ≤ primitiveArgument s n := by dsimp [k] at hk'; omega
      rw [hgeom n, Int.toNat_mul (Int.natCast_nonneg _) hnonneg, Int.toNat_natCast]
    have hcount := bandMultiplicity_eq_count hk' hr
    rw [hnat, gridPhase_at_mul θ N q s e v w (k n) hm hk' (hband (k n) hk').1]
    simp only [signedCountTest, SignedTwistsSpec.signedCountTest, Circle.coe_mul]
    rw [← mul_sub, norm_mul, Circle.norm_coe, one_mul]
    refine (circle_exp_lipschitz _ _).trans ?_
    have hcenter : CountRowsSpec.centeredOmega N (k n) =
        ((omega (k n) : ℝ) - countPrimeReciprocalSum N) /
          Real.sqrt (countPrimeReciprocalSum N) := by simp [CountRowsSpec.centeredOmega, hk]
    rw [hcenter, hcount]
    change |v * (((omega (k n) : ℝ) - _) / _) + w * poissonPrimeCount θ N (k n) -
        (v * (((bigOmega (k n) : ℝ) - _) ) / _ + w * poissonPrimeCount θ N (k n))| ≤ _
    have habs : |(omega (k n) : ℝ) - bigOmega (k n)| = D (k n) := by
      have h := omega_le_bigOmega (k n)
      rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
      dsimp [D]
      rw [Nat.cast_sub h]
      ring
    rw [show v * (((omega (k n) : ℝ) - countPrimeReciprocalSum N) /
          Real.sqrt (countPrimeReciprocalSum N)) + w * poissonPrimeCount θ N (k n) -
        (v * ((bigOmega (k n) : ℝ) - countPrimeReciprocalSum N) /
          Real.sqrt (countPrimeReciprocalSum N) + w * poissonPrimeCount θ N (k n)) =
        v * ((omega (k n) : ℝ) - bigOmega (k n)) / Real.sqrt (countPrimeReciprocalSum N) by ring,
      abs_div, abs_mul, habs, abs_of_nonneg (Real.sqrt_nonneg _)]
    simp [R, hk, hr]
  have hD0 : D 0 = 0 := by simp [D, bigOmega, omega, CountingFunctionsSpec.bigOmega,
    CountingFunctionsSpec.omega]
  have hR0 : R N 0 = 0 := by simp [R, repeatedBandPrime, SignedTwistsSpec.repeatedBandPrime]
  have hDs := primitive_sum_le s N D hD0 (fun _ => Nat.cast_nonneg _)
  have hRs := primitive_sum_le s N (R N) hR0 (fun k => by dsimp [R]; split <;> norm_num)
  have hz := nonpositive_primitive_count s N
  unfold CoreSpec.prefixAverage
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun n _ => hpoint n)) hN'.le).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    add_div, majorant, rep]
  have hsumD : (∑ n ∈ Finset.Icc 1 N, D (k n)) / (N : ℝ) ≤ C :=
    (div_le_div_of_nonneg_right hDs hN'.le).trans (hC N)
  have hsumR : (2 * ∑ n ∈ Finset.Icc 1 N, R N (k n)) / (N : ℝ) ≤ 2 * rep N := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hRs hN'.le) (by norm_num)
  have hsumZ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz
    (by norm_num : (0 : ℝ) ≤ 2)) hN'.le
  have hG : (|v| * (∑ n ∈ Finset.Icc 1 N, D (k n))) /
      Real.sqrt (countPrimeReciprocalSum N) / (N : ℝ) ≤
      |v| * C / Real.sqrt (countPrimeReciprocalSum N) := by
    rw [div_right_comm, mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsumD (abs_nonneg v))
      (Real.sqrt_nonneg _)
  exact add_le_add (add_le_add hsumZ hsumR) hG

theorem signedFourierReduction : signedFourierReductionStatement := by
  classical
  intro θ hθ S q hq e v w
  let f (N n : ℕ) (s : ℚ) : Circle := signedCountTest θ N (e s) (v s) (w s)
    (primitiveArgument s n).toNat
  let g (N n : ℕ) (s : ℚ) : Circle := gridPhase q s N (e s) (v s) *
    signedCountTwist θ N (e s) (v s) (w s) ((q : ℤ) * n + gridSite q s).toNat
  let E (s : ℚ) (N : ℕ) := CoreSpec.prefixAverage N (fun n =>
    ‖(f N n s : ℂ) - (g N n s : ℂ)‖)
  let M (N : ℕ) := ∑ s ∈ S, E s N
  have ht : Tendsto M atTop (𝓝 0) := by
    have H : ∀ s ∈ S, Tendsto (E s) atTop (𝓝 (0 : ℝ)) := fun s hs =>
      signedFourierSiteMean θ q s hq.1 (hq.2 s hs) (e s) (v s) (w s)
    simpa [M] using tendsto_finsetSum S H
  refine squeeze_zero' (g := M) ?_ ?_ ht
  · exact Eventually.of_forall fun N => div_nonneg
      (Finset.sum_nonneg (fun n _ => norm_nonneg _)) (Nat.cast_nonneg N)
  · apply Eventually.of_forall
    intro N
    change CoreSpec.prefixAverage N (fun n =>
      ‖((∏ s ∈ S, f N n s : Circle) : ℂ) - ((∏ s ∈ S, g N n s : Circle) : ℂ)‖) ≤ M N
    unfold M E CoreSpec.prefixAverage
    rw [← Finset.sum_div, Finset.sum_comm]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    exact Finset.sum_le_sum fun n _ => norm_prod_circle_sub_le S (f N n) (g N n)

end
end ArithmeticShiftLaws
