import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.Thresholds
import MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.CountTightness
import MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.Lists
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Portmanteau
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.JointCounts
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology symmDiff

namespace ShiftLimits.Counts.Thresholds

open ThresholdsSpec CountTightnessSpec

private theorem mem_intervalPrimes {p : ℕ} {x y : ℝ} :
    p ∈ intervalPrimes x y ↔ p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  simp only [intervalPrimes, MarksSpec.primesUpTo, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]
  constructor
  · tauto
  · rintro ⟨hp, hxp, hpy⟩
    exact ⟨⟨Nat.le_floor hpy, hp⟩, hxp, hpy⟩

private theorem interval_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, 3 ≤ x → x ≤ y →
      |MarksSpec.reciprocalPrimeMass (intervalPrimes x y) -
        Real.log (Real.log y / Real.log x)| ≤ C / Real.log x := by
  obtain ⟨C, hC, h⟩ := OrdinaryV89.PrimeCounts.reciprocalPrimeInterval
  refine ⟨C, hC, fun x y hx hxy => ?_⟩
  have hsets : LocalUniformity.primesUpTo y \ LocalUniformity.primesUpTo x =
      intervalPrimes x y := by
    ext p
    rw [mem_intervalPrimes]
    simp only [LocalUniformity.primesUpTo, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_Icc]
    rw [Nat.le_floor_iff (by linarith : 0 ≤ x),
      Nat.le_floor_iff (by linarith : 0 ≤ y)]
    by_cases hp : p.Prime
    · simp [hp, hp.one_lt.le, not_le, and_comm]
    · simp [hp]
  simpa only [hsets, MarksSpec.reciprocalPrimeMass, one_div] using h x y hx hxy

private theorem interval_mass_limit {x y : ℕ → ℝ} {c : ℝ}
    (hx : Tendsto x atTop atTop) (hxy : ∀ᶠ j in atTop, x j ≤ y j)
    (h : Tendsto (fun j => Real.log (Real.log (y j) / Real.log (x j))) atTop (𝓝 c)) :
    Tendsto (fun j => MarksSpec.reciprocalPrimeMass (intervalPrimes (x j) (y j))) atTop (𝓝 c) := by
  obtain ⟨C, _, hb⟩ := interval_estimate
  apply (tendsto_iff_of_dist (f₂ := fun j => Real.log (Real.log (y j) / Real.log (x j))) ?_).2 h
  apply squeeze_zero' (g := fun j => C / Real.log (x j)) (Eventually.of_forall fun _ => dist_nonneg)
  · filter_upwards [hx.eventually_ge_atTop 3, hxy] with j hj hj'
    simpa only [Real.dist_eq] using hb (x j) (y j) hj hj'
  · simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply, Function.comp_apply] using
      ((Real.tendsto_log_atTop.comp hx).inv_tendsto_atTop.const_mul C)

private theorem floor_error {N p : ℕ} (hN : 0 < N) (hp : 0 < p) :
    0 ≤ (1 : ℝ) / p - (N / p : ℕ) / (N : ℝ) ∧
    (1 : ℝ) / p - (N / p : ℕ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have h₁ : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := Nat.cast_div_le
  have h₂ : (N : ℝ) / p ≤ ((N / p : ℕ) : ℝ) + 1 := by
    apply (div_le_iff₀ hp').2
    exact_mod_cast (show N ≤ (N / p + 1) * p by
      rw [mul_comm]
      exact (Nat.lt_mul_div_succ N hp).le)
  have heq : (1 : ℝ) / p = ((N : ℝ) / p) / N := by field_simp
  rw [heq, ← sub_div]
  exact ⟨div_nonneg (sub_nonneg.2 h₁) hN'.le,
    div_le_div_of_nonneg_right (sub_le_iff_le_add.2 (by linarith)) hN'.le⟩

/-- The aggregate floor error is at most the number of eligible primes divided by the cutoff. -/
private theorem floor_mass_limit {N : ℕ → ℕ} {B : ℕ → Finset ℕ} {m : ℝ}
    (hN : Tendsto N atTop atTop) (hB : ∀ j p, p ∈ B j → p.Prime ∧ p ≤ N j)
    (hm : Tendsto (fun j => MarksSpec.reciprocalPrimeMass (B j)) atTop (𝓝 m)) :
    Tendsto (fun j => ∑ p ∈ B j, (N j / p : ℕ) / (N j : ℝ)) atTop (𝓝 m) := by
  obtain ⟨C, _, hC⟩ := OrdinaryV89.PrimeCounts.piBound
  have hN' : Tendsto (fun j => (N j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  apply (tendsto_iff_of_dist (f₂ := fun j => MarksSpec.reciprocalPrimeMass (B j)) ?_).2 hm
  apply squeeze_zero' (g := fun j => C / Real.log (N j)) (Eventually.of_forall fun _ => dist_nonneg)
  · filter_upwards [hN.eventually_ge_atTop 2] with j hj
    let e : ℕ → ℝ := fun p => 1 / (p : ℝ) - (N j / p : ℕ) / (N j : ℝ)
    have he (p) (hp : p ∈ B j) := floor_error (by omega : 0 < N j) (hB j p hp).1.pos
    have hcard : (B j).card ≤ Nat.primeCounting (N j) := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact Finset.card_le_card fun p hp => Nat.mem_primesLE.mpr ⟨(hB j p hp).2, (hB j p hp).1⟩
    have hn : 0 < (N j : ℝ) := by exact_mod_cast (show 0 < N j by omega)
    have hc' := hC (N j) (by exact_mod_cast hj)
    rw [Nat.floor_natCast] at hc'
    rw [Real.dist_eq, abs_sub_comm, MarksSpec.reciprocalPrimeMass, ← Finset.sum_sub_distrib,
      abs_of_nonneg (Finset.sum_nonneg fun p hp => (he p hp).1)]
    calc
      ∑ p ∈ B j, e p ≤ ∑ _ ∈ B j, 1 / (N j : ℝ) :=
        Finset.sum_le_sum fun p hp => (he p hp).2
      _ = ((B j).card : ℝ) / (N j : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ C / Real.log (N j) := by
        apply (div_le_iff₀ hn).2
        have hc'' : ((B j).card : ℝ) ≤ (Nat.primeCounting (N j) : ℝ) := by exact_mod_cast hcard
        convert hc''.trans hc' using 1
        ring
  · simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply, Function.comp_apply] using
      ((Real.tendsto_log_atTop.comp hN').inv_tendsto_atTop.const_mul C)

theorem powerBin_conditional : powerBinStatement := by
  intro u v hu huv hv
  have hu' : 0 < u := by linarith
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ u) atTop atTop :=
    (tendsto_rpow_atTop hu').comp tendsto_natCast_atTop_atTop
  have hmass : Tendsto (fun N : ℕ => MarksSpec.reciprocalPrimeMass
      (intervalPrimes ((N : ℝ) ^ u) ((N : ℝ) ^ v))) atTop (𝓝 (Real.log (v / u))) := by
    apply interval_mass_limit hpow
    · filter_upwards [eventually_ge_atTop 1] with N hN
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) huv
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hN' : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
      rw [Real.log_rpow (zero_lt_one.trans hN'), Real.log_rpow (zero_lt_one.trans hN'),
        mul_div_mul_right _ _ (Real.log_pos hN').ne']
  refine ⟨hmass, floor_mass_limit tendsto_id ?_ hmass⟩
  intro N p hp
  obtain ⟨hp, _, hpy⟩ := mem_intervalPrimes.mp hp
  have hN : 1 ≤ N := by
    by_contra! h
    have hzero : N = 0 := by omega
    have hv' : 0 < v := by linarith
    simp [hzero, Real.zero_rpow hv'.ne'] at hpy
    exact hp.ne_zero hpy
  refine ⟨hp, ?_⟩
  have hn : ((N : ℝ) ^ v) ≤ (N : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN : (1 : ℝ) ≤ N) hv
  exact_mod_cast hpy.trans hn

theorem scaledPowerBin_conditional : scaledPowerBinStatement := by
  intro u δ hu _ hδ hδ₁
  have hu' : 0 < u := by linarith
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hx : Tendsto (fun N : ℕ => (δ * N : ℝ) ^ u) atTop atTop :=
    (tendsto_rpow_atTop hu').comp (hN.const_mul_atTop hδ)
  apply interval_mass_limit hx
  · exact Eventually.of_forall fun N =>
      Real.rpow_le_rpow (by positivity)
        (mul_le_of_le_one_left (by positivity) hδ₁) hu'.le
  · have hz := (Real.tendsto_log_atTop.comp hN).inv_tendsto_atTop.const_mul (Real.log δ)
    have hlim : Tendsto (fun N : ℕ => (1 + Real.log δ * (Real.log (N : ℝ))⁻¹)⁻¹)
        atTop (𝓝 1) := by simpa using (tendsto_const_nhds.add hz).inv₀ (show (1 : ℝ) + Real.log δ * 0 ≠ 0 by simp)
    refine ((Real.continuousAt_log one_ne_zero).tendsto.comp hlim).congr' ?_ |>.trans_eq (by simp)
    filter_upwards [eventually_ge_atTop 2] with N hNj
    have hN' : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    have hpos := zero_lt_one.trans hN'
    simp only [Function.comp_apply, Real.log_rpow hpos, Real.log_rpow (mul_pos hδ hpos),
      Real.log_mul hδ.ne' hpos.ne']
    congr 1
    rw [mul_div_mul_left _ _ hu'.ne', inv_eq_one_div]
    field_simp [ne_of_gt (Real.log_pos hN')]
    ring

open private ShiftLimits.prefixMean_sum ShiftLimits.prefixMean_indicator_dvd
  ShiftLimits.countLaw_apply from MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.CountTightness

open MarksSpec (PrimeCountVector countVector primeCount largestPrimeFactor)

private theorem unique_large_divisor {N n p q : ℕ} (hn : 0 < n) (hnN : n ≤ N)
    (hp : p.Prime) (hq : q.Prime) (hpN : (N : ℝ) ^ (1 / 2 : ℝ) < p)
    (hqN : (N : ℝ) ^ (1 / 2 : ℝ) < q) (hpn : p ∣ n) (hqn : q ∣ n) :
    p = q := by
  by_contra hne
  have hd := (Nat.coprime_primes hp hq).2 hne
  have hmul : p * q ≤ N := (Nat.le_of_dvd hn (hd.mul_dvd_of_dvd_of_dvd hpn hqn)).trans hnN
  have hmul' : (p : ℝ) * q ≤ N := by exact_mod_cast hmul
  rw [← Real.sqrt_eq_rpow] at hpN hqN
  have hlt := mul_lt_mul'' hpN hqN (Real.sqrt_nonneg (N : ℝ)) (Real.sqrt_nonneg (N : ℝ))
  rw [Real.mul_self_sqrt (by positivity)] at hlt
  exact hlt.not_ge hmul'

private theorem large_count_shape {N : ℕ+} {r : ℕ} {B : Fin r → Finset ℕ}
    (hdis : Pairwise (fun a b => Disjoint (B a) (B b)))
    (hB : ∀ a, B a ⊆ intervalPrimes ((N : ℝ) ^ (1 / 2 : ℝ)) N)
    {n : ℕ} (hn : n ∈ Set.Icc 1 (N : ℕ)) :
    countVector B n = 0 ∨ ∃ a, countVector B n = unitCount a := by
  classical
  by_cases h : ∃ a p, p ∈ B a ∧ p ∣ n
  · obtain ⟨a, p, hp, hpn⟩ := h
    refine Or.inr ⟨a, ?_⟩
    funext b
    change primeCount (B b) n = if b = a then 1 else 0
    obtain ⟨hp', hpN, _⟩ := mem_intervalPrimes.mp (hB a hp)
    have heq (q) (hq : q ∈ B b) (hqn : q ∣ n) : q = p := by
      obtain ⟨hq', hqN, _⟩ := mem_intervalPrimes.mp (hB b hq)
      exact unique_large_divisor hn.1 hn.2 hq' hp' hqN hpN hqn hpn
    split_ifs with hb
    · subst b
      change (∑ q ∈ B a, if q ∣ n then 1 else 0) = 1
      rw [Finset.sum_eq_single_of_mem p hp (fun q hq hqp => ite_eq_right (fun hqn => hqp (heq q hq hqn)))]
      simp [hpn]
    · apply Finset.sum_eq_zero
      intro q hq
      apply ite_eq_right
      intro hqn
      have hpb : p ∈ B b := heq q hq hqn ▸ hq
      exact Finset.disjoint_left.mp (hdis hb) hpb hp
  · left
    funext a
    change primeCount (B a) n = 0
    apply Finset.sum_eq_zero
    intro p hp
    exact ite_eq_right fun hpn => h ⟨a, p, hp, hpn⟩

private theorem unitCount_injective (r : ℕ) : Function.Injective (@unitCount r) := by
  intro a b h
  simpa [unitCount] using congrFun h a

private theorem unitCount_ne_zero {r : ℕ} (a : Fin r) : unitCount a ≠ 0 := by
  intro h
  have he := congrFun h a
  simp [unitCount] at he

private theorem count_unit_indicator {r : ℕ} {x : PrimeCountVector r}
    (hx : x = 0 ∨ ∃ a, x = unitCount a) (a : Fin r) :
    (if x = unitCount a then (1 : ℝ) else 0) = (x a : ℝ) := by
  rcases hx with rfl | ⟨b, rfl⟩
  · simp [Ne.symm (unitCount_ne_zero a)]
  · by_cases hab : a = b
    · subst b
      simp [unitCount]
    · have hba : unitCount b ≠ unitCount a := fun h => hab ((unitCount_injective r h).symm)
      simp [hba, hab, unitCount]

private theorem count_zero_indicator {r : ℕ} {x : PrimeCountVector r}
    (hx : x = 0 ∨ ∃ a, x = unitCount a) :
    (if x = 0 then (1 : ℝ) else 0) = 1 - ∑ a, (x a : ℝ) := by
  rcases hx with rfl | ⟨a, rfl⟩
  · simp
  · simp [unitCount_ne_zero a, unitCount]

private theorem mean_count {r : ℕ} (N : ℕ+) (B : Fin r → Finset ℕ) (a : Fin r) :
    prefixMean N (fun n => (countVector B n a : ℝ)) =
      ∑ p ∈ B a, ((N : ℕ) / p : ℕ) / (N : ℝ) := by
  simp only [MarksSpec.countVector, MarksSpec.primeCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [ShiftLimits.prefixMean_sum]
  exact Finset.sum_congr rfl fun p _ => ShiftLimits.prefixMean_indicator_dvd N p

private theorem prefixMean_congr (N : ℕ+) {f g : ℕ → ℝ}
    (h : ∀ n ∈ Set.Icc 1 (N : ℕ), f n = g n) : prefixMean N f = prefixMean N g := by
  unfold prefixMean
  rw [Finset.sum_congr rfl (fun n hn => h n (Finset.mem_Icc.mp hn))]

private theorem mean_zero_count {r : ℕ} (N : ℕ+) (B : Fin r → Finset ℕ)
    (hshape : ∀ n ∈ Set.Icc 1 (N : ℕ), countVector B n = 0 ∨ ∃ a, countVector B n = unitCount a) :
    prefixMean N (fun n => if countVector B n = 0 then 1 else 0) =
      1 - ∑ a, ∑ p ∈ B a, ((N : ℕ) / p : ℕ) / (N : ℝ) := by
  classical
  refine (prefixMean_congr N (fun n hn => count_zero_indicator (hshape n hn))).trans ?_
  simp_rw [← mean_count N B]
  have hsum := ShiftLimits.prefixMean_sum N (Finset.univ : Finset (Fin r))
    (fun a n => (countVector B n a : ℝ))
  rw [← hsum]
  unfold prefixMean
  rw [Finset.sum_sub_distrib, sub_div]
  congr 1
  simp [Nat.card_Icc, (show (N : ℝ) ≠ 0 by positivity)]

theorem finiteLargeCounts_conditional : finiteLargeCountsStatement := by
  classical
  intro N r B hdis hB
  have hshape := fun n hn => large_count_shape hdis hB (n := n) hn
  refine ⟨hshape, ?_, ?_⟩
  · intro a
    rw [ShiftLimits.countLaw_apply]
    congr 1
    rw [← mean_count N B a]
    exact prefixMean_congr N fun n hn => count_unit_indicator (hshape n hn) a
  · rw [ShiftLimits.countLaw_apply]
    exact congrArg ENNReal.ofReal (mean_zero_count N B hshape)

private theorem largestPrimeFactor_le_iff {n : ℕ} {x : ℝ} (hx : 1 ≤ x) :
    (largestPrimeFactor n : ℝ) ≤ x ↔ ∀ p ∈ n.primeFactors, (p : ℝ) ≤ x := by
  simp only [MarksSpec.largestPrimeFactor, Nat.cast_max, Nat.cast_one, max_le_iff, hx, true_and]
  constructor
  · intro h p hp
    exact le_trans (by exact_mod_cast (Finset.le_sup (f := id) hp)) h
  · intro h
    have hb : 0 ≤ x := by linarith
    have hs : n.primeFactors.sup id ≤ ⌊x⌋₊ :=
      Finset.sup_le fun p hp => Nat.le_floor (h p hp)
    exact (Nat.cast_le.mpr hs).trans (Nat.floor_le hb)

private theorem ranked_threshold_iff (n : ℕ) (u : ℝ) (hn : 1 ≤ n) (hu : 1 / 2 ≤ u) :
    (largestPrimeFactor n : ℝ) ≤ (n : ℝ) ^ u ↔ ListsSpec.primeFactorLengths n 0 ≤ u := by
  rcases eq_or_lt_of_le hn with rfl | hn'
  · have hu0 : 0 ≤ u := by linarith
    simp [ShiftLimits.primeFactorLengths_one, hu0]
  let a : ℕ → ℝ := fun i =>
    (n.primeFactorsList[i]?.map (fun p => Real.log (p : ℝ) / Real.log (n : ℝ))).getD 0
  have hnR : 1 < (n : ℝ) := by exact_mod_cast hn'
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnR
  have ha0 (i : ℕ) : 0 ≤ a i := by
    unfold a
    rcases he : n.primeFactorsList[i]? with _ | p
    · simp
    · have hp := Nat.prime_of_mem_primeFactorsList (List.mem_of_getElem? he)
      have hpR : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
      exact div_nonneg (Real.log_nonneg hpR) hlog.le
  have ha : Memℓp a 1 := by
    apply memℓp_gen
    simp only [ENNReal.toReal_one, Real.rpow_one]
    refine summable_of_ne_finset_zero (s := Finset.range n.primeFactorsList.length) ?_
    intro i hi
    have hi' : n.primeFactorsList.length ≤ i := by simpa using hi
    simp [a, List.getElem?_eq_none hi']
  have hr := ShiftLimits.rankedLengths_apply ha ha0 0
  change ListsSpec.primeFactorLengths n 0 = ListsSpec.rankedLength a 0 at hr
  rw [hr, largestPrimeFactor_le_iff (Real.one_le_rpow hnR.le (by linarith))]
  have hrank : ListsSpec.rankedLength a 0 ≤ u ↔ ∀ i, a i ≤ u := by
    rw [← not_lt, ShiftLimits.lt_rankedLength_iff ha (by linarith) 0]
    constructor
    · intro h i
      apply le_of_not_gt
      intro hi
      apply h
      exact ⟨⟨fun _ => i, fun i j _ => Fin.ext (by omega : i.val = j.val)⟩, fun _ => hi⟩
    · intro h he
      obtain ⟨e, he⟩ := he
      exact (he 0).not_ge (h (e 0))
  rw [hrank]
  have htest (p : ℕ) (hp : p ∈ n.primeFactorsList) :
      (p : ℝ) ≤ (n : ℝ) ^ u ↔ Real.log (p : ℝ) / Real.log (n : ℝ) ≤ u := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_mem_primeFactorsList hp
    rw [div_le_iff₀ hlog, ← Real.log_rpow (zero_lt_one.trans hnR),
      Real.log_le_log_iff hp0 (Real.rpow_pos_of_pos (zero_lt_one.trans hnR) _)]
  constructor
  · intro h i
    unfold a
    rcases he : n.primeFactorsList[i]? with _ | p
    · change (0 : ℝ) ≤ u
      linarith
    · have hp := List.mem_of_getElem? he
      exact (htest p hp).mp (h p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp))
  · intro h p hp
    have hp' := Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp'
    apply (htest p hp').mpr
    simpa [a, hi] using h i

open MarksSpec (CountData MarkData MarkVector)

private def reindexCounts {N : ℕ → ℕ+} {r : ℕ} (C : CountData N r)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : CountData (N ∘ φ) r where
  threshold := C.threshold ∘ φ
  bins := C.bins ∘ φ
  cutoff_tendsto := C.cutoff_tendsto.comp hφ.tendsto_atTop
  threshold_tendsto := C.threshold_tendsto.comp hφ.tendsto_atTop
  disjoint_bins j := C.disjoint_bins (φ j)
  prime_mem j := C.prime_mem (φ j)
  mass_bounded := C.mass_bounded.imp fun _ h j => h (φ j)

private def reindexMarks {N : ℕ → ℕ+} {d : ℕ} (M : MarkData N d)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : MarkData (N ∘ φ) d where
  marks := M.marks ∘ φ
  covariance := M.covariance
  cutoff_tendsto := M.cutoff_tendsto.comp hφ.tendsto_atTop
  max_norm_tendsto := M.max_norm_tendsto.comp hφ.tendsto_atTop
  second_moment_tendsto i k := (M.second_moment_tendsto i k).comp hφ.tendsto_atTop

private theorem tendsto_of_subsubsequence {X : Type*} [TopologicalSpace X]
    {f : ℕ → X} {x : X}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (f ∘ φ ∘ ψ) atTop (𝓝 x)) :
    Tendsto f atTop (𝓝 x) := by
  by_contra hn
  simp only [tendsto_def, not_forall] at hn
  obtain ⟨s, hs, hn⟩ := hn
  have hf : ∃ᶠ j in atTop, f j ∉ s := by
    change ¬ (∀ᶠ j in atTop, ¬ f j ∉ s)
    simpa only [not_not] using (show ¬ (∀ᶠ j in atTop, f j ∈ s) from hn)
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hf
  obtain ⟨ψ, _, hlim⟩ := h φ hφ
  have hfalse : ∀ᶠ _ : ℕ in atTop, False :=
    (hlim.eventually hs).mono fun j hj => hbad (ψ j) hj
  exact Eventually.exists hfalse |>.elim fun _ h => h

private theorem clopen_mass_limit {r : ℕ} {μ : ℕ → ProbabilityMeasure (PrimeCountVector r)}
    {ρ : ProbabilityMeasure (PrimeCountVector r)} (h : Tendsto μ atTop (𝓝 ρ))
    (s : Set (PrimeCountVector r)) :
    Tendsto (fun j => (μ j : Measure _) s) atTop (𝓝 ((ρ : Measure _) s)) := by
  have hs : IsClopen s := ⟨isClosed_discrete _, isOpen_discrete _⟩
  exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h (by rw [hs.frontier_eq, measure_empty])

private theorem countLaw_supported {N : ℕ+} {r : ℕ} {B : Fin r → Finset ℕ}
    (h : ∀ n ∈ Set.Icc 1 (N : ℕ), countVector B n = 0 ∨ ∃ a, countVector B n = unitCount a) :
    (countLaw N B : Measure (PrimeCountVector r)) {x | x = 0 ∨ ∃ a, x = unitCount a} = 1 := by
  classical
  rw [ShiftLimits.countLaw_apply]
  have he : prefixMean N (fun _ => 1) = 1 := by
    simp [prefixMean, Nat.card_Icc, (show (N : ℝ) ≠ 0 by positivity)]
  rw [← ENNReal.ofReal_one]
  congr 1
  refine (prefixMean_congr N (g := fun _ => 1) ?_).trans he
  intro n hn
  exact ite_eq_left (h n hn)

private theorem largeCountProcessForData
    (convergence : JointCountsSpec.convergenceStatement)
    (subsequence : JointCountsSpec.subsequenceStatement)
    {N : ℕ → ℕ+} {r d : ℕ} (C : CountData N r) (M : MarkData N d)
    (outside : ℕ → ℤ → PrimeCountVector r × MarkVector d) (m : Fin r → ℝ)
    (hB : ∀ j a, C.bins j a ⊆ intervalPrimes ((N j : ℝ) ^ (1 / 2 : ℝ)) (N j))
    (hm : ∀ a, Tendsto (fun j => MarksSpec.reciprocalPrimeMass (C.bins j a)) atTop (𝓝 (m a))) :
    largeCountsLimit C.bins M outside m := by
  classical
  let μ := fun j => countLaw (N j) (C.bins j)
  let S : Set (PrimeCountVector r) := {x | x = 0 ∨ ∃ a, x = unitCount a}
  have hf j := finiteLargeCounts_conditional (N j) (C.bins j) (C.disjoint_bins j) (hB j)
  have hlim a := floor_mass_limit C.cutoff_tendsto
      (B := fun j => C.bins j a) (fun j p hp =>
        ⟨(C.prime_mem j a p hp).1, (C.prime_mem j a p hp).2.2⟩) (hm a)
  have hunit a : Tendsto (fun j => (μ j : Measure _) {unitCount a}) atTop
      (𝓝 (ENNReal.ofReal (m a))) :=
    (ENNReal.tendsto_ofReal (hlim a)).congr fun j => (hf j).2.1 a |>.symm
  have hzero : Tendsto (fun j => (μ j : Measure (PrimeCountVector r)) {0}) atTop
      (𝓝 (ENNReal.ofReal (1 - ∑ a, m a))) := by
    have hz : Tendsto (fun j => 1 - ∑ a, ∑ p ∈ C.bins j a,
        ((N j : ℕ) / p : ℕ) / (N j : ℝ)) atTop (𝓝 (1 - ∑ a, m a)) :=
      tendsto_const_nhds.sub (tendsto_finsetSum _ fun a _ => hlim a)
    exact (ENNReal.tendsto_ofReal hz).congr fun j => (hf j).2.2.symm
  have hsupp j : (μ j : Measure _) S = 1 := countLaw_supported (hf j).1
  have hlaws {φ : ℕ → ℕ} (hφ : StrictMono φ) {ρ : ProbabilityMeasure (PrimeCountVector r)}
      (hρ : Tendsto (μ ∘ φ) atTop (𝓝 ρ)) :
      (∀ a, (ρ : Measure _) {unitCount a} = ENNReal.ofReal (m a)) ∧
      (ρ : Measure (PrimeCountVector r)) {0} = ENNReal.ofReal (1 - ∑ a, m a) ∧
      (ρ : Measure _) S = 1 := by
    refine ⟨fun a => tendsto_nhds_unique (clopen_mass_limit hρ _) ((hunit a).comp hφ.tendsto_atTop),
      tendsto_nhds_unique (clopen_mass_limit hρ _) (hzero.comp hφ.tendsto_atTop), ?_⟩
    exact tendsto_nhds_unique (clopen_mass_limit hρ S)
      (tendsto_const_nhds.congr fun j => (hsupp (φ j)).symm)
  obtain ⟨φ, ρ, hφ, hρ, _⟩ := subsequence C M outside
  obtain ⟨hρunit, hρzero, hρsupp⟩ := hlaws hφ hρ
  have hae {ν : ProbabilityMeasure (PrimeCountVector r)} (hν : (ν : Measure _) S = 1) :
      ∀ᵐ x ∂(ν : Measure _), x ∈ S :=
    (ae_iff_prob_eq_one (μ := (ν : Measure (PrimeCountVector r))) (p := fun x => x ∈ S) .of_discrete).2 hν
  have hwhole : Tendsto μ atTop (𝓝 ρ) := by
    apply tendsto_of_subsubsequence
    intro φ' hφ'
    obtain ⟨ψ, ν, hψ, hν, _⟩ :=
      subsequence (reindexCounts C hφ') (reindexMarks M hφ') (outside ∘ φ')
    obtain ⟨hνunit, hνzero, hνsupp⟩ := hlaws (hφ'.comp hψ) hν
    have heq : ν = ρ := by
      apply ProbabilityMeasure.toMeasure_injective
      apply Measure.ext_of_singleton
      intro x
      by_cases hx : x ∈ S
      · rcases hx with rfl | ⟨a, rfl⟩
        · exact hνzero.trans hρzero.symm
        · exact (hνunit a).trans (hρunit a).symm
      · have he (w : ProbabilityMeasure (PrimeCountVector r)) (hw : (w : Measure _) S = 1) :
            (w : Measure _) {x} = 0 := by
          have hz : (w : Measure _) Sᶜ = 0 := (prob_compl_eq_zero_iff .of_discrete).2 hw
          exact measure_mono_null (by simpa using hx) hz
        rw [he ν hνsupp, he ρ hρsupp]
    exact ⟨ψ, hψ, heq ▸ hν⟩
  refine ⟨ρ, hρunit, hρzero, hρsupp, ?_, hwhole, convergence C M outside ρ hwhole⟩
  intro a b hab hma hmb
  have hsingle (i : Fin r) :
      (ρ : Measure _) {x : PrimeCountVector r | x i = 1} = ENNReal.ofReal (m i) := by
    rw [← hρunit]
    apply measure_congr
    filter_upwards [hae hρsupp] with x hx
    rcases hx with rfl | ⟨k, rfl⟩
    · simp [Ne.symm (unitCount_ne_zero i)]
    · by_cases hk : k = i
      · subst k
        simp [unitCount]
      · have he : unitCount k ≠ unitCount i := fun h => hk (unitCount_injective r h)
        simp [unitCount, Ne.symm hk, he]
  have hjoint : (ρ : Measure _) {x : PrimeCountVector r | x a = 1 ∧ x b = 1} = 0 := by
    rw [← measure_empty (μ := (ρ : Measure (PrimeCountVector r)))]
    apply measure_congr
    filter_upwards [hae hρsupp] with x hx
    rcases hx with rfl | ⟨i, rfl⟩
    · simp
    · simp [unitCount, show ¬(a = i ∧ b = i) from fun ⟨ha, hb⟩ => hab (ha.trans hb.symm)]
  rw [hjoint, hsingle a, hsingle b]
  exact (mul_ne_zero (by simp [hma]) (by simp [hmb])).symm

private theorem prefix_real (N : ℕ+) (s : Set ℕ) [DecidablePred (· ∈ s)] :
    (ProcessSpec.uniformPrefix N : Measure ℕ).real s =
      ((Finset.Icc 1 (N : ℕ)).filter (· ∈ s)).card / (N : ℝ) := by
  classical
  let I := Finset.Icc 1 (N : ℕ)
  let T := I.filter (· ∈ s)
  have hT : (T : Set ℕ) = (I : Set ℕ) ∩ s := by ext n; simp [T]
  have hI : I.card = (N : ℕ) := by simp [I, Nat.card_Icc]
  change (uniformOn (Set.Icc 1 (N : ℕ)) s).toReal = (T.card : ℝ) / (N : ℝ)
  rw [← Finset.coe_Icc, uniformOn, cond_apply I.measurableSet, ← hT,
    Measure.count_apply_finset, Measure.count_apply_finset, hI, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    div_eq_mul_inv, mul_comm]

private theorem prefix_real_eq_mean (N : ℕ+) (s : Set ℕ) [DecidablePred (· ∈ s)] :
    (ProcessSpec.uniformPrefix N : Measure ℕ).real s =
      prefixMean N (fun n => if n ∈ s then 1 else 0) := by
  rw [prefix_real, prefixMean, ← Finset.natCast_card_filter]

private theorem prefix_real_shift_le (N : ℕ+) (h : ℤ) (s : Set ℕ) :
    (ProcessSpec.uniformPrefix N : Measure ℕ).real
      {n | 1 ≤ (n : ℤ) + h ∧ (n : ℤ) + h ≤ ((N : ℕ) : ℤ) ∧ ((n : ℤ) + h).toNat ∈ s} ≤
    (ProcessSpec.uniformPrefix N : Measure ℕ).real s := by
  classical
  rw [prefix_real, prefix_real]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun n : ℕ => ((n : ℤ) + h).toNat)
  · intro n hn
    simp only [Finset.coe_filter, Set.mem_ofPred_eq,
      Finset.mem_Icc] at hn ⊢
    exact ⟨⟨by omega, by omega⟩, hn.2.2.2⟩
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
    change ((a : ℤ) + h).toNat = ((b : ℤ) + h).toNat at hab
    omega

private theorem prefix_real_bad_shift (N : ℕ+) (h : ℤ) :
    (ProcessSpec.uniformPrefix N : Measure ℕ).real
      {n | ¬ (1 ≤ (n : ℤ) + h ∧ (n : ℤ) + h ≤ ((N : ℕ) : ℤ))} ≤
      (2 * h.natAbs : ℝ) / (N : ℝ) := by
  classical
  let k := h.natAbs
  let L : Set ℕ := Set.Icc 1 k
  let U : Set ℕ := Set.Ioc ((N : ℕ) - k) N
  have hsub : {n : ℕ | ¬ (1 ≤ (n : ℤ) + h ∧ (n : ℤ) + h ≤ ((N : ℕ) : ℤ))} ⊆
      L ∪ U ∪ (Set.Icc 1 (N : ℕ))ᶜ := by
    intro n hn
    change ¬ (1 ≤ (n : ℤ) + h ∧ (n : ℤ) + h ≤ ((N : ℕ) : ℤ)) at hn
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_Icc, Set.mem_Ioc, L, U]
    omega
  have hbL : ((Finset.Icc 1 (N : ℕ)).filter (· ∈ L)).card ≤ k := by
    exact (Finset.card_le_card (t := Finset.Icc 1 k) (by intro n; simp [L])).trans
      (by simp [Nat.card_Icc])
  have hbU : ((Finset.Icc 1 (N : ℕ)).filter (· ∈ U)).card ≤ k := by
    exact (Finset.card_le_card (t := Finset.Ioc ((N : ℕ) - k) N) (by intro n; simp [U])).trans
      (by simp; omega)
  have hz : (ProcessSpec.uniformPrefix N : Measure ℕ).real (Set.Icc 1 (N : ℕ))ᶜ = 0 := by
    rw [prefix_real]
    have hz' : (Finset.Icc 1 (N : ℕ)).filter (· ∈ (Set.Icc 1 (N : ℕ))ᶜ) = ∅ := by ext n; simp
    rw [hz']
    simp
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [hz, add_zero]
  refine (measureReal_union_le _ _).trans ?_
  rw [prefix_real, prefix_real, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hk := Nat.add_le_add hbL hbU
  rw [two_mul]
  exact_mod_cast hk

private theorem prefix_real_dvd_le (N : ℕ+) (B : Finset ℕ) :
    (ProcessSpec.uniformPrefix N : Measure ℕ).real {n | ∃ p ∈ B, p ∣ n} ≤
      MarksSpec.reciprocalPrimeMass B := by
  classical
  have hset : {n : ℕ | ∃ p ∈ B, p ∣ n} = ⋃ p : B, {n : ℕ | (p : ℕ) ∣ n} := by
    ext n
    simp
  rw [hset]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  rw [MarksSpec.reciprocalPrimeMass, ← Finset.sum_attach B (fun p => (1 : ℝ) / p)]
  apply Finset.sum_le_sum
  intro p _
  rw [prefix_real_eq_mean]
  change prefixMean N (fun n => if (p : ℕ) ∣ n then 1 else 0) ≤ 1 / (p : ℝ)
  rw [ShiftLimits.prefixMean_indicator_dvd]
  have hN : 0 < (N : ℝ) := by positivity
  apply (div_le_iff₀ hN).2
  simpa [div_eq_mul_inv, mul_comm] using (Nat.cast_div_le (α := ℝ) (m := (N : ℕ)) (n := (p : ℕ)))

noncomputable section

/-- A label records precisely the sites whose cutoff thresholds a prime exceeds. -/
private def binLabel (H : Finset ℤ) (a : Fin (Fintype.card (Finset H))) : Finset H :=
  (Fintype.equivFin (Finset H)).symm a

private def thresholdBins (N : ℕ+) (H : Finset ℤ) (u : H → ℝ)
    (a : Fin (Fintype.card (Finset H))) : Finset ℕ := by
  classical
  exact (intervalPrimes ((N : ℝ) ^ (1 / 2 : ℝ)) N).filter
    (fun p => Finset.univ.filter (fun h => (N : ℝ) ^ (u h) < (p : ℝ)) = binLabel H a)

private def squareRootCountData {N : ℕ → ℕ+} {r : ℕ}
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (B : ℕ → Fin r → Finset ℕ) (hdis : ∀ j, Pairwise (fun a b => Disjoint (B j a) (B j b)))
    (hB : ∀ j a, B j a ⊆ intervalPrimes ((N j : ℝ) ^ (1 / 2 : ℝ)) (N j)) : CountData N r where
  threshold j := (N j : ℝ) ^ (1 / 2 : ℝ)
  bins := B
  cutoff_tendsto := hN
  threshold_tendsto :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop.comp hN)
  disjoint_bins := hdis
  prime_mem j a p hp := by
    obtain ⟨hprime, hlo, hhi⟩ := mem_intervalPrimes.mp (hB j a hp)
    exact ⟨hprime, hlo, by exact_mod_cast hhi⟩
  mass_bounded := by
    classical
    let f := fun j => MarksSpec.reciprocalPrimeMass
      (intervalPrimes ((N j : ℝ) ^ (1 / 2 : ℝ)) (N j))
    have hf : Tendsto f atTop (𝓝 (Real.log (1 / (1 / 2 : ℝ)))) := by
      simpa only [f, Function.comp_def, Real.rpow_one] using
        ((powerBin_conditional (1 / 2) 1 (by norm_num) (by norm_num) le_rfl).1.comp hN)
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto f hf).bddAbove
    refine ⟨C, fun j => ?_⟩
    apply le_trans _ (hC (Set.mem_range_self j))
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro p hp
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hp
    exact hB j a ha

theorem largeCountProcess_conditional
    (convergence : JointCountsSpec.convergenceStatement)
    (subsequence : JointCountsSpec.subsequenceStatement) : largeCountProcessStatement := by
  intro N r d B M outside m hdis hB hm
  exact largeCountProcessForData convergence subsequence
    (squareRootCountData M.cutoff_tendsto B hdis hB) M outside m hB hm

private def thresholdCountData {N : ℕ → ℕ+} {d : ℕ} (M : MarkData N d)
    (H : Finset ℤ) (u : H → ℝ) : CountData N (Fintype.card (Finset H)) := by
  apply squareRootCountData M.cutoff_tendsto (fun j => thresholdBins (N j) H u)
  · classical
    intro j a b hab
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    exact hab ((Fintype.equivFin (Finset H)).symm.injective (hp'.symm.trans hq'))
  · exact fun _ _ _ hp => (Finset.mem_filter.mp hp).1

private def countPass (H : Finset ℤ) (h : H) :
    Set (PrimeCountVector (Fintype.card (Finset H))) :=
  {x | ∀ a, h ∈ binLabel H a → x a = 0}

private theorem count_zero_iff (B : Finset ℕ) (n : ℕ) :
    MarksSpec.primeCount B n = 0 ↔ ∀ p ∈ B, ¬ p ∣ n := by
  classical
  rw [MarksSpec.primeCount, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp

private theorem countPass_iff (N : ℕ+) (H : Finset ℤ) (u : H → ℝ) (h : H)
    (hu : 1 / 2 ≤ u h) {n : ℕ} (hn : n ∈ Set.Icc 1 (N : ℕ)) :
    countVector (thresholdBins N H u) n ∈ countPass H h ↔
      (largestPrimeFactor n : ℝ) ≤ (N : ℝ) ^ (u h) := by
  classical
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast N.property
  rw [largestPrimeFactor_le_iff (Real.one_le_rpow hN (by linarith))]
  have hlo := Real.rpow_le_rpow_of_exponent_le hN hu
  change (∀ a, h ∈ binLabel H a → MarksSpec.primeCount (thresholdBins N H u a) n = 0) ↔ _
  simp_rw [count_zero_iff]
  constructor
  · intro hc p hp
    apply le_of_not_gt
    intro hpu
    let L : Finset H := Finset.univ.filter (fun i => (N : ℝ) ^ (u i) < (p : ℝ))
    let a := Fintype.equivFin (Finset H) L
    have ha : binLabel H a = L := Equiv.symm_apply_apply _ _
    have hpB : p ∈ thresholdBins N H u a := Finset.mem_filter.mpr
      ⟨mem_intervalPrimes.mpr ⟨Nat.prime_of_mem_primeFactors hp, hlo.trans_lt hpu,
        by exact_mod_cast (Nat.le_of_mem_primeFactors hp).trans hn.2⟩, ha.symm⟩
    exact hc a (ha.symm ▸ (by simpa [L] using hpu : h ∈ L)) p hpB (Nat.dvd_of_mem_primeFactors hp)
  · intro hgood a ha p hp hpn
    obtain ⟨hpB, he⟩ := Finset.mem_filter.mp hp
    have hp' := Nat.Prime.mem_primeFactors (mem_intervalPrimes.mp hpB).1 hpn (Nat.ne_of_gt hn.1)
    have hpu : (N : ℝ) ^ (u h) < (p : ℝ) := by
      have hh := he.symm ▸ ha
      exact (Finset.mem_filter.mp hh).2
    exact (hgood p hp').not_gt hpu

private theorem single_bin_pass (N : ℕ+) (u : ℝ) (hu : 1 / 2 ≤ u) :
    (ProcessSpec.uniformPrefix N : Measure ℕ).real {n | (largestPrimeFactor n : ℝ) ≤ (N : ℝ) ^ u} =
      1 - ∑ p ∈ intervalPrimes ((N : ℝ) ^ u) N, ((N : ℕ) / p : ℕ) / (N : ℝ) := by
  classical
  let B : Fin 1 → Finset ℕ := fun _ => intervalPrimes ((N : ℝ) ^ u) N
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast N.property
  have hb a : B a ⊆ intervalPrimes ((N : ℝ) ^ (1 / 2 : ℝ)) N := by
    intro p hp
    obtain ⟨hp', hlo, hhi⟩ := mem_intervalPrimes.mp hp
    exact mem_intervalPrimes.mpr
      ⟨hp', (Real.rpow_le_rpow_of_exponent_le hN hu).trans_lt hlo, hhi⟩
  have hd : Pairwise (fun a b : Fin 1 => Disjoint (B a) (B b)) :=
    fun a b hab => (hab (Subsingleton.elim a b)).elim
  have heq n (hn : n ∈ Set.Icc 1 (N : ℕ)) :
      countVector B n = 0 ↔ (largestPrimeFactor n : ℝ) ≤ (N : ℝ) ^ u := by
    rw [largestPrimeFactor_le_iff (Real.one_le_rpow hN (by linarith))]
    rw [funext_iff]
    simp only [Fin.forall_fin_one, Pi.zero_apply, MarksSpec.countVector, count_zero_iff]
    constructor
    · intro h p hp
      apply le_of_not_gt
      intro hpu
      apply h p _ (Nat.dvd_of_mem_primeFactors hp)
      exact mem_intervalPrimes.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpu,
        by exact_mod_cast (Nat.le_of_mem_primeFactors hp).trans hn.2⟩
    · intro h p hp hpn
      obtain ⟨hp', hpu, _⟩ := mem_intervalPrimes.mp hp
      exact (h p (hp'.mem_primeFactors hpn (Nat.ne_of_gt hn.1))).not_gt hpu
  rw [prefix_real_eq_mean]
  refine (prefixMean_congr N (g := fun n => if countVector B n = 0 then 1 else 0) ?_).trans ?_
  · intro n hn
    simp [heq n hn]
  · simpa only [Fin.sum_univ_one] using mean_zero_count N B (fun n hn => large_count_shape hd hb hn)

private theorem frontier_iInter_subset_iUnion {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (A : ι → Set X) : frontier (⋂ i, A i) ⊆ ⋃ i, frontier (A i) := by
  classical
  intro x hx
  simp only [frontier, Set.mem_sdiff, interior_iInter_of_finite, Set.mem_iInter,
    Set.mem_iUnion, not_forall] at hx ⊢
  obtain ⟨hcl, i, hi⟩ := hx
  exact ⟨i, closure_mono (Set.iInter_subset A i) hcl, hi⟩

private def cylinderPass {r d : ℕ} (H : Finset ℤ)
    (A : H → Set (PrimeCountVector r)) (E : H → Set (MarkVector d)) :
    Set (ProcessSpec.Path (PrimeCountVector r × MarkVector d)) :=
  ⋂ h : H, (fun x : ProcessSpec.Path (PrimeCountVector r × MarkVector d) => x h) ⁻¹' (A h ×ˢ E h)

private theorem cylinderPass_measurable {r d : ℕ} (H : Finset ℤ)
    (A : H → Set (PrimeCountVector r)) {E : H → Set (MarkVector d)}
    (hE : ∀ h, MeasurableSet (E h)) : MeasurableSet (cylinderPass H A E) :=
  MeasurableSet.iInter fun h => (MeasurableSet.of_discrete.prod (hE h)).preimage (measurable_pi_apply (h : ℤ))

private theorem cylinderPass_limit_mass {r d : ℕ} (H : Finset ℤ)
    (A : H → Set (PrimeCountVector r)) {E : H → Set (MarkVector d)}
    (hE : ∀ h, MeasurableSet (E h)) (ρ : ProbabilityMeasure (PrimeCountVector r))
    (cov : MarksSpec.MarkCovariance d) :
    (JointCountsSpec.limitLaw ρ cov : Measure _).real (cylinderPass H A E) =
        ∏ h, (ρ : Measure _).real (A h) * (MarksSpec.markGaussian cov : Measure (MarkVector d)).real (E h) := by
  classical
  let ν := (ρ : Measure (PrimeCountVector r)).prod (MarksSpec.markGaussian cov : Measure (MarkVector d))
  let t : ℤ → Set (PrimeCountVector r × MarkVector d) :=
    fun i => if hi : i ∈ H then A ⟨i, hi⟩ ×ˢ E ⟨i, hi⟩ else Set.univ
  have ht : ∀ i ∈ H, MeasurableSet (t i) := by
    intro i hi
    simpa [t, hi] using MeasurableSet.of_discrete.prod (hE ⟨i, hi⟩)
  have hset : cylinderPass H A E = Set.pi (H : Set ℤ) t := by
    ext x
    simp only [cylinderPass, Set.mem_iInter, Set.mem_preimage, Subtype.forall, Set.mem_pi,
      Finset.mem_coe]
    exact forall_congr' fun i => forall_congr' fun hi => by simp [t, hi]
  change (Measure.infinitePi (fun _ : ℤ => ν) (cylinderPass H A E)).toReal = _
  rw [hset, Measure.infinitePi_pi _ ht, ENNReal.toReal_prod, ← Finset.prod_attach H]
  apply Finset.prod_congr rfl
  intro i _
  simp [t, i.property, ν, Measure.prod_prod, ENNReal.toReal_mul, Measure.real]

private theorem cylinderPass_null_frontier {r d : ℕ} (H : Finset ℤ)
    (A : H → Set (PrimeCountVector r)) (E : H → Set (MarkVector d))
    (ρ : ProbabilityMeasure (PrimeCountVector r)) (cov : MarksSpec.MarkCovariance d)
    (hE : ∀ h, (MarksSpec.markGaussian cov : Measure (MarkVector d)) (frontier (E h)) = 0) :
    (JointCountsSpec.limitLaw ρ cov : Measure _) (frontier (cylinderPass H A E)) = 0 := by
  classical
  let ν := (ρ : Measure (PrimeCountVector r)).prod (MarksSpec.markGaussian cov : Measure (MarkVector d))
  let μ := Measure.infinitePi (fun _ : ℤ => ν)
  let D := fun h : H => (fun x : ProcessSpec.Path (PrimeCountVector r × MarkVector d) => x h) ⁻¹'
      frontier (A h ×ˢ E h)
  have hsub : frontier (cylinderPass H A E) ⊆ ⋃ h : H, D h :=
    (frontier_iInter_subset_iUnion _).trans
      (Set.iUnion_mono fun h => (continuous_apply (h : ℤ)).frontier_preimage_subset _)
  change μ _ = 0
  apply measure_mono_null hsub
  apply measure_iUnion_null
  intro h
  have hfront : frontier (A h) = ∅ :=
    (show IsClopen (A h) from ⟨isClosed_discrete _, isOpen_discrete _⟩).frontier_eq
  have hmap : μ.map (fun x => x (h : ℤ)) = ν := Measure.infinitePi_map_eval _ _
  change μ ((fun x => x (h : ℤ)) ⁻¹' frontier (A h ×ˢ E h)) = 0
  rw [← Measure.map_apply (measurable_pi_apply (h : ℤ)) isClosed_frontier.measurableSet,
    hmap, frontier_prod_eq, hfront]
  simp [ν, hE h, Measure.prod_prod]

private theorem real_clopen_mass_limit {r : ℕ} {μ : ℕ → ProbabilityMeasure (PrimeCountVector r)}
    {ρ : ProbabilityMeasure (PrimeCountVector r)} (h : Tendsto μ atTop (𝓝 ρ))
    (s : Set (PrimeCountVector r)) :
    Tendsto (fun j => (μ j : Measure _).real s) atTop (𝓝 ((ρ : Measure _).real s)) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (clopen_mass_limit h s)

private theorem countPass_mass (N : ℕ+) (H : Finset ℤ) (u : H → ℝ) (h : H)
    (hu : 1 / 2 ≤ u h) :
    (countLaw N (thresholdBins N H u) : Measure _).real (countPass H h) =
      1 - ∑ p ∈ intervalPrimes ((N : ℝ) ^ (u h)) N, ((N : ℕ) / p : ℕ) / (N : ℝ) := by
  classical
  rw [← single_bin_pass N (u h) hu, Measure.real, ShiftLimits.countLaw_apply]
  have he : prefixMean N (fun n => if countVector (thresholdBins N H u) n ∈ countPass H h
      then 1 else 0) =
      (ProcessSpec.uniformPrefix N : Measure ℕ).real
        {n | (largestPrimeFactor n : ℝ) ≤ (N : ℝ) ^ (u h)} := by
    rw [prefix_real_eq_mean]
    exact prefixMean_congr N fun n hn => by simp [countPass_iff N H u h hu hn]
  rw [he, ENNReal.toReal_ofReal measureReal_nonneg]

private theorem cutoff_event_error {d : ℕ} (N : ℕ+) (b : ℕ → MarkVector d)
    (H : Finset ℤ) (u : H → ℝ) (E : H → Set (MarkVector d))
    (hu : ∀ h, 1 / 2 ≤ u h) (hE : ∀ h, MeasurableSet (E h))
    (outside : ℤ → ℤ → Prop) :
    dist ((ProcessSpec.uniformPrefix N : Measure ℕ).real
      (thresholdEvent N b H E (fun h n => (largestPrimeFactor n : ℝ) ≤ (N : ℝ) ^ (u h)) outside))
      ((JointCountsSpec.processLaw N (thresholdBins N H u) b (fun _ => 0) : Measure _).real
        (cylinderPass H (countPass H) E)) ≤
      ∑ h : H, (2 * (h : ℤ).natAbs : ℝ) / (N : ℝ) := by
  classical
  let f := MarksSpec.shiftedCountMarks N (thresholdBins N H u) b (fun _ => 0)
  let A := thresholdEvent N b H E (fun h n => (largestPrimeFactor n : ℝ) ≤ (N : ℝ) ^ (u h)) outside
  let T := f ⁻¹' cylinderPass H (countPass H) E
  let D : H → Set ℕ := fun h => {n | ¬ (1 ≤ (n : ℤ) + (h : ℤ) ∧
    (n : ℤ) + (h : ℤ) ≤ ((N : ℕ) : ℤ))}
  have hmap : ((JointCountsSpec.processLaw N (thresholdBins N H u) b (fun _ => 0) : Measure _).real
      (cylinderPass H (countPass H) E)) = (ProcessSpec.uniformPrefix N : Measure ℕ).real T := by
    simp only [JointCountsSpec.processLaw, Measure.real]
    rw [ProbabilityMeasure.map_apply' _ .of_discrete (cylinderPass_measurable H _ hE)]
  rw [hmap, Real.dist_eq]
  refine (abs_measureReal_sub_le_measureReal_symmDiff MeasurableSet.of_discrete.nullMeasurableSet MeasurableSet.of_discrete.nullMeasurableSet).trans ?_
  have hsub : A ∆ T ⊆ ⋃ h : H, D h := by
    intro n hn
    by_contra hbad
    have hgood (h : H) : 1 ≤ (n : ℤ) + (h : ℤ) ∧
        (n : ℤ) + (h : ℤ) ≤ ((N : ℕ) : ℤ) := by
      by_contra hb
      exact hbad (Set.mem_iUnion.mpr ⟨h, hb⟩)
    have he : n ∈ A ↔ n ∈ T := by
      unfold A T thresholdEvent cylinderPass
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iInter, Set.mem_prod]
      apply forall_congr'
      intro h
      have hm : ((n : ℤ) + (h : ℤ)).toNat ∈ Set.Icc 1 (N : ℕ) :=
        ⟨by have := (hgood h).1; omega, by have := (hgood h).2; omega⟩
      simp only [f, MarksSpec.shiftedCountMarks, ProcessSpec.shiftedRow,
        MarksSpec.extendObservation, ite_eq_left (hgood h)]
      rw [countPass_iff N H u h (hu h) hm]
    exact (Set.mem_symmDiff.mp hn).elim (fun h => h.2 (he.mp h.1)) (fun h => h.2 (he.mpr h.1))
  exact (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum fun h _ => prefix_real_bad_shift N h))

theorem cutoffThreshold_conditional (subsequence : JointCountsSpec.subsequenceStatement) :
    cutoffThresholdStatement := by
  classical
  intro N d M H u E outside hu hE
  apply tendsto_of_subsubsequence
  intro φ hφ
  let C := thresholdCountData M H u
  obtain ⟨ψ, ρ, hψ, hρ, hproc⟩ :=
    subsequence (reindexCounts C hφ) (reindexMarks M hφ) (fun _ _ => 0)
  let k := φ ∘ ψ
  have hk : Tendsto k atTop atTop := (hφ.comp hψ).tendsto_atTop
  have hN : Tendsto (fun j => ((N (k j) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (M.cutoff_tendsto.comp hk)
  -- The clopen count test identifies the required marginal on every extracted subsequence.
  have hcount (h : H) : (ρ : Measure _).real (countPass H h) = 1 + Real.log (u h) := by
    have hlim := real_clopen_mass_limit hρ (countPass H h)
    have hpow := ((powerBin_conditional (u h) 1 (hu h).1 (hu h).2 le_rfl).2.comp
      (M.cutoff_tendsto.comp hk))
    have hpow' : Tendsto (fun j => 1 - ∑ p ∈ intervalPrimes ((N (k j) : ℝ) ^ (u h)) (N (k j)),
        ((N (k j) : ℕ) / p : ℕ) / (N (k j) : ℝ)) atTop (𝓝 (1 + Real.log (u h))) := by
      simpa only [Function.comp_def, Real.rpow_one, one_div, Real.log_inv, sub_neg_eq_add] using
        tendsto_const_nhds.sub hpow
    exact tendsto_nhds_unique hlim (hpow'.congr fun j => (countPass_mass _ H u h (hu h).1).symm)
  let T := cylinderPass H (countPass H) E
  have hfront : (JointCountsSpec.limitLaw ρ M.covariance : Measure _) (frontier T) = 0 :=
    cylinderPass_null_frontier H _ E ρ M.covariance fun h => (hE h).2
  have htest := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hproc hfront
  have htest' := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp htest
  have hmass : (JointCountsSpec.limitLaw ρ M.covariance : Measure _).real T =
      thresholdLimit M.covariance H u E := by
    dsimp only [T]
    rw [cylinderPass_limit_mass H _ (fun h => (hE h).1), thresholdLimit]
    exact Finset.prod_congr rfl fun h _ => by rw [hcount h]
  refine ⟨ψ, hψ, ?_⟩
  apply (tendsto_iff_of_dist (f₂ := fun j =>
    (JointCountsSpec.processLaw (N (k j)) (thresholdBins (N (k j)) H u)
      (M.marks (k j)) (fun _ => 0) : Measure _).real T) ?_).2
  · change Tendsto _ atTop (𝓝 ((JointCountsSpec.limitLaw ρ M.covariance : Measure _).real T)) at htest'
    rwa [hmass] at htest'
  · apply squeeze_zero' (g := fun j => ∑ h : H, (2 * (h : ℤ).natAbs : ℝ) / (N (k j) : ℝ))
      (Eventually.of_forall fun _ => dist_nonneg)
    · exact Eventually.of_forall fun j => cutoff_event_error (N (k j)) (M.marks (k j)) H u E
        (fun h => (hu h).1) (fun h => (hE h).1) (outside (k j))
    · simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum (Finset.univ : Finset H) (fun h _ => hN.const_div_atTop (2 * (h : ℤ).natAbs))

theorem noLargePrime_conditional (subsequence : JointCountsSpec.subsequenceStatement) :
    noLargePrimeStatement := by
  intro N H outside hN
  let M : MarkData N 0 :=
    { marks := fun _ _ => 0
      covariance := 0
      cutoff_tendsto := hN
      max_norm_tendsto := by
        have hs (j : ℕ) : (MarksSpec.primesUpTo (N j)).sup (fun _ => (0 : ℝ≥0)) = 0 :=
          Finset.sup_bot _
        simp [MarksSpec.maxPrimeMarkNorm, hs]
      second_moment_tendsto := fun i => Fin.elim0 i }
  have h := cutoffThreshold_conditional subsequence M H (fun _ => 1 / 2) (fun _ => Set.univ)
    outside (fun _ => ⟨le_rfl, by norm_num⟩) (fun _ => ⟨MeasurableSet.univ, by simp⟩)
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  simpa [M, thresholdLimit, hlog, sub_eq_add_neg] using h

private theorem prefix_real_small (N : ℕ+) (δ : ℝ) (hδ : 0 ≤ δ) :
    (ProcessSpec.uniformPrefix N : Measure ℕ).real {m | 1 ≤ m ∧ (m : ℝ) < δ * N} ≤ δ := by
  classical
  rw [prefix_real]
  have hsub : ((Finset.Icc 1 (N : ℕ)).filter
      (fun m => m ∈ {m : ℕ | 1 ≤ m ∧ (m : ℝ) < δ * N})) ⊆ Finset.Icc 1 ⌊δ * N⌋₊ := by
    intro m hm
    obtain ⟨_, hm⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_Icc.mpr ⟨hm.1, Nat.le_floor hm.2.le⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  simp only [Nat.add_sub_cancel] at hc
  have hc' : (_ : ℝ) ≤ (⌊δ * N⌋₊ : ℝ) := Nat.cast_le.mpr hc
  apply (div_le_iff₀ (show 0 < (N : ℝ) by positivity)).mpr
  exact hc'.trans (Nat.floor_le (mul_nonneg hδ (by positivity)))

private theorem scaled_event_error {d : ℕ} (N : ℕ+) (b : ℕ → MarkVector d)
    (H : Finset ℤ) (u : H → ℝ) (E : H → Set (MarkVector d))
    (hu : ∀ h, 1 / 2 ≤ u h) (outside : ℤ → ℤ → Prop) (δ : ℝ) (hδ : 0 ≤ δ) :
    dist ((ProcessSpec.uniformPrefix N : Measure ℕ).real
      (thresholdEvent N b H E (fun h n => (largestPrimeFactor n : ℝ) ≤ (n : ℝ) ^ (u h)) outside))
      ((ProcessSpec.uniformPrefix N : Measure ℕ).real
        (thresholdEvent N b H E (fun h n => (largestPrimeFactor n : ℝ) ≤ (N : ℝ) ^ (u h)) outside)) ≤
      ∑ h : H, (δ + MarksSpec.reciprocalPrimeMass
        (intervalPrimes ((δ * N) ^ (u h)) ((N : ℝ) ^ (u h)))) := by
  classical
  let A := thresholdEvent N b H E (fun h n => (largestPrimeFactor n : ℝ) ≤ (n : ℝ) ^ (u h)) outside
  let T := thresholdEvent N b H E (fun h n => (largestPrimeFactor n : ℝ) ≤ (N : ℝ) ^ (u h)) outside
  let L : Set ℕ := {m | 1 ≤ m ∧ (m : ℝ) < δ * N}
  let B h := intervalPrimes ((δ * N) ^ (u h)) ((N : ℝ) ^ (u h))
  let P : H → Set ℕ := fun h => {m | ∃ p ∈ B h, p ∣ m}
  let shiftIn (h : H) (s : Set ℕ) : Set ℕ :=
    {n | 1 ≤ (n : ℤ) + (h : ℤ) ∧ (n : ℤ) + (h : ℤ) ≤ ((N : ℕ) : ℤ) ∧
      ((n : ℤ) + (h : ℤ)).toNat ∈ s}
  have hsub : A ∆ T ⊆ ⋃ h, (shiftIn h L ∪ shiftIn h (P h)) := by
    intro n hn
    by_contra hexc
    have he : n ∈ A ↔ n ∈ T := by
      unfold A T thresholdEvent
      simp only [Set.mem_ofPred_eq]
      apply forall_congr'
      intro h
      let z := (n : ℤ) + (h : ℤ)
      let m := z.toNat
      change (if 1 ≤ z ∧ z ≤ ((N : ℕ) : ℤ) then
        (largestPrimeFactor m : ℝ) ≤ (m : ℝ) ^ (u h) ∧
          MarksSpec.centeredMarkSum N b m ∈ E h else outside h z) ↔ _
      by_cases hz : 1 ≤ z ∧ z ≤ ((N : ℕ) : ℤ)
      · have hm₁ : 1 ≤ m := by dsimp [m]; omega
        have hmN : m ≤ (N : ℕ) := by dsimp [m]; omega
        have hgood : δ * N ≤ (m : ℝ) := by
          by_contra! hbad
          exact hexc (Set.mem_iUnion.mpr ⟨h, Or.inl ⟨hz.1, hz.2, hm₁, hbad⟩⟩)
        have hh : 0 ≤ u h := by linarith [hu h]
        have hb₁ : 1 ≤ (m : ℝ) ^ (u h) := Real.one_le_rpow (by exact_mod_cast hm₁) hh
        have hbN : 1 ≤ (N : ℝ) ^ (u h) := Real.one_le_rpow (by exact_mod_cast N.property) hh
        have harg : (m : ℝ) ^ (u h) ≤ (N : ℝ) ^ (u h) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmN) hh
        have hscaled : (δ * N) ^ (u h) ≤ (m : ℝ) ^ (u h) :=
          Real.rpow_le_rpow (by positivity) hgood hh
        simp only [show (n : ℤ) + (h : ℤ) = z from rfl, ite_eq_left hz]
        apply and_congr_left'
        constructor
        · exact fun h => h.trans harg
        · rw [largestPrimeFactor_le_iff hbN, largestPrimeFactor_le_iff hb₁]
          intro hN p hp
          apply le_of_not_gt
          intro hp'
          have hpB : p ∈ B h := mem_intervalPrimes.mpr
            ⟨Nat.prime_of_mem_primeFactors hp, hscaled.trans_lt hp', hN p hp⟩
          exact hexc (Set.mem_iUnion.mpr ⟨h, Or.inr ⟨hz.1, hz.2, p, hpB,
            Nat.dvd_of_mem_primeFactors hp⟩⟩)
      · simp only [show (n : ℤ) + (h : ℤ) = z from rfl, ite_eq_right hz]
    exact (Set.mem_symmDiff.mp hn).elim (fun h => h.2 (he.mp h.1)) (fun h => h.2 (he.mpr h.1))
  rw [Real.dist_eq]
  refine (abs_measureReal_sub_le_measureReal_symmDiff MeasurableSet.of_discrete.nullMeasurableSet MeasurableSet.of_discrete.nullMeasurableSet).trans
    ((measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_))
  apply Finset.sum_le_sum
  intro h _
  refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
  · exact (prefix_real_shift_le N h L).trans (prefix_real_small N δ hδ)
  · exact (prefix_real_shift_le N h (P h)).trans (prefix_real_dvd_le N (B h))

theorem argumentThreshold_conditional (subsequence : JointCountsSpec.subsequenceStatement) :
    argumentThresholdStatement := by
  classical
  intro N d M H u E outside hu hE
  let f := fun j => (ProcessSpec.uniformPrefix (N j) : Measure ℕ).real
    (thresholdEvent (N j) (M.marks j) H E
      (fun h n => (largestPrimeFactor n : ℝ) ≤ (n : ℝ) ^ (u h)) (outside j))
  let g := fun j => (ProcessSpec.uniformPrefix (N j) : Measure ℕ).real
    (thresholdEvent (N j) (M.marks j) H E
      (fun h n => (largestPrimeFactor n : ℝ) ≤ (N j : ℝ) ^ (u h)) (outside j))
  change Tendsto f atTop _
  apply (tendsto_iff_of_dist (f₂ := g) ?_).2 (cutoffThreshold_conditional subsequence M H u E outside hu hE)
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Discard a small initial segment, then use the shrinking reciprocal interval.
  let δ := min 1 (ε / (2 * ((H.card : ℝ) + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδα : δ * (2 * ((H.card : ℝ) + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hδH : (H.card : ℝ) * δ ≤ ε / 2 := by nlinarith
  have hlim : Tendsto (fun j => ∑ h : H, MarksSpec.reciprocalPrimeMass
      (intervalPrimes ((δ * N j) ^ (u h)) ((N j : ℝ) ^ (u h)))) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero, Function.comp_def] using
      tendsto_finsetSum (Finset.univ : Finset H) (fun h _ =>
        (scaledPowerBin_conditional (u h) δ (hu h).1 (hu h).2 hδ hδ₁).comp M.cutoff_tendsto)
  filter_upwards [(tendsto_order.mp hlim).2 (ε / 2) (by positivity)] with j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  have hb := scaled_event_error (N j) (M.marks j) H u E (fun h => (hu h).1)
    (outside j) δ hδ.le
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hb
  exact hb.trans_lt (by linarith)

theorem rankedThreshold_conditional (subsequence : JointCountsSpec.subsequenceStatement) :
    rankedThresholdStatement := by
  classical
  refine ⟨fun n u hn hu _ => ranked_threshold_iff n u hn hu, ?_⟩
  intro N d M H u E outside hu hE
  refine (argumentThreshold_conditional subsequence M H u E outside hu hE).congr fun j => ?_
  apply congrArg (fun s : Set ℕ => (ProcessSpec.uniformPrefix (N j) : Measure ℕ).real s)
  ext n
  simp only [thresholdEvent, Set.mem_ofPred_eq]
  apply forall_congr'
  intro h
  split_ifs with hz
  · have hn : 1 ≤ ((n : ℤ) + (h : ℤ)).toNat := by omega
    rw [ranked_threshold_iff _ _ hn (hu h).1]
  · rfl

end

end ShiftLimits.Counts.Thresholds

theorem _root_.«ShiftLimits».«Counts».«Thresholds».«argumentThreshold» : _root_.«ShiftLimits».«ThresholdsSpec».«argumentThresholdStatement» :=
  @_root_.«ShiftLimits».«Counts».«Thresholds».«argumentThreshold_conditional» (@_root_.«ShiftLimits».«Counts».«JointCounts».«jointCounts_subsequence»)
theorem _root_.«ShiftLimits».«Counts».«Thresholds».«cutoffThreshold» : _root_.«ShiftLimits».«ThresholdsSpec».«cutoffThresholdStatement» :=
  @_root_.«ShiftLimits».«Counts».«Thresholds».«cutoffThreshold_conditional» (@_root_.«ShiftLimits».«Counts».«JointCounts».«jointCounts_subsequence»)
theorem _root_.«ShiftLimits».«Counts».«Thresholds».«finiteLargeCounts» : _root_.«ShiftLimits».«ThresholdsSpec».«finiteLargeCountsStatement» :=
  @_root_.«ShiftLimits».«Counts».«Thresholds».«finiteLargeCounts_conditional»
theorem _root_.«ShiftLimits».«Counts».«Thresholds».«largeCountProcess» : _root_.«ShiftLimits».«ThresholdsSpec».«largeCountProcessStatement» :=
  @_root_.«ShiftLimits».«Counts».«Thresholds».«largeCountProcess_conditional» (@_root_.«ShiftLimits».«Counts».«JointCounts».«jointCounts_convergence») (@_root_.«ShiftLimits».«Counts».«JointCounts».«jointCounts_subsequence»)
theorem _root_.«ShiftLimits».«Counts».«Thresholds».«noLargePrime» : _root_.«ShiftLimits».«ThresholdsSpec».«noLargePrimeStatement» :=
  @_root_.«ShiftLimits».«Counts».«Thresholds».«noLargePrime_conditional» (@_root_.«ShiftLimits».«Counts».«JointCounts».«jointCounts_subsequence»)
theorem _root_.«ShiftLimits».«Counts».«Thresholds».«powerBin» : _root_.«ShiftLimits».«ThresholdsSpec».«powerBinStatement» :=
  @_root_.«ShiftLimits».«Counts».«Thresholds».«powerBin_conditional»
theorem _root_.«ShiftLimits».«Counts».«Thresholds».«rankedThreshold» : _root_.«ShiftLimits».«ThresholdsSpec».«rankedThresholdStatement» :=
  @_root_.«ShiftLimits».«Counts».«Thresholds».«rankedThreshold_conditional» (@_root_.«ShiftLimits».«Counts».«JointCounts».«jointCounts_subsequence»)
theorem _root_.«ShiftLimits».«Counts».«Thresholds».«scaledPowerBin» : _root_.«ShiftLimits».«ThresholdsSpec».«scaledPowerBinStatement» :=
  @_root_.«ShiftLimits».«Counts».«Thresholds».«scaledPowerBin_conditional»
