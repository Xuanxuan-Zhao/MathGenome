import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingBins
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDraws
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Filter MeasureTheory LocalUniformity
open scoped Topology BigOperators

namespace OrdinaryV89.CodingBins

open CodingDraws CodingBinsSpec

noncomputable section

abbrev middlePool : middlePoolType := CodingBinsSpec.middlePool

private theorem logHeight_atTop : Tendsto logHeight atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem logLogHeight_atTop : Tendsto logLogHeight atTop atTop :=
  Real.tendsto_log_atTop.comp logHeight_atTop

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private def scale (H : ℕ) (C : ℝ) : ℝ := C * logLogHeight H / Real.log 2

private def lastBoundary (H : ℕ) (C : ℝ) : ℕ := ⌊2 * scale H C⌋₊

private theorem scale_atTop {C : ℝ} (hC : 0 < C) :
    Tendsto (fun H => scale H C) atTop atTop := by
  have h : 0 < C / Real.log 2 := div_pos hC log_two_pos
  simpa only [scale, div_mul_eq_mul_div₀, mul_comm (logLogHeight _) C] using
    (logLogHeight_atTop.const_mul_atTop h)

private theorem bin_log_bounds {H : ℕ} {C : ℝ} {i : ℕ}
    (hL : 0 < logHeight H) (hi : i ∈ bins H C) :
    C * logLogHeight H ≤ Real.log ((2 : ℝ) ^ i) ∧
      Real.log ((2 : ℝ) ^ (i + 1)) ≤ 2 * C * logLogHeight H := by
  obtain ⟨hl, hu⟩ := memBins H C i |>.mp hi
  exact ⟨by simpa only [Real.log_rpow hL, CodingDraws.logLogHeight,
      CodingDrawsSpec.logLogHeight] using Real.log_le_log (Real.rpow_pos_of_pos hL _) hl,
    by simpa only [Real.log_rpow hL, CodingDraws.logLogHeight,
      CodingDrawsSpec.logLogHeight] using Real.log_le_log (by positivity) hu⟩

private theorem bins_eq_Ico {H : ℕ} {C : ℝ} (hL : 0 < logHeight H) :
    bins H C = Finset.Ico (firstBin H C) (lastBoundary H C) := by
  ext i
  rw [memBins, Finset.mem_Ico]
  change _ ↔ ⌈scale H C⌉₊ ≤ i ∧ i < ⌊2 * scale H C⌋₊
  rw [Nat.ceil_le, ← Nat.succ_le_iff, Nat.le_floor_iff' (Nat.succ_ne_zero i)]
  have hp : 0 < (2 : ℝ) ^ i := by positivity
  have hp' : 0 < (2 : ℝ) ^ (i + 1) := by positivity
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hL _) hp,
    ← Real.log_le_log_iff hp' (Real.rpow_pos_of_pos hL _),
    Real.log_rpow hL, Real.log_rpow hL, Real.log_pow, Real.log_pow, scale,
    div_le_iff₀ log_two_pos, ← mul_div_assoc,
    le_div_iff₀ log_two_pos]
  change _ * logLogHeight H ≤ _ ∧ _ ≤ _ * logLogHeight H ↔ _
  push_cast
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

private theorem rounded_ratio {f : ℕ → ℝ} {g : ℕ → ℝ} {a B : ℝ}
    (hf : Tendsto f atTop atTop) (hB : 0 ≤ B)
    (hg : ∀ᶠ n in atTop, |g n - a * f n| ≤ B) :
    Tendsto (fun n => g n / f n) atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hf.eventually_ge_atTop (B / ε + 1), hg] with n hn hgn
  have hfn : 0 < f n := by linarith [div_nonneg hB hε.le]
  rw [Real.dist_eq, ← neg_sub a (g n / f n), abs_neg, sub_div' hfn.ne', abs_div, abs_sub_comm, abs_of_pos hfn]
  apply (div_lt_iff₀ hfn).2
  have hlt : B / ε < f n := by linarith
  have hmul := (div_lt_iff₀ hε).mp hlt
  linarith

private theorem first_ratio {C : ℝ} (hC : 0 < C) :
    Tendsto (fun H => (firstBin H C : ℝ) / scale H C) atTop (𝓝 1) := by
  apply rounded_ratio (scale_atTop hC) (B := 1) zero_le_one
  filter_upwards [(scale_atTop hC).eventually_ge_atTop 0] with H h
  rw [one_mul]
  change |(⌈scale H C⌉₊ : ℝ) - scale H C| ≤ 1
  exact abs_le.mpr ⟨by linarith [Nat.le_ceil (scale H C)],
    by linarith [Nat.ceil_lt_add_one h]⟩

private theorem last_ratio {C : ℝ} (hC : 0 < C) :
    Tendsto (fun H => (lastBoundary H C : ℝ) / scale H C) atTop (𝓝 2) := by
  apply rounded_ratio (scale_atTop hC) (B := 1) zero_le_one
  filter_upwards [(scale_atTop hC).eventually_ge_atTop 0] with H h
  unfold lastBoundary
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (2 * scale H C)],
    by linarith [Nat.floor_le (show 0 ≤ 2 * scale H C by positivity)]⟩

private theorem boundaries_order {C : ℝ} (hC : 0 < C) :
    ∀ᶠ H in atTop, firstBin H C < lastBoundary H C := by
  filter_upwards [(scale_atTop hC).eventually_ge_atTop 3] with H h
  have ha := Nat.ceil_lt_add_one (show 0 ≤ scale H C by linarith)
  have hb := Nat.lt_floor_add_one (2 * scale H C)
  exact_mod_cast (show (firstBin H C : ℝ) < (lastBoundary H C : ℝ) by
    unfold firstBin lastBoundary
    change (⌈scale H C⌉₊ : ℝ) < (⌊2 * scale H C⌋₊ : ℝ)
    linarith)

private theorem count_eq {H : ℕ} {C : ℝ} (hL : 0 < logHeight H) :
    binCount H C = lastBoundary H C - firstBin H C := by
  change (bins H C).card = _
  rw [bins_eq_Ico hL, Nat.card_Ico]

theorem binCountLimit : binCountLimitStatement := by
  intro C D hD hCD
  have hC : 0 < C := by linarith
  have h := (last_ratio hC).sub (first_ratio hC)
  rw [show (2 - 1 : ℝ) = 1 by norm_num] at h
  apply h.congr'
  filter_upwards [logHeight_atTop.eventually_gt_atTop 0, boundaries_order hC] with H hL hb
  change _ = (binCount H C : ℝ) / scale H C
  rw [count_eq hL, Nat.cast_sub hb.le, sub_div]

private theorem pool_bounds {H : ℕ} {C : ℝ} {p : Nat.Primes} (hp : p ∈ pool H C) :
    logHeight H ^ C < (p.val : ℝ) ∧ (p.val : ℝ) ≤ logHeight H ^ (2 * C) := by
  obtain ⟨i, hi, hip⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨hl, hu⟩ := memBins H C i |>.mp hi
  obtain ⟨hpl, hpu⟩ := memBinPrimes i p |>.mp hip
  exact ⟨hl.trans_lt (by exact_mod_cast hpl), (by exact_mod_cast hpu : (p.val : ℝ) ≤
    (2 : ℝ) ^ (i + 1)).trans hu⟩

private theorem primeValue_mem_map {s : Finset Nat.Primes} {n : ℕ} :
    n ∈ s.map primeValue ↔ ∃ p ∈ s, p.val = n := Finset.mem_map

private theorem binPrimes_map (i : ℕ) :
    (binPrimes i).map primeValue = GramSpec.primeBand ((2 : ℝ) ^ i) false true := by
  ext n
  rw [primeValue_mem_map, GramSpec.primeBand, Finset.mem_filter, mem_primesUpTo]
  simp only [Bool.false_eq_true, ↓reduceIte, and_assoc]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hl, hu⟩ := memBinPrimes i p |>.mp hp
    exact ⟨p.property, by rw [← pow_succ']; exact_mod_cast hu, by exact_mod_cast hl,
      by rw [← pow_succ']; exact_mod_cast hu⟩
  · rintro ⟨hp, hu, hl, _⟩
    exact ⟨⟨n, hp⟩, (memBinPrimes i _).2
      ⟨by exact_mod_cast hl, by rw [pow_succ']; exact_mod_cast hu⟩, rfl⟩

private theorem binSize_bounds_absolute :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ i : ℕ, 3 ≤ (2 : ℝ) ^ i →
      c * ((2 : ℝ) ^ i / Real.log ((2 : ℝ) ^ i)) ≤ (binSize i : ℝ) ∧
      (binSize i : ℝ) ≤ K * ((2 : ℝ) ^ i / Real.log ((2 : ℝ) ^ i)) := by
  obtain ⟨c, K, hc, hK, h⟩ := PrimeCounts.dyadicPrimesHalfOpen
  exact ⟨c, K, hc, hK, fun i hi => by
    simpa only [← binPrimes_map, Finset.card_map, binSize, CodingDrawsSpec.binSize] using
      h ((2 : ℝ) ^ i) hi⟩

theorem binSizeBounds : binSizeBoundsStatement := by
  obtain ⟨c, K, hc, hK, h⟩ := binSize_bounds_absolute
  refine ⟨c, K, hc, hK, fun C D hD hCD => ?_⟩
  have hC : 0 < C := by linarith
  filter_upwards [((tendsto_rpow_atTop hC).comp logHeight_atTop).eventually_ge_atTop 3]
    with H hH i hi
  exact h i (hH.trans (memBins H C i |>.mp hi).1)

private def intervalPrimes (x y : ℝ) : Finset Nat.Primes :=
  (primesUpTo y \ primesUpTo x).subtype Nat.Prime

set_option backward.isDefEq.respectTransparency false in
private theorem mem_intervalPrimes (x y : ℝ) (p : Nat.Primes) :
    p ∈ intervalPrimes x y ↔ x < (p.val : ℝ) ∧ (p.val : ℝ) ≤ y := by
  unfold intervalPrimes
  rw [Finset.mem_subtype, Finset.mem_sdiff, mem_primesUpTo, mem_primesUpTo]
  simp only [p.property, true_and, not_le, and_comm]

private theorem intervalPrimes_map (x y : ℝ) :
    (intervalPrimes x y).map primeValue = primesUpTo y \ primesUpTo x := by
  ext n
  rw [primeValue_mem_map, Finset.mem_sdiff, mem_primesUpTo, mem_primesUpTo]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h := (mem_intervalPrimes x y p).mp hp
    exact ⟨⟨p.property, h.2⟩, fun hn => h.1.not_ge hn.2⟩
  · rintro ⟨⟨hp, hy⟩, hx⟩
    exact ⟨⟨n, hp⟩, (mem_intervalPrimes x y _).2
      ⟨lt_of_not_ge (fun hh => hx ⟨hp, hh⟩), hy⟩, rfl⟩

private theorem intervalMassBound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ, 3 ≤ x → x ≤ y →
      |reciprocalMass (intervalPrimes x y) - Real.log (Real.log y / Real.log x)| ≤
        K / Real.log x := by
  obtain ⟨K, hK, h⟩ := PrimeCounts.reciprocalPrimeInterval
  refine ⟨K, hK, fun x y hx hxy => ?_⟩
  have hh := h x y hx hxy
  rw [← intervalPrimes_map, Finset.sum_map] at hh
  exact hh

private theorem dyadic_union (a b : ℕ) :
    (Finset.Ico a b).biUnion binPrimes = intervalPrimes ((2 : ℝ) ^ a) ((2 : ℝ) ^ b) := by
  induction b with
  | zero =>
    rw [Finset.Ico_eq_empty (Nat.not_lt_zero a), Finset.biUnion_empty]
    ext p
    simp only [Finset.notMem_empty, mem_intervalPrimes, false_iff]
    exact fun h => h.1.not_ge (h.2.trans (one_le_pow₀ (by norm_num)))
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [Nat.Ico_succ_right_eq_insert_Ico hab, Finset.biUnion_insert, ih]
      ext p
      rw [Finset.mem_union, mem_intervalPrimes, mem_intervalPrimes, memBinPrimes]
      have hp : (2 : ℝ) ^ b < p.val ∧ (p.val : ℝ) ≤ (2 : ℝ) ^ (b + 1) ↔
          (2 : ℕ) ^ b < p.val ∧ p.val ≤ 2 ^ (b + 1) := by exact_mod_cast Iff.rfl
      rw [← hp]
      have h₁ := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hab
      have h₂ := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (Nat.le_succ b)
      constructor
      · rintro (h | h)
        · exact ⟨h₁.trans_lt h.1, h.2⟩
        · exact ⟨h.1, h.2.trans h₂⟩
      · intro h
        by_cases hh : (2 : ℝ) ^ b < (p.val : ℝ)
        · exact Or.inl ⟨hh, h.2⟩
        · exact Or.inr ⟨h.1, le_of_not_gt hh⟩
    · have h : b + 1 ≤ a := by omega
      rw [Finset.Ico_eq_empty (Nat.not_lt.mpr h), Finset.biUnion_empty]
      ext p
      simp only [Finset.notMem_empty, mem_intervalPrimes, false_iff]
      exact fun hp => hp.1.not_ge (hp.2.trans (pow_le_pow_right₀ (by norm_num) h))

private theorem dyadic_mass_limit {C u v : ℝ} (hC : 0 < C) (hu : 0 < u)
    (a b : ℕ → ℕ)
    (ha : Tendsto (fun H => (a H : ℝ) / scale H C) atTop (𝓝 u))
    (hb : Tendsto (fun H => (b H : ℝ) / scale H C) atTop (𝓝 v))
    (hab : ∀ᶠ H in atTop, a H ≤ b H) (hv : 0 < v) :
    Tendsto (fun H => reciprocalMass ((Finset.Ico (a H) (b H)).biUnion binPrimes))
      atTop (𝓝 (Real.log (v / u))) := by
  have ht := scale_atTop hC
  have haTop : Tendsto (fun H => (a H : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (ht.const_mul_atTop (half_pos hu))
    filter_upwards [ht.eventually_gt_atTop 0, ha.eventually (Ioi_mem_nhds (half_lt_self hu))]
      with H hH hp
    exact ((le_div_iff₀ hH).mp hp.le)
  have hlg : Tendsto (fun H => Real.log ((2 : ℝ) ^ a H)) atTop atTop := by
    simpa only [Real.log_pow] using haTop.atTop_mul_const log_two_pos
  have hx : ∀ᶠ H in atTop, 3 ≤ (2 : ℝ) ^ a H := by
    filter_upwards [hlg.eventually_ge_atTop (Real.log 3)] with H hH
    exact (Real.log_le_log_iff (by norm_num) (by positivity)).mp hH
  have hcenter : Tendsto (fun H => Real.log
      (Real.log ((2 : ℝ) ^ b H) / Real.log ((2 : ℝ) ^ a H))) atTop (𝓝 (Real.log (v / u))) := by
    apply ((hb.div ha hu.ne').log (div_pos hv hu).ne').congr'
    filter_upwards [ht.eventually_gt_atTop 0] with H hH
    change Real.log ((b H : ℝ) / scale H C / ((a H : ℝ) / scale H C)) = _
    rw [Real.log_pow, Real.log_pow, div_div_div_cancel_right₀ hH.ne',
      mul_div_mul_right _ _ log_two_pos.ne']
  obtain ⟨K, hK, h⟩ := intervalMassBound
  let error : ℕ → ℝ := fun H => reciprocalMass (intervalPrimes ((2 : ℝ) ^ a H) ((2 : ℝ) ^ b H)) -
    Real.log (Real.log ((2 : ℝ) ^ b H) / Real.log ((2 : ℝ) ^ a H))
  have he : Tendsto error atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop (a := K) hlg)
    filter_upwards [hx, hab] with H hH habH
    exact h _ _ hH (pow_le_pow_right₀ (by norm_num) habH)
  simpa only [error, sub_add_cancel, zero_add, dyadic_union] using he.add hcenter

theorem poolMassLimit : poolMassLimitStatement := by
  intro C D hD hCD
  have hC : 0 < C := by linarith
  have h := dyadic_mass_limit hC one_pos (fun H => firstBin H C) (fun H => lastBoundary H C)
    (first_ratio hC) (last_ratio hC) ((boundaries_order hC).mono fun _ hh => hh.le)
    (by norm_num)
  rw [div_one] at h
  apply h.congr'
  filter_upwards [logHeight_atTop.eventually_gt_atTop 0] with H hH
  change _ = reciprocalMass ((bins H C).biUnion binPrimes)
  rw [bins_eq_Ico hH]

private theorem middle_eq_Ico {H : ℕ} {C : ℝ} (hL : 0 < logHeight H)
    (h : firstBin H C ≤ lastBoundary H C) :
    middleBins H C = Finset.Ico (firstBin H C + binCount H C / 3)
      (firstBin H C + (2 * binCount H C) / 3) := by
  change (bins H C).filter _ = _
  rw [bins_eq_Ico hL]
  ext i
  simp only [Finset.mem_filter, Finset.mem_Ico]
  change (firstBin H C ≤ i ∧ i < lastBoundary H C) ∧
    (firstBin H C + binCount H C / 3 ≤ i ∧ i < firstBin H C + 2 * binCount H C / 3) ↔ _
  have hn := count_eq (C := C) hL
  omega

private theorem count_div_ratio {C : ℝ} (hC : 0 < C) {D : ℝ} (hD : 1 < D)
    (hCD : D + 20 < C) (n : ℕ) :
    Tendsto (fun H => (((n * binCount H C) / 3 : ℕ) : ℝ) / scale H C)
      atTop (𝓝 ((n : ℝ) / 3)) := by
  have hc := binCountLimit C D hD hCD
  have ht := scale_atTop hC
  let err : ℕ → ℝ := fun H => (((n * binCount H C) / 3 : ℕ) : ℝ) -
    ((n : ℝ) / 3) * (binCount H C : ℝ)
  have he : Tendsto (fun H => err H / scale H C) atTop (𝓝 0) := by
    have hh := rounded_ratio ht (a := 0) (g := err) (B := 1) zero_le_one (by
      filter_upwards with H
      have h₁ : (n * binCount H C) / 3 * 3 ≤ n * binCount H C := Nat.div_mul_le_self _ _
      have h₂ : n * binCount H C < ((n * binCount H C) / 3 + 1) * 3 := by omega
      have h₁' := (Nat.cast_le (α := ℝ)).mpr h₁
      have h₂' := (Nat.cast_lt (α := ℝ)).mpr h₂
      push_cast at h₁' h₂'
      simpa only [zero_mul, sub_zero, err] using
        (abs_le.mpr ⟨by dsimp [err]; linarith, by dsimp [err]; linarith⟩ : |err H| ≤ 1))
    exact hh
  have hs := he.add (tendsto_const_nhds (x := (n : ℝ) / 3) |>.mul hc)
  rw [mul_one, zero_add] at hs
  apply hs.congr'
  filter_upwards with H
  change err H / scale H C + _ * ((binCount H C : ℝ) / scale H C) = _
  unfold err
  rw [sub_div, mul_div_assoc, sub_add_cancel]

theorem middleMassLimit : middleMassLimitStatement := by
  intro C D hD hCD
  have hC : 0 < C := by linarith
  have h₁ := (first_ratio hC).add (count_div_ratio hC hD hCD 1)
  have h₂ := (first_ratio hC).add (count_div_ratio hC hD hCD 2)
  simp only [Nat.cast_one, Nat.cast_ofNat, one_mul, ← add_div, ← Nat.cast_add] at h₁ h₂
  have h := dyadic_mass_limit hC (by norm_num) _ _ h₁ h₂
    (Filter.Eventually.of_forall fun H => by omega) (by norm_num)
  rw [show (1 + (2 : ℝ) / 3) / (1 + 1 / 3) = 5 / 4 by norm_num] at h
  apply h.congr'
  filter_upwards [logHeight_atTop.eventually_gt_atTop 0, boundaries_order hC] with H hL ho
  change _ = reciprocalMass ((middleBins H C).biUnion binPrimes)
  rw [middle_eq_Ico hL ho.le]

private theorem auxiliary_eq_interval (H : ℕ) :
    auxiliaryPrimes H = intervalPrimes (Real.exp (logHeight H ^ (1 / 5 : ℝ)))
      (Real.exp (logHeight H ^ (1 / 3 : ℝ))) := by
  ext p
  rw [memAuxiliaryPrimes, mem_intervalPrimes]
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  rw [Real.lt_log_iff_exp_lt hp, Real.log_le_iff_le_exp hp]

theorem auxiliaryMassLimit : auxiliaryMassLimitStatement := by
  obtain ⟨K, -, h⟩ := intervalMassBound
  have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num)).comp logHeight_atTop
  have he := Real.tendsto_exp_atTop.comp ht
  apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop (a := K) ht)
  filter_upwards [he.eventually_ge_atTop 3, logHeight_atTop.eventually_gt_atTop 1]
    with H hH hL
  have hL0 : 0 < logHeight H := by linarith
  have hxy : logHeight H ^ (1 / 5 : ℝ) ≤ logHeight H ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
  have hh := h (Real.exp (logHeight H ^ (1 / 5 : ℝ)))
    (Real.exp (logHeight H ^ (1 / 3 : ℝ))) hH (Real.exp_le_exp.mpr hxy)
  rw [Real.log_exp, Real.log_exp, Real.log_div (Real.rpow_pos_of_pos hL0 _).ne'
    (Real.rpow_pos_of_pos hL0 _).ne', Real.log_rpow hL0, Real.log_rpow hL0,
    ← auxiliary_eq_interval] at hh
  rw [show (1 / 3 : ℝ) * Real.log (logHeight H) - 1 / 5 * Real.log (logHeight H) =
    (2 / 15 : ℝ) * logLogHeight H by change _ = (2 / 15 : ℝ) * Real.log (logHeight H); ring] at hh
  exact hh

private theorem log_factor_error {x : ℝ} (hx : 0 ≤ x) (hhalf : x ≤ 1 / 2) :
    |Real.log (1 - x) + x| ≤ 2 * x ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x)
    (show |x| < 1 by rw [abs_of_nonneg hx]; linarith) 1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one,
    abs_of_nonneg hx, add_comm x] at h
  refine h.trans ((div_le_iff₀ (show 0 < 1 - x by linarith)).mpr ?_)
  calc
    x ^ 2 = x ^ 2 * 1 := by ring
    _ ≤ x ^ 2 * (2 * (1 - x)) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg x)
    _ = _ := by ring

theorem poolProductLimit : poolProductLimitStatement := by
  intro C D hD hCD
  have hC : 0 < C := by linarith
  let P : ℕ → ℝ := fun H => ∏ p ∈ pool H C, (1 - (p.val : ℝ)⁻¹)
  let E : ℕ → ℝ := fun H => Real.log (P H) + reciprocalMass (pool H C)
  have hhalf : ∀ p : Nat.Primes, (p.val : ℝ)⁻¹ ≤ 1 / 2 := by
    intro p
    have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
    simpa only [one_div] using inv_anti₀ (show (0 : ℝ) < 2 by norm_num) hp
  have hpos : ∀ p : Nat.Primes, 0 < 1 - (p.val : ℝ)⁻¹ := fun p => by linarith [hhalf p]
  have hmass := poolMassLimit C D hD hCD
  have hpow := (tendsto_rpow_atTop hC).comp logHeight_atTop
  have hupper : Tendsto (fun H => (2 * reciprocalMass (pool H C)) / logHeight H ^ C)
      atTop (𝓝 0) := (tendsto_const_nhds.mul hmass).div_atTop hpow
  have herr : Tendsto E atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hupper
    filter_upwards [hpow.eventually_gt_atTop 0] with H hh
    change 0 < logHeight H ^ C at hh
    rw [Real.norm_eq_abs]
    unfold E P reciprocalMass
    rw [Real.log_prod (fun p _ => (hpos p).ne'), ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ p ∈ pool H C, |Real.log (1 - (p.val : ℝ)⁻¹) + (p.val : ℝ)⁻¹| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ pool H C, (2 / logHeight H ^ C) * (p.val : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro p hp
        have hn : 0 ≤ (p.val : ℝ)⁻¹ := by positivity
        have hi := inv_anti₀ hh (pool_bounds hp).1.le
        refine (log_factor_error hn (hhalf p)).trans ?_
        calc
          _ = (2 * (p.val : ℝ)⁻¹) * (p.val : ℝ)⁻¹ := by ring
          _ ≤ (2 / logHeight H ^ C) * (p.val : ℝ)⁻¹ := by
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num)) hn
      _ = (2 * ∑ p ∈ pool H C, (p.val : ℝ)⁻¹) / logHeight H ^ C := by
        rw [← Finset.mul_sum]
        ring
  have hlog := herr.sub hmass
  simp only [E, add_sub_cancel_right, zero_sub] at hlog
  have hh := Real.continuous_exp.continuousAt.tendsto.comp hlog
  change Tendsto (fun H => Real.exp (Real.log (P H))) atTop (𝓝 (Real.exp (-Real.log 2))) at hh
  rw [Real.exp_neg, Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← one_div] at hh
  apply hh.congr'
  exact Filter.Eventually.of_forall fun H =>
    Real.exp_log (Finset.prod_pos fun p _ => hpos p)

private theorem log_lt_rpow_eventually {r : ℝ} (hr : 0 < r) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ H : ℕ in atTop, A * logLogHeight H < logHeight H ^ r := by
  have h := (isLittleO_log_rpow_atTop hr).bound (c := 1 / (2 * A)) (by positivity)
  have h' := logHeight_atTop.eventually h
  filter_upwards [h', logHeight_atTop.eventually_gt_atTop 1] with H hH hL
  change ‖logLogHeight H‖ ≤ 1 / (2 * A) * ‖logHeight H ^ r‖ at hH
  have hlog : 0 ≤ logLogHeight H := Real.log_nonneg hL.le
  have hp : 0 < logHeight H ^ r := Real.rpow_pos_of_pos (by linarith) _
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hp.le] at hH
  have ht := mul_le_mul_of_nonneg_left hH (show 0 ≤ 2 * A by positivity)
  rw [← mul_assoc, mul_one_div_cancel (show 2 * A ≠ 0 by positivity), one_mul] at ht
  linarith

theorem separatedPrimes : separatedPrimesStatement := by
  intro C D hD hCD F
  classical
  have hC : 0 < C := by linarith
  let B : ℕ := F.sup fun p => p.val
  filter_upwards [logHeight_atTop.eventually_gt_atTop 1,
    log_lt_rpow_eventually (r := 1 / 5) (by norm_num) (A := 2 * C) (by positivity),
    ((tendsto_rpow_atTop hC).comp logHeight_atTop).eventually_gt_atTop (B : ℝ),
    (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num)).comp
      logHeight_atTop)).eventually_gt_atTop (B : ℝ)] with H hL hsep hpool haux
  have hL0 : 0 < logHeight H := by linarith
  have hH : 0 < (H : ℝ) := by
    by_contra! hh
    have hzero : (H : ℝ) = 0 := le_antisymm hh (by positivity)
    have hlog : logHeight H = 0 := by rw [show logHeight H = Real.log (H : ℝ) by rfl, hzero, Real.log_zero]
    linarith
  change (B : ℝ) < Real.exp (logHeight H ^ (1 / 5 : ℝ)) at haux
  have aux_bounds (p : Nat.Primes) (hp : p ∈ auxiliaryPrimes H) :=
    (mem_intervalPrimes _ _ p).mp (auxiliary_eq_interval H ▸ hp)
  refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_, ?_⟩
  · intro p hp ha
    have hpos : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
    have hl := Real.log_le_log hpos (pool_bounds hp).2
    rw [Real.log_rpow hL0] at hl
    exact ((memAuxiliaryPrimes H p).mp ha).1.not_ge (hl.trans hsep.le)
  · intro p hp hf
    have hB : (p.val : ℝ) ≤ B := by exact_mod_cast (Finset.le_sup (f := fun p : Nat.Primes => p.val) hf)
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hB.not_gt (hpool.trans (pool_bounds hp).1)
    · exact hB.not_gt (haux.trans (aux_bounds p hp).1)
  · intro p hp
    have hpos : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
    have ha : logHeight H ^ (1 / 5 : ℝ) ≤ logHeight H := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hL.le (show (1 / 5 : ℝ) ≤ 1 by norm_num)
    have hb : logHeight H ^ (1 / 3 : ℝ) ≤ logHeight H := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hL.le (show (1 / 3 : ℝ) ≤ 1 by norm_num)
    apply (Nat.cast_le (α := ℝ)).mp
    apply (Real.log_le_log_iff hpos hH).mp
    change Real.log (p.val : ℝ) ≤ logHeight H
    rcases Finset.mem_union.mp hp with hp | hp
    · have hl := Real.log_le_log hpos (pool_bounds hp).2
      rw [Real.log_rpow hL0] at hl
      exact (hl.trans hsep.le).trans ha
    · exact ((memAuxiliaryPrimes H p).mp hp).2.trans hb

private theorem auxiliaryFactors_nonempty :
    ∀ᶠ H : ℕ in atTop, (auxiliaryFactors H).Nonempty := by
  have hmass : ∀ᶠ H : ℕ in atTop, 1 ≤ reciprocalMass (auxiliaryPrimes H) := by
    filter_upwards [auxiliaryMassLimit.eventually (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)),
      logLogHeight_atTop.eventually_ge_atTop 15] with H he hH
    linarith
  filter_upwards [hmass,
    log_lt_rpow_eventually (r := 1 / 5) (by norm_num) (A := 1 / 4) (by norm_num),
    logHeight_atTop.eventually_gt_atTop 1] with H hm hl hL
  have hL0 : 0 < logHeight H := by linarith
  let x : ℝ := logHeight H ^ (1 / 4 : ℝ)
  have hx : 0 < x := Real.rpow_pos_of_pos hL0 _
  have hp (p : Nat.Primes) (h : p ∈ auxiliaryPrimes H) : x ≤ (p.val : ℝ) := by
    have hpos : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
    apply (Real.log_le_log_iff hx hpos).mp
    change Real.log (logHeight H ^ (1 / 4 : ℝ)) ≤ _
    rw [Real.log_rpow hL0]
    exact (hl.trans ((memAuxiliaryPrimes H p).mp h).1).le
  have hs : reciprocalMass (auxiliaryPrimes H) ≤ ((auxiliaryPrimes H).card : ℝ) / x := by
    unfold reciprocalMass
    rw [div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun p h => inv_anti₀ hx (hp p h)
  have hcard : x ≤ ((auxiliaryPrimes H).card : ℝ) := by
    simpa only [one_mul] using (le_div_iff₀ hx).mp (hm.trans hs)
  change (((auxiliaryPrimes H).powersetCard (auxiliaryCount H)).image _).Nonempty
  apply Finset.Nonempty.image
  apply Finset.powersetCard_nonempty.mpr
  exact Nat.floor_le_of_le hcard

theorem validDraws : validDrawsStatement := by
  intro C D hD hCD
  have hC : 0 < C := by linarith
  obtain ⟨c, K, hc, _, h⟩ := binSizeBounds
  filter_upwards [logHeight_atTop.eventually_gt_atTop 1, boundaries_order hC, h C D hD hCD,
    auxiliaryFactors_nonempty] with H hL hb hn hd
  have hL0 : 0 < logHeight H := by linarith
  have hb' : (bins H C).Nonempty := by
    rw [bins_eq_Ico hL0]
    exact ⟨firstBin H C, Finset.mem_Ico.mpr ⟨le_rfl, hb⟩⟩
  have hp : ∀ i ∈ bins H C, (binPrimes i).Nonempty := by
    intro i hi
    have hi0 : 0 < Real.log ((2 : ℝ) ^ i) :=
      (mul_pos hC (Real.log_pos hL)).trans_le (bin_log_bounds hL0 hi).1
    have hpos : 0 < (binSize i : ℝ) :=
      (show 0 < c * ((2 : ℝ) ^ i / Real.log ((2 : ℝ) ^ i)) by positivity).trans_le (hn i hi).1
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  have hw := markProbability_mem_Icc hL.le hD
  exact ⟨hb', hp, hd, stepLawProbability H C hb' hp,
    fun j => multiplierLawProbability H C j hb' hp, auxiliaryLawProbability H hd,
    singleMarkLawProbability H D hw, fun _ => jointLawProbability hb' hp hd hw⟩

private theorem walkLength_bound {H : ℕ} {C : ℝ} (hL : 1 < logHeight H) (hC : 0 < C) :
    (walkLength H C : ℝ) * (C * logLogHeight H) ≤ (1 / 100000 : ℝ) * logHeight H := by
  have hT : 0 < C * logLogHeight H := mul_pos hC (Real.log_pos hL)
  let x : ℝ := (1 / 100000 : ℝ) * logHeight H / (4 * (C * logLogHeight H))
  have hx : 0 ≤ x := div_nonneg (by positivity) (by positivity)
  have hfl := (le_div_iff₀ (show 0 < 4 * (C * logLogHeight H) by positivity)).mp (Nat.floor_le hx)
  have he : walkLength H C = 4 * ⌊x⌋₊ := by
    unfold x walkLength CodingDrawsSpec.walkLength
    rw [mul_assoc]
  rw [he, Nat.cast_mul, Nat.cast_ofNat]
  linarith

private def scaledSize (H : ℕ) (C : ℝ) (i : ℕ) : ℝ :=
  (binSize i : ℝ) * (C * logLogHeight H) / (2 : ℝ) ^ i

private theorem scaledSize_bounds :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ C D : ℝ, 1 < D → D + 20 < C →
        ∀ᶠ H : ℕ in atTop, ∀ i ∈ bins H C, c ≤ scaledSize H C i ∧ scaledSize H C i ≤ K := by
  obtain ⟨c, K, hc, hK, hb⟩ := binSizeBounds
  refine ⟨c / 2, K, by positivity, hK, fun C D hD hCD => ?_⟩
  have hC : 0 < C := by linarith
  filter_upwards [hb C D hD hCD, logHeight_atTop.eventually_gt_atTop 1] with H hB hL i hi
  obtain ⟨hl, hu⟩ := bin_log_bounds (show 0 < logHeight H by linarith) hi
  have hT : 0 < C * logLogHeight H := mul_pos hC (Real.log_pos hL)
  have hX : 0 < (2 : ℝ) ^ i := by positivity
  have hlog : 0 < Real.log ((2 : ℝ) ^ i) := hT.trans_le hl
  have hu' : Real.log ((2 : ℝ) ^ i) ≤ 2 * (C * logLogHeight H) := by
    have hm : (2 : ℝ) ^ i ≤ 2 ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ i)
    linarith [Real.log_le_log hX hm]
  obtain ⟨hlo, hhi⟩ := hB i hi
  have h₁ : (c / 2) * (2 : ℝ) ^ i ≤ (binSize i : ℝ) * (C * logLogHeight H) := by
    have hh := (le_div_iff₀ hlog).2
      (show ((2 : ℝ) ^ i / (2 * (C * logLogHeight H))) * Real.log ((2 : ℝ) ^ i) ≤ (2 : ℝ) ^ i by
        calc
          _ ≤ ((2 : ℝ) ^ i / (2 * (C * logLogHeight H))) * (2 * (C * logLogHeight H)) :=
            mul_le_mul_of_nonneg_left hu' (by positivity)
          _ = _ := div_mul_cancel₀ _ (by positivity))
    have hm := (mul_le_mul_of_nonneg_left hh hc.le).trans hlo
    rw [← mul_div_assoc] at hm
    have hp := (div_le_iff₀ (show 0 < 2 * (C * logLogHeight H) by positivity)).mp hm
    linarith
  have h₂ : (binSize i : ℝ) * (C * logLogHeight H) ≤ K * (2 : ℝ) ^ i := by
    calc
      _ ≤ (K * ((2 : ℝ) ^ i / Real.log ((2 : ℝ) ^ i))) * Real.log ((2 : ℝ) ^ i) :=
        mul_le_mul hhi hl hT.le (by positivity)
      _ = _ := by rw [mul_assoc, div_mul_cancel₀ _ hlog.ne']
  exact ⟨(le_div_iff₀ hX).mpr h₁, (div_le_iff₀ hX).mpr h₂⟩

private theorem scaledSize_mul_bounds {H : ℕ} {C c K : ℝ} {i : ℕ}
    (h : c ≤ scaledSize H C i ∧ scaledSize H C i ≤ K) :
    c * (2 : ℝ) ^ i ≤ (binSize i : ℝ) * (C * logLogHeight H) ∧
      (binSize i : ℝ) * (C * logLogHeight H) ≤ K * (2 : ℝ) ^ i :=
  ⟨(le_div_iff₀ (by positivity)).mp h.1, (div_le_iff₀ (by positivity)).mp h.2⟩

theorem binsOutgrowWalk : binsOutgrowWalkStatement := by
  intro C D hD hCD A
  have hC : 2 ≤ C := by linarith
  obtain ⟨c, K, hc, _, h⟩ := scaledSize_bounds
  filter_upwards [logHeight_atTop.eventually_gt_atTop (max 1 (|A| / c)), h C D hD hCD]
    with H hL hh i hi
  have hL1 : 1 < logHeight H := lt_of_le_of_lt (le_max_left _ _) hL
  have hT : 0 < C * logLogHeight H := mul_pos (by linarith) (Real.log_pos hL1)
  have h₂ : logHeight H ^ 2 ≤ (2 : ℝ) ^ i := by
    have h' := Real.rpow_le_rpow_of_exponent_le hL1.le hC
    rw [Real.rpow_two] at h'
    exact h'.trans (memBins H C i |>.mp hi).1
  have hA : |A| < c * logHeight H := by
    have hh := lt_of_le_of_lt (le_max_right 1 (|A| / c)) hL
    simpa only [mul_comm c] using (div_lt_iff₀ hc).mp hh
  have hw := walkLength_bound hL1 (show 0 < C by linarith)
  have hs := (scaledSize_mul_bounds (hh i hi)).1
  apply (mul_lt_mul_iff_left₀ hT).mp
  calc
    _ ≤ |A| * ((walkLength H C : ℝ) * (C * logLogHeight H)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |A| * logHeight H :=
      mul_le_mul_of_nonneg_left (hw.trans (by linarith)) (abs_nonneg _)
    _ < c * logHeight H ^ 2 := by
      rw [pow_two, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hA (by linarith)
    _ ≤ _ := (mul_le_mul_of_nonneg_left h₂ hc.le).trans hs

theorem primeDrawBound : primeDrawBoundStatement := by
  obtain ⟨c, K, hc, _, h⟩ := scaledSize_bounds
  refine ⟨4 * Real.log 2 / c, by positivity, fun C D hD hCD => ?_⟩
  have hC : 0 < C := by linarith
  filter_upwards [(binCountLimit C D hD hCD).eventually
    (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
    h C D hD hCD, logHeight_atTop.eventually_gt_atTop 1] with H hj hB hL i hi p hp
  have hT : 0 < C * logLogHeight H := mul_pos hC (Real.log_pos hL)
  change 1 / 2 < (binCount H C : ℝ) / ((C * logLogHeight H) / Real.log 2) at hj
  have hJ : C * logLogHeight H ≤ 2 * Real.log 2 * (binCount H C : ℝ) := by
    have hh := (lt_div_iff₀ (div_pos hT log_two_pos)).mp hj
    rw [← mul_div_assoc] at hh
    have hn := (div_lt_iff₀ log_two_pos).mp hh
    linarith
  have hs := (scaledSize_mul_bounds (hB i hi)).1
  have hX : 0 < (2 : ℝ) ^ i := by positivity
  have hn : 0 < (binSize i : ℝ) := pos_of_mul_pos_left ((mul_pos hc hX).trans_le hs) hT.le
  have hj0 : 0 < (binCount H C : ℝ) := by
    exact pos_of_mul_pos_right (hT.trans_le hJ) (by positivity)
  obtain ⟨_, hp'⟩ := memBinPrimes i p |>.mp hp
  have hpu : (p.val : ℝ) ≤ 2 * (2 : ℝ) ^ i := by rw [← pow_succ']; exact_mod_cast hp'
  apply (div_le_iff₀ (mul_pos hj0 hn)).mpr
  have hs' : (2 : ℝ) ^ i ≤ (binSize i : ℝ) * (C * logLogHeight H) / c :=
    (le_div_iff₀ hc).mpr (by simpa only [mul_comm c] using hs)
  calc
      (p.val : ℝ) ≤ 2 * (2 : ℝ) ^ i := hpu
      _ ≤ 2 * ((binSize i : ℝ) * (C * logLogHeight H) / c) :=
        mul_le_mul_of_nonneg_left hs' (by norm_num)
      _ ≤ 2 * ((binSize i : ℝ) * (2 * Real.log 2 * (binCount H C : ℝ)) / c) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJ hn.le) hc.le) (by norm_num)
      _ = _ := by ring

private theorem matched_prime_products {i j k l : ℕ} (he : i + j = k + l)
    {p q r s : Nat.Primes} (hp : p ∈ binPrimes i) (hq : q ∈ binPrimes j)
    (hr : r ∈ binPrimes k) (hs : s ∈ binPrimes l) :
    1 / 4 ≤ ((p.val : ℝ) * q.val) / ((r.val : ℝ) * s.val) ∧
      ((p.val : ℝ) * q.val) / ((r.val : ℝ) * s.val) ≤ 4 := by
  have hbounds {i : ℕ} {p : Nat.Primes} (h : p ∈ binPrimes i) :
      (2 : ℝ) ^ i ≤ p.val ∧ (p.val : ℝ) ≤ 2 * (2 : ℝ) ^ i := by
    obtain ⟨ha, hb⟩ := memBinPrimes i p |>.mp h
    exact ⟨by exact_mod_cast ha.le, by rw [← pow_succ']; exact_mod_cast hb⟩
  have hprod {i j : ℕ} {p q : Nat.Primes} (hp : p ∈ binPrimes i) (hq : q ∈ binPrimes j) :
      (2 : ℝ) ^ (i + j) ≤ (p.val : ℝ) * q.val ∧
        (p.val : ℝ) * q.val ≤ 4 * (2 : ℝ) ^ (i + j) := by
    obtain ⟨hpl, hpu⟩ := hbounds hp
    obtain ⟨hql, hqu⟩ := hbounds hq
    rw [pow_add]
    refine ⟨mul_le_mul hpl hql (by positivity) (by positivity), ?_⟩
    calc
      _ ≤ (2 * (2 : ℝ) ^ i) * (2 * (2 : ℝ) ^ j) :=
        mul_le_mul hpu hqu (by positivity) (by positivity)
      _ = _ := by ring
  obtain ⟨hpl, hpu⟩ := hprod hp hq
  obtain ⟨hrl, hru⟩ := hprod hr hs
  rw [← he] at hrl hru
  have hpos : 0 < (r.val : ℝ) * s.val := by
    have h₁ : 0 < (r.val : ℝ) := by exact_mod_cast r.property.pos
    have h₂ : 0 < (s.val : ℝ) := by exact_mod_cast s.property.pos
    positivity
  constructor
  · apply (le_div_iff₀ hpos).mpr
    linarith
  · apply (div_le_iff₀ hpos).mpr
    linarith

theorem pairComparison : pairComparisonStatement := by
  obtain ⟨c, K, hc, hK, h⟩ := scaledSize_bounds
  refine ⟨K ^ 2 / c ^ 2, by positivity, fun C D hD hCD => ?_⟩
  have hC : 0 < C := by linarith
  filter_upwards [h C D hD hCD, logHeight_atTop.eventually_gt_atTop 1]
    with H hh hH i hi j hj k hk l hl he
  refine ⟨?_, fun _ hp _ hq _ hr _ hs => matched_prime_products he hp hq hr hs⟩
  let T := C * logLogHeight H
  have hT : 0 < T := mul_pos hC (Real.log_pos hH)
  have hpair {i j : ℕ} (hi : i ∈ bins H C) (hj : j ∈ bins H C) :
      c ^ 2 * (2 : ℝ) ^ (i + j) ≤ ((binSize i : ℝ) * binSize j) * T ^ 2 ∧
      ((binSize i : ℝ) * binSize j) * T ^ 2 ≤ K ^ 2 * (2 : ℝ) ^ (i + j) := by
    obtain ⟨hil, hiu⟩ := scaledSize_mul_bounds (hh i hi)
    obtain ⟨hjl, hju⟩ := scaledSize_mul_bounds (hh j hj)
    change _ ≤ (binSize i : ℝ) * T at hil
    change _ ≤ (binSize j : ℝ) * T at hjl
    change (binSize i : ℝ) * T ≤ _ at hiu
    change (binSize j : ℝ) * T ≤ _ at hju
    constructor
    · calc
        _ = (c * (2 : ℝ) ^ i) * (c * (2 : ℝ) ^ j) := by rw [pow_add]; ring
        _ ≤ ((binSize i : ℝ) * T) * ((binSize j : ℝ) * T) :=
          mul_le_mul hil hjl (by positivity) (by positivity)
        _ = _ := by ring
    · calc
        _ = ((binSize i : ℝ) * T) * ((binSize j : ℝ) * T) := by ring
        _ ≤ (K * (2 : ℝ) ^ i) * (K * (2 : ℝ) ^ j) :=
          mul_le_mul hiu hju (by positivity) (by positivity)
        _ = _ := by rw [pow_add]; ring
  have hab := (hpair hi hj).2
  have hcd := (hpair hk hl).1
  rw [he] at hab
  apply (mul_le_mul_iff_left₀ (show 0 < T ^ 2 by positivity)).mp
  calc
    _ ≤ K ^ 2 * (2 : ℝ) ^ (k + l) := hab
    _ = (K ^ 2 / c ^ 2) * (c ^ 2 * (2 : ℝ) ^ (k + l)) := by field_simp
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcd (by positivity)

private theorem auxiliary_log_bound {H d : ℕ} (hL : 0 < logHeight H)
    (hd : d ∈ auxiliaryFactors H) :
    0 < (d : ℝ) ∧ Real.log (d : ℝ) ≤ logHeight H ^ (7 / 12 : ℝ) := by
  classical
  change d ∈ ((auxiliaryPrimes H).powersetCard (auxiliaryCount H)).image
    (fun s => ∏ p ∈ s, p.val) at hd
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
  have hp : ∀ p : Nat.Primes, 0 < (p.val : ℝ) := fun p => by exact_mod_cast p.property.pos
  rw [Nat.cast_prod]
  refine ⟨Finset.prod_pos (fun p _ => hp p), ?_⟩
  rw [Real.log_prod (fun p _ => (hp p).ne')]
  calc
    _ ≤ ∑ _p ∈ s, logHeight H ^ (1 / 3 : ℝ) :=
      Finset.sum_le_sum fun p hp' => ((memAuxiliaryPrimes H p).mp (hsub hp')).2
    _ = (auxiliaryCount H : ℝ) * logHeight H ^ (1 / 3 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ logHeight H ^ (1 / 4 : ℝ) * logHeight H ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg hL.le _)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hL]; norm_num

private theorem multiplier_log_bound {H b : ℕ} {C : ℝ}
    (hL : 1 < logHeight H) (hC : 0 < C) (hb : AdmissibleMultiplier H C b) :
    0 < (b : ℝ) ∧ Real.log (b : ℝ) ≤ (2 / 100000 : ℝ) * logHeight H := by
  classical
  obtain ⟨j, hj, steps, rfl⟩ := hb
  rw [Nat.cast_prod]
  have hp (t : Fin j) : 0 < ((steps t).val.val : ℝ) := by
    exact_mod_cast (steps t).val.property.pos
  refine ⟨Finset.prod_pos (fun t _ => hp t), ?_⟩
  rw [Real.log_prod fun t _ => (hp t).ne']
  have hL0 : 0 < logHeight H := by linarith
  have hT : 0 ≤ C * logLogHeight H := mul_nonneg hC.le (Real.log_nonneg hL.le)
  have hw := walkLength_bound hL hC
  calc
    _ ≤ ∑ _t : Fin j, 2 * (C * logLogHeight H) := by
      apply Finset.sum_le_sum
      intro t _
      have hh := Real.log_le_log (hp t) (pool_bounds (steps t).property).2
      rw [Real.log_rpow hL0] at hh
      exact hh.trans_eq (by change 2 * C * logLogHeight H = _; ring)
    _ = (j : ℝ) * (2 * (C * logLogHeight H)) := by simp [nsmul_eq_mul]
    _ ≤ (walkLength H C : ℝ) * (2 * (C * logLogHeight H)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
    _ ≤ _ := by linarith

theorem multiplierSizes : multiplierSizesStatement := by
  intro C D hD hCD
  have hC : 0 < C := by linarith
  have hpow := tendsto_rpow_neg_atTop (show (0 : ℝ) < 5 / 12 by norm_num)
  filter_upwards [logHeight_atTop.eventually_gt_atTop 1,
    (hpow.comp logHeight_atTop).eventually (Iio_mem_nhds (show (0 : ℝ) < 0.0008 by norm_num))]
    with H hL hr
  have hL0 : 0 < logHeight H := by linarith
  have hH : 0 < (H : ℝ) := by
    have hh := (Real.log_pos_iff (show 0 ≤ (H : ℝ) by positivity)).mp hL0
    linarith
  have herr : logHeight H ^ (7 / 12 : ℝ) ≤ (0.0008 : ℝ) * logHeight H := by
    change logHeight H ^ (-(5 / 12 : ℝ)) < (0.0008 : ℝ) at hr
    have hm := mul_le_mul_of_nonneg_right hr.le hL0.le
    calc
      logHeight H ^ (7 / 12 : ℝ) = logHeight H ^ (-(5 / 12 : ℝ)) * logHeight H := by
        rw [show (7 / 12 : ℝ) = -(5 / 12) + 1 by norm_num, Real.rpow_add hL0, Real.rpow_one]
      _ ≤ _ := hm
  refine ⟨fun d hd => (auxiliary_log_bound hL0 hd).2, ?_, ?_⟩
  · intro b hb
    obtain ⟨hp, hl⟩ := multiplier_log_bound hL hC hb
    apply (Real.log_le_log_iff hp (Real.rpow_pos_of_pos hH _)).mp
    rw [Real.log_rpow hH]
    change Real.log (b : ℝ) ≤ (0.0002 : ℝ) * logHeight H
    linarith
  · intro b hb d hd
    obtain ⟨hbp, hbl⟩ := multiplier_log_bound hL hC hb
    obtain ⟨hdp, hdl⟩ := auxiliary_log_bound hL0 hd
    apply (Real.log_le_log_iff (mul_pos hbp hdp) (Real.rpow_pos_of_pos hH _)).mp
    rw [Real.log_mul hbp.ne' hdp.ne', Real.log_rpow hH]
    change Real.log (b : ℝ) + Real.log (d : ℝ) ≤ (0.001 : ℝ) * logHeight H
    linarith

end

end OrdinaryV89.CodingBins
