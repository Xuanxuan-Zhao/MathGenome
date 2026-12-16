import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.CommonCentre
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.WordAverage
import Mathlib.Algebra.BigOperators.Intervals

import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.Annulus
open Filter Finset OrdinaryV89
open LocalUniformity (finiteAverage)
open LocalUniformity.CubeSpec (intervalGowers)
open scoped Topology BigOperators

namespace ShiftLimits.Mixing.CommonCentre

open NonzeroModelSpec (scale)
open CommonCentreSpec (subintervalMean prefixCubeAverage)

noncomputable section

private theorem scale_tendsto {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {t : ℝ} (ht : 0 < t) : Tendsto (fun j ↦ scale t (N j)) atTop atTop :=
  tendsto_nat_floor_atTop.comp <|
    (tendsto_const_mul_atTop_of_pos ht).2 (tendsto_natCast_atTop_atTop.comp hN)

private theorem scale_le (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (scale t n : ℝ) ≤ t * n :=
  Nat.floor_le (by positivity)

private theorem lt_scale_add_one (t : ℝ) (n : ℕ) :
    t * n < (scale t n : ℝ) + 1 :=
  Nat.lt_floor_add_one _

private theorem norm_expect_le_bound {E : Type*} [RCLike E]
    {ι : Type*} (S : Finset ι) (b : ι → E) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ i ∈ S, ‖b i‖ ≤ B) :
    ‖𝔼 i ∈ S, b i‖ ≤ B := by
  obtain rfl | hS := S.eq_empty_or_nonempty
  · simpa using hB
  exact (RCLike.norm_expect_le (K := E)).trans ((expect_le_expect hb).trans (expect_const hS B).le)

private theorem annulus_mean_eq (X : ℕ) (b : ArithmeticSequence) :
    SmallPrimeModel.intervalMean (X : ℝ) b = subintervalMean X (2 * X) b := by
  have hcard : (Ioc X (2 * X)).card = X := by rw [Nat.card_Ioc]; omega
  have hfloor : ⌊2 * (X : ℝ)⌋₊ = 2 * X := by exact_mod_cast Nat.floor_natCast (R := ℝ) (2 * X)
  simp [SmallPrimeModel.intervalMean, subintervalMean, finiteAverage,
    expect_eq_sum_div_card, hfloor, hcard]

private theorem norm_annulus_mean (X : ℕ) (a : Phase) :
    ‖SmallPrimeModel.intervalMean (X : ℝ) a.toArithmeticSequence‖ ≤ 1 := by
  rw [annulus_mean_eq]
  exact norm_expect_le_bound _ _ zero_le_one (fun n _ ↦ (Circle.norm_coe (a n)).le)

private theorem norm_prefix_mean (X : ℕ) (a : Phase) :
    ‖Phase.mean X a.toArithmeticSequence‖ ≤ 1 := by
  have heq : Phase.mean X a.toArithmeticSequence = 𝔼 n ∈ Icc 1 X, a.toArithmeticSequence n := by
    simp [Phase.mean, expect_eq_sum_div_card, Nat.card_Icc]
  rw [heq]
  exact norm_expect_le_bound _ _ zero_le_one (fun n _ ↦ (Circle.norm_coe (a n)).le)

private theorem word_nonneg {s m : ℕ} (hs : 0 < s) (b : ArithmeticSequence) (u : ℕ) :
    0 ≤ A s m b u :=
  (AffineCubeNorm.intervalSeminorm (blockInterval m) hs).1.1 _

private theorem word_le {s m : ℕ} (hs : 0 < s) (b : ArithmeticSequence) (u : ℕ)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ n, ‖b n‖ ≤ B) : A s m b u ≤ B := by
  let w : IntegerSequence := fun i ↦ zeroExtend b ((u : ℤ) + i)
  have hw (i : ℤ) : ‖w i‖ ≤ B := by
    by_cases h : 0 < (u : ℤ) + i
    · simpa [w, zeroExtend, LocalUniformity.zeroExtend, h] using hb ((u : ℤ) + i).toNat
    · simpa [w, zeroExtend, LocalUniformity.zeroExtend, h] using hB
  change intervalGowers s (blockInterval m) w ≤ B
  obtain rfl | hpos := hB.eq_or_lt
  · have : w = 0 := funext fun i ↦ norm_le_zero_iff.mp (hw i)
    rw [this, (AffineCubeNorm.intervalSeminorm (blockInterval m) hs).1.2.1]
  have h := (AffineCubeCs.intervalGowers_bounds (blockInterval m)
    ((↑B⁻¹ : ℂ) • w) hs (fun i _ ↦ by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      exact (mul_le_mul_of_nonneg_left (hw i) (inv_nonneg.mpr hpos.le)).trans
        (by simp [ne_of_gt hpos]))).2
  rw [(AffineCubeNorm.intervalSeminorm (blockInterval m) hs).1.2.2.1,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_le_iff₀ hpos, mul_one] at h
  exact h

private theorem word_add_le {s m : ℕ} (hs : 0 < s) (b c : ArithmeticSequence) (u : ℕ) :
    A s m (fun n ↦ b n + c n) u ≤ A s m b u + A s m c u := by
  have heq : (fun i : ℤ ↦ zeroExtend (fun n ↦ b n + c n) ((u : ℤ) + i)) =
      (fun i : ℤ ↦ zeroExtend b ((u : ℤ) + i)) +
      (fun i : ℤ ↦ zeroExtend c ((u : ℤ) + i)) := by
    ext i
    by_cases h : 0 < (u : ℤ) + i <;> simp [zeroExtend, LocalUniformity.zeroExtend, h]
  unfold A blockGowers
  rw [heq]
  exact (AffineCubeNorm.intervalSeminorm (blockInterval m) hs).1.2.2.2.1 _ _

private theorem sum_range_translate {E : Type*} [AddCommMonoid E]
    (g : ℕ → E) (l r : ℕ) :
    (∑ i ∈ range (r - l), g (l + 1 + i)) = ∑ i ∈ Ioc l r, g i := by
  apply sum_bij (fun i _ ↦ l + 1 + i)
  · intro i hi
    rw [mem_range] at hi
    exact mem_Ioc.mpr (by omega)
  · intros
    omega
  · intro i hi
    rw [mem_Ioc] at hi
    exact ⟨i - (l + 1), mem_range.mpr (by omega), by omega⟩
  · intros
    rfl

private theorem subinterval_estimate {s m X l r : ℕ} (hs : 0 < s) (hm : 0 < m)
    (hX : 0 < X) (hl : X ≤ l) (hr : r ≤ 2 * X) {η : ℝ} (hη : 0 < η)
    (hlen : η * (X : ℝ) ≤ ((r - l : ℕ) : ℝ))
    (a : Phase) {K : ℝ} (hK : 0 < K)
    (hword : ∀ (a : ℤ) (n m : ℕ), 0 < n → 0 < m → ∀ (f : IntegerSequence) (B : ℝ),
      0 ≤ B → (∀ k ∈ range (n + m - 1), ‖f (a + (k : ℤ))‖ ≤ B) →
      ‖finiteAverage (range n) (fun i => f (a + (i : ℤ)))‖ ≤
        K * finiteAverage (range n) (fun i =>
          blockGowers s m (fun j => f (a + (i : ℤ) + j))) +
        (2 * ((m - 1 : ℕ) : ℝ) / (n : ℝ)) * B) :
    ‖subintervalMean l r a.toArithmeticSequence -
      SmallPrimeModel.intervalMean (X : ℝ) a.toArithmeticSequence‖ ≤
      K * dyadicCubeAverage s m
        (fun n ↦ a.toArithmeticSequence n -
          SmallPrimeModel.intervalMean (X : ℝ) a.toArithmeticSequence) (X : ℝ) / η +
      (4 * ((m - 1 : ℕ) : ℝ)) / (η * (X : ℝ)) := by
  let c := SmallPrimeModel.intervalMean (X : ℝ) a.toArithmeticSequence
  let b : ArithmeticSequence := fun n ↦ a.toArithmeticSequence n - c
  have hlen' : (0 : ℝ) < ((r - l : ℕ) : ℝ) := (mul_pos hη (by positivity)).trans_le hlen
  have hlenNat : 0 < r - l := by exact_mod_cast hlen'
  have hb (n : ℤ) : ‖zeroExtend b n‖ ≤ 2 := by
    by_cases hn : 0 < n
    · rw [zeroExtend_positive _ _ hn]
      exact (norm_sub_le _ _).trans
        (by dsimp [b, Phase.toArithmeticSequence]; rw [Circle.norm_coe]; linarith [norm_annulus_mean X a])
    · simp [zeroExtend, LocalUniformity.zeroExtend, hn]
  have h := hword ((l + 1 : ℕ) : ℤ) (r - l) m hlenNat hm (zeroExtend b) 2
    (by norm_num) (fun k _ ↦ hb _)
  have heq (i : ℕ) : zeroExtend b (((l + 1 : ℕ) : ℤ) + (i : ℤ)) =
      b (l + 1 + i) := by
    rw [← Nat.cast_add, zeroExtend_positive _ _ (by exact_mod_cast (show 0 < l + 1 + i by omega))]
    exact congrArg b (Int.toNat_natCast _)
  have hwordEq (i : ℕ) : blockGowers s m
      (fun j ↦ zeroExtend b (((l + 1 : ℕ) : ℤ) + (i : ℤ) + j)) =
      A s m b (l + 1 + i) := by simp [A, Nat.cast_add]
  simp only [heq, hwordEq, finiteAverage, expect_eq_sum_div_card, card_range,
    sum_range_translate] at h
  have hdiff : subintervalMean l r a.toArithmeticSequence - c = 𝔼 n ∈ Ioc l r, b n := by
    have hne : (Ioc l r).Nonempty := ⟨r, mem_Ioc.mpr (by omega)⟩
    rw [show (𝔼 n ∈ Ioc l r, b n) = (𝔼 n ∈ Ioc l r, a.toArithmeticSequence n) -
      (𝔼 _n ∈ Ioc l r, c) by exact expect_sub_distrib _ _ _, expect_const hne]
    rfl
  rw [hdiff, expect_eq_sum_div_card, Nat.card_Ioc]
  change _ ≤ _ + _
  apply h.trans
  have hsum : (∑ n ∈ Ioc l r, A s m b n) ≤ ∑ n ∈ Ioc X (2 * X), A s m b n :=
    sum_le_sum_of_subset_of_nonneg
      (fun n hn ↦ mem_Ioc.mpr ⟨hl.trans_lt (mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans hr⟩)
      (fun n _ _ ↦ word_nonneg hs b n)
  have hsum0 : 0 ≤ ∑ n ∈ Ioc X (2 * X), A s m b n :=
    sum_nonneg fun n _ ↦ word_nonneg hs b n
  have hden : 0 < η * (X : ℝ) := mul_pos hη (by positivity)
  have hdy : dyadicCubeAverage s m b (X : ℝ) =
      (∑ n ∈ Ioc X (2 * X), A s m b n) / (X : ℝ) := by
    have hfloor : ⌊2 * (X : ℝ)⌋₊ = 2 * X := by exact_mod_cast Nat.floor_natCast (R := ℝ) (2 * X)
    simp [dyadicCubeAverage, hfloor]
  change _ ≤ K * dyadicCubeAverage s m b (X : ℝ) / η + _
  rw [hdy]
  apply add_le_add
  · rw [← mul_div_assoc, ← mul_div_assoc, div_div, mul_comm (X : ℝ) η]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hK.le) hlen'.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hK.le hsum0) hden hlen)
  · calc
      _ = (4 * ((m - 1 : ℕ) : ℝ)) / ((r - l : ℕ) : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hden hlen

private theorem norm_sum_Ioc_le {E : Type*} [SeminormedAddCommGroup E]
    (b : ℕ → E) (l r : ℕ) {B : ℝ} (hb : ∀ n, ‖b n‖ ≤ B) :
    ‖∑ n ∈ Ioc l r, b n‖ ≤ ((r - l : ℕ) : ℝ) * B :=
  (norm_sum_le _ _).trans ((sum_le_sum fun n _ ↦ hb n).trans
    (by simp [Nat.card_Ioc, nsmul_eq_mul]))

private theorem scale_halves {t : ℝ} (ht : 0 < t) (n : ℕ) :
    2 * scale (t / 2) n ≤ scale t n ∧ scale t n ≤ 2 * scale (t / 2) n + 1 := by
  constructor
  · apply (Nat.le_floor_iff (by positivity)).2
    push_cast
    linarith [scale_le (t / 2) (by positivity) n]
  · apply Nat.lt_succ_iff.mp
    apply (Nat.floor_lt' (by omega : (2 * scale (t / 2) n + 1).succ ≠ 0)).mpr
    push_cast
    linarith [lt_scale_add_one (t / 2) n]

/-- A bounded array with small dyadic averages has small prefix averages.
The finite-depth truncation leaves an endpoint error of at most one letter
per dyadic piece. -/
private theorem prefix_of_dyadic {E : Type*} [RCLike E] (N : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) (b : ℕ → ℕ → E) {B L : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hb : ∀ j n, ‖b j n‖ ≤ B)
    (hdy : ∀ t : ℝ, 0 < t → ∀ d : ℝ, 0 < d →
      ∀ᶠ j in atTop, ‖∑ n ∈ Ioc (scale t (N j)) (2 * scale t (N j)), b j n‖ ≤
        (L + d) * (scale t (N j) : ℝ)) :
    ∀ t : ℝ, 0 < t → ∀ d : ℝ, 0 < d →
      ∀ᶠ j in atTop, ‖(∑ n ∈ Ioc 0 (scale t (N j)), b j n) /
        (scale t (N j) : E)‖ < L + d := by
  intro t ht d hd
  have hpow : Tendsto (fun k : ℕ ↦ B * (1 / 2 : ℝ) ^ k) atTop (𝓝 (B * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨k, hk⟩ := (hpow.eventually_lt_const (by linarith : B * 0 < d / 4)).exists
  change B * (1 / 2 : ℝ) ^ k < d / 4 at hk
  have hsum : ∀ (k : ℕ) (t : ℝ), 0 < t →
      ∀ᶠ j in atTop, ‖∑ n ∈ Ioc 0 (scale t (N j)), b j n‖ ≤
        (L + d / 4) * (scale t (N j) : ℝ) +
          (B * (1 / 2 : ℝ) ^ k) * (t * (N j : ℝ)) + B * k := by
    intro k
    induction k with
    | zero =>
      intro t ht
      exact .of_forall fun j ↦ (norm_sum_Ioc_le (b j) 0 _ (hb j)).trans (by
        rw [Nat.sub_zero]
        have h := mul_le_mul_of_nonneg_left (scale_le t ht.le (N j)) hB
        have hz : 0 ≤ (L + d / 4) * (scale t (N j) : ℝ) := by positivity
        simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, add_zero]
        linarith)
    | succ k ih =>
      intro t ht
      filter_upwards [ih (t / 2) (by positivity), hdy (t / 2) (by positivity) (d / 4)
        (by positivity)] with j hsmall hmiddle
      let x := scale (t / 2) (N j)
      let y := scale t (N j)
      have ⟨hxy, hxy'⟩ : 2 * x ≤ y ∧ y ≤ 2 * x + 1 := scale_halves ht (N j)
      have hsmall' : ‖∑ n ∈ Ioc 0 x, b j n‖ ≤
          (L + d / 4) * (x : ℝ) + (B * (1 / 2 : ℝ) ^ k) * (t / 2 * (N j : ℝ)) + B * k := hsmall
      have hmiddle' : ‖∑ n ∈ Ioc x (2 * x), b j n‖ ≤ (L + d / 4) * (x : ℝ) := hmiddle
      have hlast : ‖∑ n ∈ Ioc (2 * x) y, b j n‖ ≤ B :=
        (norm_sum_Ioc_le (b j) _ _ (hb j)).trans (by
          have : ((y - 2 * x : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show y - 2 * x ≤ 1 by omega)
          simpa using mul_le_mul_of_nonneg_right this hB)
      have hweight : (L + d / 4) * (2 * (x : ℝ)) ≤ (L + d / 4) * (y : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hxy) (by positivity)
      change ‖∑ n ∈ Ioc 0 y, b j n‖ ≤ _
      rw [← sum_Ioc_consecutive (b j) (Nat.zero_le (2 * x)) hxy,
        ← sum_Ioc_consecutive (b j) (Nat.zero_le x) (by omega : x ≤ 2 * x)]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add hsmall' hmiddle')) hlast) |>.trans ?_
      push_cast
      rw [pow_succ]
      linarith
  have hx : Tendsto (fun j ↦ (scale t (N j) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (scale_tendsto hN ht)
  filter_upwards [hsum k t ht, hx.eventually (eventually_ge_atTop
    (max 1 (4 * (B * (k : ℝ) + B * (1 / 2 : ℝ) ^ k) / d)))] with j hj hlarge
  let x : ℝ := (scale t (N j) : ℝ)
  have hxpos : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hlarge)
  have htail := mul_le_mul_of_nonneg_left (lt_scale_add_one t (N j)).le
    (by positivity : 0 ≤ B * (1 / 2 : ℝ) ^ k)
  have hendpoint : B * (k : ℝ) + B * (1 / 2 : ℝ) ^ k ≤ (d / 4) * x := by
    have h := (div_le_iff₀ hd).mp ((le_max_right _ _).trans hlarge)
    change _ ≤ x * d at h
    linarith
  rw [norm_div, RCLike.norm_natCast]
  apply (div_lt_iff₀ hxpos).2
  have hsmall := mul_lt_mul_of_pos_right hk hxpos
  dsimp [x] at hendpoint hsmall ⊢
  nlinarith only [hj, htail, hendpoint, hsmall, mul_pos hd hxpos]

private theorem dyadic_eq_expect (s m X : ℕ) (b : ArithmeticSequence) :
    dyadicCubeAverage s m b (X : ℝ) = 𝔼 n ∈ Ioc X (2 * X), A s m b n := by
  have hfloor : ⌊2 * (X : ℝ)⌋₊ = 2 * X := by exact_mod_cast Nat.floor_natCast (R := ℝ) (2 * X)
  have hcard : (Ioc X (2 * X)).card = X := by rw [Nat.card_Ioc]; omega
  simp [dyadicCubeAverage, hfloor, expect_eq_sum_div_card, hcard]

private theorem norm_centered_le (a : Phase) {c : ℂ} (hc : ‖c‖ ≤ 1) (n : ℕ) :
    ‖a.toArithmeticSequence n - c‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by change ‖(a n : ℂ)‖ + ‖c‖ ≤ 2; rw [Circle.norm_coe]; linarith)

private theorem annulus_cube_bounds {s m : ℕ} (hs : 0 < s) (X : ℕ) (a : Phase) {c : ℂ}
    (hc : ‖c‖ ≤ 1) :
    0 ≤ dyadicCubeAverage s m (fun n ↦ a.toArithmeticSequence n - c) (X : ℝ) ∧
      dyadicCubeAverage s m (fun n ↦ a.toArithmeticSequence n - c) (X : ℝ) ≤ 2 := by
  rw [dyadic_eq_expect]
  constructor
  · exact expect_nonneg fun n _ ↦ word_nonneg hs _ n
  · obtain rfl | hX := X.eq_zero_or_pos
    · simp
    have hne : (Ioc X (2 * X)).Nonempty := ⟨2 * X, mem_Ioc.mpr (by omega)⟩
    rw [← expect_const hne (2 : ℝ)]
    exact expect_le_expect (fun n _ ↦ word_le hs _ n (by norm_num) (norm_centered_le a hc))

private theorem limsup_le_of_eventually_close {b : ℕ → ℝ} {L : ℝ}
    (h₀ : ∀ j, 0 ≤ b j) (h : ∀ d > 0, ∀ᶠ j in atTop, b j ≤ L + d) :
    limsup b atTop ≤ L := by
  apply le_of_forall_pos_le_add
  intro d hd
  exact limsup_le_of_le
    (IsCoboundedUnder.of_frequently_ge (Frequently.of_forall h₀)) (h d hd)

private theorem tendsto_zero_of_eventually_norm_lt {E : Type*} [SeminormedAddCommGroup E]
    {b : ℕ → E} (h : ∀ d > 0, ∀ᶠ j in atTop, ‖b j‖ < d) : Tendsto b atTop (𝓝 0) :=
  Metric.tendsto_nhds.mpr (by simpa [dist_zero_right] using h)

private theorem long_subinterval {s : ℕ} (hs : 2 ≤ s) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ → ℕ) (f : ℕ → Phase) (α : ℝ), 0 < α →
      Tendsto N atTop atTop →
      let X := fun j ↦ scale α (N j)
      let c := fun j ↦ SmallPrimeModel.intervalMean (X j : ℝ) (f j).toArithmeticSequence
      (∀ m : ℕ, 1 ≤ m → limsup (fun j ↦ dyadicCubeAverage s m
        (fun n ↦ (f j).toArithmeticSequence n - c j) (X j : ℝ)) atTop ≤ ε m) →
      ∀ η : ℝ, 0 < η → ∀ l r : ℕ → ℕ,
      (∀ᶠ j in atTop, X j ≤ l j ∧ r j ≤ 2 * X j ∧ η * (X j : ℝ) ≤ ((r j - l j : ℕ) : ℝ)) →
      let D := fun j ↦ subintervalMean (l j) (r j) (f j).toArithmeticSequence - c j
      (∀ m : ℕ, 1 ≤ m → limsup (fun j ↦ ‖D j‖) atTop ≤ K * ε m / η) ∧
      Tendsto D atTop (𝓝 0) := by
  obtain ⟨K, hK, hword⟩ := WordAverage.intervalMeanBound s hs
  refine ⟨K, hK, ?_⟩
  intro N f α hα hN X c hlim η hη l r hinterval D
  have hs₀ : 0 < s := by omega
  have hX : Tendsto X atTop atTop := scale_tendsto hN hα
  have hX' : Tendsto (fun j ↦ (X j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hX
  have hbound (m : ℕ) (hm : 1 ≤ m) (d : ℝ) (hd : 0 < d) :
      ∀ᶠ j in atTop, ‖D j‖ < K * ε m / η + d := by
    let W := fun j ↦ dyadicCubeAverage s m
      (fun n ↦ (f j).toArithmeticSequence n - c j) (X j : ℝ)
    have hW : IsBoundedUnder (· ≤ ·) atTop W := isBoundedUnder_of_eventually_le
      (.of_forall fun j ↦ (annulus_cube_bounds hs₀ (X j) (f j) (norm_annulus_mean _ _)).2)
    have hd' : 0 < d * η / (2 * K) := by positivity
    have hWann := eventually_lt_add_pos_of_limsup_le hW (hlim m hm) hd'
    have herr : Tendsto (fun j ↦ (4 * ((m - 1 : ℕ) : ℝ)) / (η * (X j : ℝ)))
        atTop (𝓝 0) := by
      have ht := (tendsto_const_mul_atTop_of_pos hη).2 hX'
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := 4 * ((m - 1 : ℕ) : ℝ))).mul (tendsto_inv_atTop_zero.comp ht)
    filter_upwards [hinterval, hX.eventually (eventually_ge_atTop 1), hWann,
      herr.eventually_lt_const (half_pos hd)] with j hj hpos hjW hjerr
    have hlocal := subinterval_estimate hs₀ hm hpos hj.1 hj.2.1 hη hj.2.2 (f j) hK hword
    change ‖D j‖ ≤ K * W j / η + _ at hlocal
    have hmul := mul_lt_mul_of_pos_left hjW hK
    have halg : K * (d * η / (2 * K)) = η * (d / 2) := by field_simp
    rw [mul_add, halg] at hmul
    have hmul' : K * W j / η < K * ε m / η + d / 2 := by
      apply (div_lt_iff₀ hη).2
      rw [add_mul, div_mul_cancel₀ _ hη.ne']
      simpa [mul_comm η] using hmul
    linarith
  constructor
  · intro m hm
    exact limsup_le_of_eventually_close (fun j ↦ norm_nonneg _) (fun d hd ↦ (hbound m hm d hd).mono
      fun _ h ↦ h.le)
  · apply tendsto_zero_of_eventually_norm_lt
    intro d hd
    have ht : Tendsto (fun m ↦ K * ε m / η) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := K)).mul hε |>.div_const η
    obtain ⟨m, hm, hmd⟩ := ((eventually_ge_atTop 1).and (ht.eventually_lt_const (half_pos hd))).exists
    exact (hbound m hm (d / 2) (half_pos hd)).mono fun _ h ↦ by linarith

private def annulusCentre (N : ℕ → ℕ) (f : ℕ → Phase) (t : ℝ) (j : ℕ) : ℂ :=
  SmallPrimeModel.intervalMean (scale t (N j) : ℝ) (f j).toArithmeticSequence

private theorem overlapping_centres (N : ℕ → ℕ) (f : ℕ → Phase)
    (hN : Tendsto N atTop atTop)
    (hsub : ∀ t : ℝ, 0 < t → ∀ η : ℝ, 0 < η → ∀ l r : ℕ → ℕ,
      (∀ᶠ j in atTop, scale t (N j) ≤ l j ∧ r j ≤ 2 * scale t (N j) ∧
        η * (scale t (N j) : ℝ) ≤ ((r j - l j : ℕ) : ℝ)) →
      Tendsto (fun j ↦ subintervalMean (l j) (r j) (f j).toArithmeticSequence -
        annulusCentre N f t j) atTop (𝓝 0))
    {α β : ℝ} (hα : 0 < α) (hab : α ≤ β) (hβ : β < 2 * α) :
    Tendsto (fun j ↦ annulusCentre N f α j - annulusCentre N f β j) atTop (𝓝 0) := by
  let l := fun j ↦ scale β (N j)
  let r := fun j ↦ 2 * scale α (N j)
  let η := (2 * α - β) / (2 * β)
  have hb : 0 < β := hα.trans_le hab
  have hη : 0 < η := by dsimp [η]; positivity
  have hαβ (j : ℕ) : scale α (N j) ≤ scale β (N j) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hab (by positivity))
  have hlength : ∀ᶠ j in atTop, η * (l j : ℝ) ≤ ((r j - l j : ℕ) : ℝ) := by
    have hN' : Tendsto (fun j ↦ (N j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
    have hb' : 0 < 2 * α - β := sub_pos.mpr hβ
    filter_upwards [hN'.eventually (eventually_ge_atTop (4 / (2 * α - β)))] with j hj
    have hlarge := (div_le_iff₀ hb').mp hj
    have hfloor := lt_scale_add_one α (N j)
    have hupper := scale_le β hb.le (N j)
    have hηeq : η * β = (2 * α - β) / 2 := by dsimp [η]; field_simp
    calc
      η * (l j : ℝ) ≤ η * (β * (N j : ℝ)) := mul_le_mul_of_nonneg_left hupper hη.le
      _ = (2 * α - β) / 2 * (N j : ℝ) := by rw [← mul_assoc, hηeq]
      _ ≤ (r j : ℝ) - (l j : ℝ) := by dsimp [r, l]; push_cast; nlinarith
      _ ≤ _ := by
        by_cases h : l j ≤ r j
        · rw [Nat.cast_sub h]
        · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
          exact sub_nonpos.mpr (by exact_mod_cast le_of_not_ge h)
  have h₁ := hsub α hα η hη l r (hlength.mono fun j hj ↦
    ⟨hαβ j, le_rfl, (mul_le_mul_of_nonneg_left (by exact_mod_cast hαβ j) hη.le).trans hj⟩)
  have h₂ := hsub β hb η hη l r (hlength.mono fun j hj ↦
    ⟨le_rfl, Nat.mul_le_mul_left 2 (hαβ j), hj⟩)
  convert h₂.sub h₁ using 1
  · ext j
    ring
  · simp

private theorem centres_agree (c : ℝ → ℕ → ℂ)
    (hoverlap : ∀ {α β : ℝ}, 0 < α → α ≤ β → β < 2 * α →
      Tendsto (fun j ↦ c α j - c β j) atTop (𝓝 0))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun j ↦ c α j - c β j) atTop (𝓝 0) := by
  have ordered (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      Tendsto (fun j ↦ c a j - c b j) atTop (𝓝 0) := by
    let t := fun k : ℕ ↦ min b (a * (3 / 2 : ℝ) ^ k)
    have hpos (k : ℕ) : 0 < t k := lt_min (ha.trans_le hab) (by positivity)
    have ht₀ : t 0 = a := by simp [t, min_eq_right hab]
    have hstep (k : ℕ) : t k ≤ t (k + 1) ∧ t (k + 1) < 2 * t k := by
      have hp : 0 < a * (3 / 2 : ℝ) ^ k := by positivity
      by_cases h : b ≤ a * (3 / 2 : ℝ) ^ k
      · have h' : b ≤ a * (3 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; linarith
        simpa [t, min_eq_left h, min_eq_left h'] using (show b < 2 * b by linarith)
      · have h' : a * (3 / 2 : ℝ) ^ k ≤ b := le_of_lt (lt_of_not_ge h)
        have h'' : a * (3 / 2 : ℝ) ^ k ≤ a * (3 / 2 : ℝ) ^ (k + 1) := by
          rw [pow_succ]; linarith
        refine ⟨?_, ?_⟩
        · exact (min_le_right _ _).trans (le_min h' h'')
        · rw [show t k = _ from min_eq_right h']
          exact (min_le_right _ _).trans_lt (by rw [pow_succ]; linarith)
    have hall (k : ℕ) : Tendsto (fun j ↦ c a j - c (t k) j) atTop (𝓝 0) := by
      induction k with
      | zero => simp [ht₀]
      | succ k ih =>
        convert ih.add (hoverlap (hpos k) (hstep k).1 (hstep k).2) using 1
        · ext j
          ring
        · simp
    have htLarge : Tendsto (fun k : ℕ ↦ a * (3 / 2 : ℝ) ^ k) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos ha).2 (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    obtain ⟨k, hk⟩ := (htLarge.eventually (eventually_ge_atTop b)).exists
    change b ≤ a * (3 / 2 : ℝ) ^ k at hk
    simpa [t, min_eq_left hk] using hall k
  rcases le_total α β with h | h
  · exact ordered α β hα h
  · simpa [neg_sub] using (ordered β α hβ h).neg

private theorem sum_centred (f : ArithmeticSequence) (l r : ℕ) (c : ℂ) :
    (∑ n ∈ Ioc l r, (f n - c)) = ((r - l : ℕ) : ℂ) * (subintervalMean l r f - c) := by
  rw [sum_sub_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_sub]
  congr 1
  unfold subintervalMean finiteAverage
  rw [expect_eq_sum_div_card, Nat.card_Ioc]
  by_cases h : r - l = 0
  · have he : (Ioc l r).card = 0 := by rw [Nat.card_Ioc, h]
    simp [h, card_eq_zero.mp he]
  · exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)).symm

private theorem prefix_indices (x : ℕ) : Ioc 0 x = Icc 1 x := by
  ext n
  simp only [mem_Ioc, mem_Icc]
  omega

private theorem centre_eq_prefix (N : ℕ → ℕ) (f : ℕ → Phase)
    (hN : Tendsto N atTop atTop)
    (h : ∀ (α β : ℝ), 0 < α → 0 < β →
      Tendsto (fun j ↦ annulusCentre N f α j - annulusCentre N f β j) atTop (𝓝 0))
    (α : ℝ) (hα : 0 < α) :
    Tendsto (fun j ↦ annulusCentre N f α j - Phase.mean (N j) (f j).toArithmeticSequence)
      atTop (𝓝 0) := by
  let b : ℕ → ℕ → ℂ := fun j n ↦ (f j).toArithmeticSequence n - annulusCentre N f α j
  have hb j n : ‖b j n‖ ≤ 2 := norm_centered_le (f j) (norm_annulus_mean _ _) n
  have hdy (t : ℝ) (ht : 0 < t) (d : ℝ) (hd : 0 < d) :
      ∀ᶠ j in atTop, ‖∑ n ∈ Ioc (scale t (N j)) (2 * scale t (N j)), b j n‖ ≤
        (0 + d) * (scale t (N j) : ℝ) := by
    filter_upwards [(Metric.tendsto_nhds.mp (h t α ht hα)) d hd] with j hj
    rw [dist_zero_right] at hj
    let x := scale t (N j)
    change ‖∑ n ∈ Ioc x (2 * x), ((f j).toArithmeticSequence n - annulusCentre N f α j)‖ ≤ _
    have hx : 2 * x - x = x := by omega
    rw [sum_centred, hx, ← annulus_mean_eq, norm_mul, Complex.norm_natCast]
    rw [zero_add, mul_comm d]
    exact mul_le_mul_of_nonneg_left hj.le (Nat.cast_nonneg x)
  apply tendsto_zero_of_eventually_norm_lt
  intro d hd
  filter_upwards [prefix_of_dyadic N hN b (by norm_num) le_rfl hb hdy 1 one_pos d hd,
    eventually_ge_atTop 1 |> hN.eventually] with j hj hNj
  have hx : scale 1 (N j) = N j := by simp [scale]
  have heq : subintervalMean 0 (N j) (f j).toArithmeticSequence =
      Phase.mean (N j) (f j).toArithmeticSequence := by
    simp [subintervalMean, finiteAverage, prefix_indices, expect_eq_sum_div_card, Nat.card_Icc, Phase.mean]
  rw [hx, zero_add] at hj
  change ‖(∑ n ∈ Ioc 0 (N j), ((f j).toArithmeticSequence n - annulusCentre N f α j)) /
    (N j : ℂ)‖ < d at hj
  rw [sum_centred, Nat.sub_zero, heq, mul_comm, mul_div_cancel_right₀ _
    (Nat.cast_ne_zero.mpr (by omega : N j ≠ 0)), norm_sub_rev] at hj
  exact hj

theorem common_centre_conditional (hann : AnnulusSpec.centredBound) :
    CommonCentreSpec.commonCentre := by
  intro select hselect s hs
  obtain ⟨C, hC, hε, hAnn⟩ := hann select hselect s hs
  let ε := fun m : ℕ ↦ C * (ModelErrorSpec.delta select s m + (m : ℝ) ^ (-(2 ^ s : ℝ)⁻¹))
  obtain ⟨K, hK, hsub⟩ := long_subinterval hs ε hε
  refine ⟨C, K, hC, hK, hε, ?_⟩
  intro N f hrow
  have hN := hrow.2.1
  have hs₀ : 0 < s := by omega
  have hl (t : ℝ) (ht : 0 < t) := hsub N f t ht hN (hAnn N f t ht hrow)
  have hcmp (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :=
    centres_agree (annulusCentre N f)
      (fun h₁ h₂ h₃ ↦ overlapping_centres N f hN
        (fun t ht η hη l r h ↦ (hl t ht η hη l r h).2) h₁ h₂ h₃) hα hβ
  have hcentre (t : ℝ) (ht : 0 < t) := centre_eq_prefix N f hN hcmp t ht
  refine ⟨fun t ht ↦ ⟨hl t ht, hcentre t ht⟩, ?_⟩
  intro m hm
  let μ := fun j ↦ Phase.mean (N j) (f j).toArithmeticSequence
  let b : ℕ → ℕ → ℝ := fun j ↦ A s m (fun n ↦ (f j).toArithmeticSequence n - μ j)
  have hb₀ j n : 0 ≤ b j n := word_nonneg hs₀ _ _
  have hb j n : ‖b j n‖ ≤ 2 := by
    rw [Real.norm_of_nonneg (hb₀ j n)]
    exact word_le hs₀ _ n (by norm_num) (norm_centered_le (f j) (norm_prefix_mean (N j) (f j)))
  have hbound (t : ℝ) :
      ∀ j, 0 ≤ dyadicCubeAverage s m
          (fun n ↦ (f j).toArithmeticSequence n - annulusCentre N f t j) (scale t (N j) : ℝ) ∧
        dyadicCubeAverage s m
          (fun n ↦ (f j).toArithmeticSequence n - annulusCentre N f t j) (scale t (N j) : ℝ) ≤ 2 :=
    fun j ↦ annulus_cube_bounds hs₀ _ _ (norm_annulus_mean _ _)
  have hε₀ : 0 ≤ ε m := by
    refine le_trans (le_limsup_of_le ?_ ?_) (hAnn N f 1 one_pos hrow m hm)
    · exact isBoundedUnder_of_eventually_le (.of_forall fun j ↦ (hbound 1 j).2)
    · intro c hc
      obtain ⟨j, hj⟩ := hc.exists
      exact (hbound 1 j).1.trans hj
  have hdy (t : ℝ) (ht : 0 < t) (d : ℝ) (hd : 0 < d) :
      ∀ᶠ j in atTop, ‖∑ n ∈ Ioc (scale t (N j)) (2 * scale t (N j)), b j n‖ ≤
        (ε m + d) * (scale t (N j) : ℝ) := by
    have hupper := eventually_lt_add_pos_of_limsup_le
      (isBoundedUnder_of_eventually_le (.of_forall fun j ↦ (hbound t j).2))
      (hAnn N f t ht hrow m hm) (half_pos hd)
    filter_upwards [hupper, Metric.tendsto_nhds.mp (hcentre t ht) (d / 2) (half_pos hd),
      (scale_tendsto hN ht).eventually (eventually_ge_atTop 1)] with j hj₁ hj₂ hx
    rw [dist_zero_right] at hj₂
    let x := scale t (N j)
    let c := annulusCentre N f t j
    let w := fun n ↦ (f j).toArithmeticSequence n - c
    have hj₁' : dyadicCubeAverage s m w (x : ℝ) < ε m + d / 2 := hj₁
    rw [dyadic_eq_expect, expect_eq_sum_div_card, Nat.card_Ioc,
      show 2 * x - x = x by omega] at hj₁'
    have hj₁'' := (div_lt_iff₀ (by exact_mod_cast hx : 0 < (x : ℝ))).mp hj₁'
    have hj₂' : ‖c - μ j‖ < d / 2 := hj₂
    have hpt (n : ℕ) : b j n ≤ A s m w n + d / 2 := by
      have heq : (fun n ↦ (f j).toArithmeticSequence n - μ j) =
          fun n ↦ w n + (c - μ j) := by ext n; dsimp [w]; ring
      unfold b
      rw [heq]
      have hcword := word_le (m := m) hs₀ (fun _ ↦ c - μ j) n
        (half_pos hd).le (fun _ ↦ hj₂'.le)
      exact (word_add_le hs₀ w (fun _ ↦ c - μ j) n).trans
        (add_le_add_right hcword (A s m w n))
    change ‖∑ n ∈ Ioc x (2 * x), b j n‖ ≤ (ε m + d) * (x : ℝ)
    have hz : 0 ≤ ∑ n ∈ Ioc x (2 * x), b j n := sum_nonneg fun n _ ↦ hb₀ j n
    rw [Real.norm_of_nonneg hz]
    calc
      _ ≤ ∑ n ∈ Ioc x (2 * x), (A s m w n + d / 2) := sum_le_sum fun n _ ↦ hpt n
      _ ≤ (ε m + d) * (x : ℝ) := by
        rw [sum_add_distrib, sum_const, Nat.card_Ioc, show 2 * x - x = x by omega, nsmul_eq_mul]
        linarith
  have hprefix (t : {t : ℝ // 0 < t}) (d : ℝ) (hd : 0 < d) :
      ∀ᶠ j in atTop, prefixCubeAverage s m
        (fun n ↦ (f j).toArithmeticSequence n - μ j) t (N j) < ε m + d := by
    filter_upwards [prefix_of_dyadic N hN b (by norm_num) hε₀ hb hdy t t.property d hd] with j hj
    have hz : 0 ≤ (∑ n ∈ Ioc 0 (scale (t : ℝ) (N j)), b j n) /
        (scale (t : ℝ) (N j) : ℝ) :=
      div_nonneg (sum_nonneg (fun n _ ↦ hb₀ j n)) (Nat.cast_nonneg _)
    rw [Real.norm_of_nonneg hz] at hj
    simpa [prefixCubeAverage, b, finiteAverage, expect_eq_sum_div_card, Nat.card_Icc,
      prefix_indices] using hj
  apply ciSup_le
  intro t
  apply limsup_le_of_eventually_close
  · intro j
    exact expect_nonneg fun n _ ↦ hb₀ j n
  · intro d hd
    exact (hprefix t d hd).mono fun _ h ↦ h.le

end
end ShiftLimits.Mixing.CommonCentre

theorem _root_.«ShiftLimits».«Mixing».«CommonCentre».«common_centre» : _root_.«ShiftLimits».«Mixing».«CommonCentreSpec».«commonCentre» :=
  @_root_.«ShiftLimits».«Mixing».«CommonCentre».«common_centre_conditional» (@_root_.«ShiftLimits».«Mixing».«Annulus».«centred_bound»)
