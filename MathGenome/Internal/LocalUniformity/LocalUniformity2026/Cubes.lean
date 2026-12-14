import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Cubes
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CubeData
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Dual
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Fixed
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ModelData

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.RCLike.Basic

open MeasureTheory
open scoped BigOperators Interval

namespace LocalUniformity.Cubes

noncomputable section

open CubesSpec
open Set

universe u v

private theorem model_bounded (f : ArithmeticSequence) (X : ℝ) (a : ModelPair)
    (hf : OneBounded f) : OneBounded (ModelSpec.model f X a) := by
  classical
  unfold ModelSpec.model
  split
  · intro n hn
    simp
  · exact ModelData.model_one_bounded _ _ _ _ hf

private theorem extend_bounded {g : ArithmeticSequence} (hg : OneBounded g) :
    OneBoundedOnIntegers (zeroExtend g) := by
  intro n
  unfold zeroExtend
  split
  · exact hg _ (by omega)
  · simp

private theorem moment_eq (j : ℕ) (hj : 0 < j) (I : ShortInterval) (b : IntegerSequence) :
    CubeSpec.intervalGowers j I b ^ (2 ^ j : ℕ) =
      (CubeSpec.intervalCubeMean (j := j) I (fun _ => b)).re :=
  by
    change (_ ^ ((2 ^ j : ℝ)⁻¹)) ^ (2 ^ j : ℕ) = _
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow]
    exact Real.rpow_inv_natCast_pow (Box.intervalCube_nonneg I b hj).2 (by positivity)

private def translatedCube (j N : ℕ) (b : IntegerSequence) (n : ℤ) : ℝ :=
  (finiteAverage (CubeDataSpec.cubes j N) (fun c =>
    CubeSpec.cornerProduct (fun _ a => b (n + a)) c.1 c.2)).re

private theorem cubeMoment_at (j : ℕ) (hj : 0 < j) (H : ℝ) (b : IntegerSequence) (x : ℝ) :
    CubeSpec.intervalGowers j ⟨x, H⟩ b ^ (2 ^ j : ℕ) =
      translatedCube j (ShortInterval.mk x H).integers.card b ⌊x⌋ := by
  rw [moment_eq j hj, CubeData.translate_mean]
  rfl

private theorem translatedCube_abs_le (j N : ℕ) {b : IntegerSequence}
    (hb : OneBoundedOnIntegers b) (n : ℤ) : |translatedCube j N b n| ≤ 1 := by
  apply (Complex.abs_re_le_norm _).trans
  unfold finiteAverage
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  by_cases hs : (CubeDataSpec.cubes j N).Nonempty
  · refine Finset.expect_le hs (fun c _ => ?_)
    unfold CubeSpec.cornerProduct
    apply (Finset.norm_prod_le _ _).trans
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro ω _
    unfold CubeSpec.conjugateAt
    split
    · exact hb _
    · simpa [conjugate] using hb (n + CubeSpec.position c.1 c.2 ω)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

set_option maxHeartbeats 800000 in
private theorem measurable_moment (j : ℕ) (hj : 0 < j) (H : ℝ) (b : IntegerSequence) :
    Measurable (fun x : ℝ => CubeSpec.intervalGowers j ⟨x, H⟩ b ^ (2 ^ j : ℕ)) := by
  let A (p : ℤ × ℤ) := translatedCube j (p.2 - p.1).toNat b p.1
  have he : (fun x : ℝ => CubeSpec.intervalGowers j ⟨x, H⟩ b ^ (2 ^ j : ℕ)) =
      A ∘ (fun x => (⌊x⌋, ⌊x + H⌋)) := by
    funext x
    rw [cubeMoment_at j hj]
    change translatedCube j (Finset.Ioc ⌊x⌋ ⌊x + H⌋).card b ⌊x⌋ = _
    rw [Int.card_Ioc]
    rfl
  rw [he]
  have hf : Measurable (fun x : ℝ => (⌊x⌋, ⌊x + H⌋)) :=
    Int.measurable_floor.prodMk (measurable_id.add_const H).floor
  exact (measurable_of_countable A).comp hf

private theorem integrableOn_bounded {f : ℝ → ℝ} {s : Set ℝ}
    (hs : volume s ≠ ⊤) (hf : Measurable f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) : IntegrableOn f s :=
  Measure.integrableOn_of_bounded hs hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x)

private theorem centreMean_eq (j N : ℕ) (g : ArithmeticSequence) (X : ℝ) :
    integerCentreMean j g X N =
      (∑ n ∈ (ShortInterval.mk X X).integers, translatedCube j N (zeroExtend g) n) / X := by
  unfold integerCentreMean translatedCube finiteAverage
  simp only [Finset.expect_eq_sum_div_card]
  have re_div (z : ℂ) (r : ℝ) : (z / (r : ℂ)).re = z.re / r := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
  rw [← Complex.ofReal_natCast, re_div, Complex.re_sum]
  simp_rw [re_div, Complex.re_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [← Finset.sum_div, div_div]
  rw [mul_comm X]

private theorem window_card (H : ℝ) (hH : 0 ≤ H) (n : ℤ) {x : ℝ}
    (hn : (n : ℝ) ≤ x) (hx : x < (n : ℝ) + 1) :
    (ShortInterval.mk x H).integers.card =
      if x < (n : ℝ) + (1 - Int.fract H) then ⌊H⌋₊ else ⌊H⌋₊ + 1 := by
  have hn' : ⌊x⌋ = n := Int.floor_eq_iff.mpr ⟨hn, hx⟩
  have hfloor : ((⌊H⌋₊ : ℕ) : ℤ) = ⌊H⌋ := by
    rw [← Int.floor_toNat, Int.toNat_of_nonneg (Int.floor_nonneg.mpr hH)]
  simp only [ShortInterval.integers, Int.card_Ioc, hn']
  split_ifs with h
  · have he : ⌊x + H⌋ = n + (⌊H⌋₊ : ℤ) := by
      apply Int.floor_eq_iff.mpr
      push_cast
      rw [show (⌊H⌋₊ : ℝ) = (⌊H⌋ : ℝ) by exact_mod_cast hfloor]
      change x < (n : ℝ) + (1 - (H - (⌊H⌋ : ℝ))) at h
      constructor <;> linarith [Int.floor_le H]
    rw [he]
    omega
  · have he : ⌊x + H⌋ = n + (⌊H⌋₊ : ℤ) + 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      rw [show (⌊H⌋₊ : ℝ) = (⌊H⌋ : ℝ) by exact_mod_cast hfloor]
      change ¬ x < (n : ℝ) + (1 - (H - (⌊H⌋ : ℝ))) at h
      constructor <;> linarith [Int.lt_floor_add_one H]
    rw [he]
    omega

private theorem cell_integral (j : ℕ) (hj : 0 < j) (g : ArithmeticSequence)
    (H : ℝ) (hH : 0 ≤ H) (n : ℤ)
    (hint : ∀ a b, IntervalIntegrable
      (fun x => CubeSpec.intervalGowers j ⟨x, H⟩ (zeroExtend g) ^ (2 ^ j : ℕ)) volume a b) :
    (∫ x in (n : ℝ)..(n : ℝ) + 1,
      CubeSpec.intervalGowers j ⟨x, H⟩ (zeroExtend g) ^ (2 ^ j : ℕ)) =
      (1 - Int.fract H) * translatedCube j ⌊H⌋₊ (zeroExtend g) n +
      Int.fract H * translatedCube j (⌊H⌋₊ + 1) (zeroExtend g) n := by
  let m := (n : ℝ) + (1 - Int.fract H)
  have hm₁ : (n : ℝ) ≤ m := by dsimp [m]; linarith [Int.fract_lt_one H]
  have hm₂ : m ≤ (n : ℝ) + 1 := by dsimp [m]; linarith [Int.fract_nonneg H]
  have hcell (x : ℝ) (ha : (n : ℝ) ≤ x) (hb : x < (n : ℝ) + 1) :
      CubeSpec.intervalGowers j ⟨x, H⟩ (zeroExtend g) ^ (2 ^ j : ℕ) =
        translatedCube j (if x < m then ⌊H⌋₊ else ⌊H⌋₊ + 1) (zeroExtend g) n := by
    rw [cubeMoment_at j hj, window_card H hH n ha hb, Int.floor_eq_iff.mpr ⟨ha, hb⟩]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint n m) (hint m ((n : ℝ) + 1))]
  have hl : (∫ x in (n : ℝ)..m,
      CubeSpec.intervalGowers j ⟨x, H⟩ (zeroExtend g) ^ (2 ^ j : ℕ)) =
      ∫ _ in (n : ℝ)..m, translatedCube j ⌊H⌋₊ (zeroExtend g) n := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(volume : Measure ℝ).ae_ne m] with x hxm hx
    rw [uIoc_of_le hm₁] at hx
    have hlt := lt_of_le_of_ne hx.2 hxm
    rw [hcell x hx.1.le (hlt.trans_le hm₂), ite_eq_left hlt]
  have hr : (∫ x in m..(n : ℝ) + 1,
      CubeSpec.intervalGowers j ⟨x, H⟩ (zeroExtend g) ^ (2 ^ j : ℕ)) =
      ∫ _ in m..(n : ℝ) + 1, translatedCube j (⌊H⌋₊ + 1) (zeroExtend g) n := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(volume : Measure ℝ).ae_ne ((n : ℝ) + 1)] with x hxn hx
    rw [uIoc_of_le hm₂] at hx
    rw [hcell x (hm₁.trans hx.1.le) (lt_of_le_of_ne hx.2 hxn), ite_eq_right hx.1.not_gt]
  rw [hl, hr]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  dsimp [m]
  ring

theorem fractionalEndpoints : fractionalEndpointsStatement := by
  intro j g X H hj hg hX hH
  let f (x : ℝ) := CubeSpec.intervalGowers j ⟨x, H⟩ (zeroExtend g) ^ (2 ^ j : ℕ)
  have hb (x : ℝ) : |f x| ≤ 1 := by
    dsimp [f]
    rw [cubeMoment_at j hj]
    exact translatedCube_abs_le _ _ (extend_bounded hg) _
  have hint (a b : ℝ) : IntervalIntegrable f volume a b :=
    intervalIntegrable_iff.mpr (integrableOn_bounded (by simp [Set.uIoc])
      (measurable_moment j hj H _) hb)
  let lo : ℤ := ⌊X⌋ + 1
  let hi : ℤ := ⌊2 * X⌋ + 1
  have hlo : X ≤ (lo : ℝ) := by
    exact (Int.lt_floor_add_one X).le.trans_eq (by simp [lo])
  have hlo' : (lo : ℝ) ≤ X + 1 := by simpa [lo] using Int.floor_le X
  have hhi : 2 * X ≤ (hi : ℝ) := by
    exact (Int.lt_floor_add_one (2 * X)).le.trans_eq (by simp [hi])
  have hhi' : (hi : ℝ) ≤ 2 * X + 1 := by simpa [hi] using Int.floor_le (2 * X)
  have hmid : (lo : ℝ) ≤ 2 * X := by linarith
  have horder : lo ≤ hi := by exact_mod_cast hmid.trans hhi
  let len := (hi - lo).toNat
  have hlen : (len : ℤ) = hi - lo := Int.toNat_of_nonneg (by omega)
  let e : ℕ ↪ ℤ := ⟨fun k => lo + k, by
    intro a b h
    change lo + (a : ℤ) = lo + (b : ℤ) at h
    omega⟩
  have hrange : (Finset.range len).map e = (ShortInterval.mk X X).integers := by
    ext n
    simp only [Finset.mem_map, Finset.mem_range, ShortInterval.integers, Finset.mem_Ioc]
    rw [show X + X = 2 * X by ring]
    constructor
    · rintro ⟨k, hk, rfl⟩
      change ⌊X⌋ < lo + (k : ℤ) ∧ lo + (k : ℤ) ≤ ⌊2 * X⌋
      dsimp [lo, hi] at hlen ⊢
      omega
    · rintro ⟨h₁, h₂⟩
      refine ⟨(n - lo).toNat, ?_, ?_⟩
      · dsimp [lo, hi] at hlen ⊢
        omega
      · change lo + ((n - lo).toNat : ℤ) = n
        dsimp [lo]
        omega
  have hc : (∫ x in (lo : ℝ)..(hi : ℝ), f x) =
      ∑ n ∈ (ShortInterval.mk X X).integers,
        ((1 - Int.fract H) * translatedCube j ⌊H⌋₊ (zeroExtend g) n +
          Int.fract H * translatedCube j (⌊H⌋₊ + 1) (zeroExtend g) n) := by
    have ht := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k => ((e k : ℤ) : ℝ)) (n := len) (fun k _ => hint _ _)
    have he (k : ℕ) : ((e (k + 1) : ℤ) : ℝ) = (e k : ℝ) + 1 := by
      change ((lo + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) = ((lo + (k : ℤ) : ℤ) : ℝ) + 1
      push_cast
      ring
    have he₀ : e 0 = lo := by change lo + ((0 : ℕ) : ℤ) = lo; simp
    have he₁ : e len = hi := by
      change lo + (len : ℤ) = hi
      omega
    simp only [he, he₀, he₁] at ht
    rw [← ht, ← hrange, Finset.sum_map]
    exact Finset.sum_congr rfl fun k _ => cell_integral j hj g H hH (e k) hint
  have herror : |(∫ x in X..2 * X, f x) - ∫ x in (lo : ℝ)..(hi : ℝ), f x| ≤ 2 := by
    have ha := intervalIntegral.integral_add_adjacent_intervals (hint X lo) (hint lo (2 * X))
    have hc' := intervalIntegral.integral_add_adjacent_intervals
      (hint lo (2 * X)) (hint (2 * X) hi)
    rw [← ha, ← hc']
    have he (a b c : ℝ) : a + b - (b + c) = a - c := by ring
    rw [he]
    have hb' (a b : ℝ) (hab : a ≤ b) : |∫ x in a..b, f x| ≤ b - a := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using
        (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1) (f := f)
          (fun x _ => by simpa [Real.norm_eq_abs] using hb x))
    exact (abs_sub _ _).trans (by linarith [hb' X lo hlo, hb' (2 * X) hi hhi])
  have hXpos : 0 < X := by linarith
  unfold meanMoment
  change |(∫ x in Icc X (2 * X), f x) / X - _| ≤ _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : X ≤ 2 * X)]
  simp_rw [centreMean_eq]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← sub_div, abs_div, abs_of_pos hXpos]
  apply div_le_div_of_nonneg_right _ hXpos.le
  rw [hc, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at herror
  exact herror


private theorem window_count_le (x H : ℝ) (hH : 0 ≤ H) :
    ((ShortInterval.mk x H).integers.card : ℝ) ≤ H + 1 := by
  rw [ShortInterval.integers]
  have h := Int.card_Ioc_of_le _ _ (Int.floor_mono (show x ≤ x + H by linarith))
  have h' : ((Finset.Ioc ⌊x⌋ ⌊x + H⌋).card : ℝ) = (⌊x + H⌋ : ℝ) - (⌊x⌋ : ℝ) := by
    exact_mod_cast h
  linarith [Int.floor_le (x + H), Int.lt_floor_add_one x]

private theorem pointwise_moment (t r : ℝ) (ht : 0 ≤ t) (hr : 0 < r) (p : ℕ) :
    t ≤ r + r⁻¹ ^ p * t ^ (p + 1) := by
  by_cases h : t ≤ r
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · have ht' : 1 ≤ r⁻¹ * t := by
      rw [inv_mul_eq_div, le_div_iff₀ hr, one_mul]
      exact le_of_not_ge h
    have hp : 1 ≤ (r⁻¹ * t) ^ p := one_le_pow₀ ht'
    rw [mul_pow] at hp
    rw [pow_succ, ← mul_assoc]
    linarith [mul_le_mul_of_nonneg_right hp ht]

set_option maxHeartbeats 800000 in
private theorem positive_moment_of_test_bounds
    {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ)
    (hF : AtomSpec.IsFixedObservable B F)
    (D R : ℝ) (hD : (d : ℝ) ≤ D) (hR : 1 ≤ R)
    (hRat : B.structureConstantsHeightAtMost R) (hLip : B.lipschitzNorm F ≤ R)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (g : ArithmeticSequence) (X H : ℝ),
      OneBounded g → 2 ≤ H → H ≤ X →
      η * X * H / 4 ≤ AtomSpec.localUniformity F g X H →
      δ ≤ meanMoment (k + 1) g X H := by
  let ζ := min (η / 32) (1 / 2 : ℝ)
  have hζ : 0 < ζ := lt_min (by positivity) (by norm_num)
  have hζ' : ζ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hζ'' : 2 * ζ ≤ η / 16 := by linarith [min_le_left (η / 32) (1 / 2 : ℝ)]
  obtain ⟨_, _, hquant⟩ := Dual.quantitative.{u,v} k
  obtain ⟨Q, hQ, _, hdual⟩ := hquant D R ζ ((Nat.cast_nonneg d).trans hD) hR hζ hζ'
  let r := η / (16 * Q)
  have hr : 0 < r := by dsimp [r]; positivity
  have hQr : Q * r = η / 16 := by dsimp [r]; field_simp
  let p := (2 ^ (k + 1) : ℕ) - 1
  have hp : p + 1 = 2 ^ (k + 1) := by
    have : 0 < (2 ^ (k + 1) : ℕ) := by positivity
    omega
  let C := Q * r⁻¹ ^ p
  have hC : 0 < C := by dsimp [C]; positivity
  have hj : 0 < k + 1 := by omega
  have hmax : max 2 (k + 1) = k + 1 := max_eq_right (by have := hF.1; omega)
  refine ⟨η / (8 * C), by positivity, ?_⟩
  intro g X H hg hH hHX hbias
  have hX : 0 < X := by linarith
  have hHp : 0 < H := by linarith
  let b := zeroExtend g
  have hb := extend_bounded hg
  let moment (x : ℝ) := CubeSpec.intervalGowers (k + 1) ⟨x, H⟩ b ^ (2 ^ (k + 1) : ℕ)
  have hmle (x : ℝ) : |moment x| ≤ 1 := by
    dsimp [moment]
    rw [cubeMoment_at _ hj]
    exact translatedCube_abs_le _ _ hb _
  have hmInt : IntegrableOn moment (Icc X (2 * X)) :=
    integrableOn_bounded (by simp) (measurable_moment _ hj _ _) hmle
  have pointwise (x : ℝ) :
      AtomSpec.localCorrelation F g x H ≤ H * (η / 8 + C * moment x) := by
    have bound (pol : M.AdaptedPolynomial) :
        ‖∑ n ∈ (ShortInterval.mk x H).integers, b n * AtomSpec.nilsequence F pol n‖ ≤
          H * (η / 8 + C * moment x) := by
      have htest : ControlledSpec.HasTestBounds.{u,v} k D R R (AtomSpec.nilsequence F pol) :=
        ⟨N, k, le_rfl, M, d, B, F, hD, hRat, hLip, hF.2.1, hF.2.2, pol, rfl⟩
      let I : ShortInterval := ⟨x, H⟩
      let t := CubeSpec.intervalGowers (k + 1) I b
      have ht : 0 ≤ t := Real.rpow_nonneg (Box.intervalCube_nonneg I b hj).2 _
      have hpow := pointwise_moment t r ht hr p
      rw [hp] at hpow
      have hd := (hdual _ htest).1 I b hH
      rw [hmax] at hd
      have hnorm : ‖∑ n ∈ I.integers, b n * AtomSpec.nilsequence F pol n‖ / H =
          ‖I.average (fun n => b n * AtomSpec.nilsequence F pol n)‖ := by
        simp [I, ShortInterval.average, abs_of_pos hHp]
      have hsum : ∑ n ∈ I.integers, ‖b n‖ ≤ H * 2 := by
        calc
          _ ≤ ∑ n ∈ I.integers, (1 : ℝ) := Finset.sum_le_sum fun n _ => hb n
          _ = (I.integers.card : ℝ) := by simp
          _ ≤ _ := (window_count_le x H hHp.le).trans (by linarith)
      rw [mul_comm H]
      apply (div_le_iff₀ hHp).mp
      rw [hnorm]
      have hsum' := (div_le_iff₀ hHp).2 (show ∑ n ∈ I.integers, ‖b n‖ ≤ 2 * H by linarith)
      have hA := mul_le_mul_of_nonneg_left hsum' hζ.le
      have hB := mul_le_mul_of_nonneg_left hpow hQ.le
      change _ ≤ η / 8 + C * moment x
      change _ ≤ ζ * ((∑ n ∈ I.integers, ‖b n‖) / H) + Q * t at hd
      change t ≤ r + r⁻¹ ^ p * moment x at hpow
      change Q * t ≤ Q * (r + r⁻¹ ^ p * moment x) at hB
      dsimp [C]
      nlinarith [hd, hA, hB, hζ'', hQr]
    unfold AtomSpec.localCorrelation
    have : Nonempty M.AdaptedPolynomial := by
      refine ⟨⟨fun _ => 0, fun i => ?_⟩⟩
      obtain ⟨j, _, hj⟩ := B.adapted_tail i
      change (0 : N.Algebra) ∈ M.lieLayer i
      rw [hj]
      exact (basisTail (fun l => B.basis l) j).zero_mem
    exact ciSup_le (f := fun pol : M.AdaptedPolynomial =>
      ‖∑ n ∈ (ShortInterval.mk x H).integers, b n * AtomSpec.nilsequence F pol n‖) bound
  have hmeas : Measurable (fun x : ℝ => AtomSpec.localCorrelation F g x H) :=
    (measurable_of_countable (fun s : Finset ℤ =>
      ⨆ pol : M.AdaptedPolynomial, ‖∑ n ∈ s, b n * AtomSpec.nilsequence F pol n‖)).comp
      ((measurable_of_countable (fun q : ℤ × ℤ => Finset.Ioc q.1 q.2)).comp
        (Int.measurable_floor.prodMk (measurable_id.add_const H).floor))
  have hCorrInt : IntegrableOn (fun x => AtomSpec.localCorrelation F g x H) (Icc X (2 * X)) := by
    apply integrableOn_bounded (C := H * (η / 8 + C)) (by simp) hmeas
    intro x
    have hn : 0 ≤ AtomSpec.localCorrelation F g x H := Real.iSup_nonneg (fun _ => norm_nonneg _)
    rw [abs_of_nonneg hn]
    apply (pointwise x).trans
    refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hHp.le
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hmle x)) hC.le
  have hRightInt : IntegrableOn (fun x => H * (η / 8 + C * moment x)) (Icc X (2 * X)) :=
    ((integrable_const _).add (hmInt.const_mul C)).const_mul H
  have hInt := integral_mono hCorrInt hRightInt pointwise
  change _ ≤ ∫ x in Icc X (2 * X), H * (η / 8 + C * moment x) at hInt
  rw [integral_const_mul, integral_add (integrable_const _) (hmInt.const_mul C),
    integral_const_mul, setIntegral_const, Real.volume_real_Icc_of_le (by linarith)] at hInt
  rw [smul_eq_mul] at hInt
  have hex : η * X * H / 4 ≤ H * (X * (η / 8) + C * (∫ x in Icc X (2 * X), moment x)) := by
    convert hbias.trans hInt using 1
    ring
  have h₁ := (le_div_iff₀ hHp).2 (show (η * X / 4) * H ≤
    H * (X * (η / 8) + C * (∫ x in Icc X (2 * X), moment x)) by
      convert hex using 1
      ring)
  rw [mul_div_cancel_left₀ _ hHp.ne'] at h₁
  unfold meanMoment
  change η / (8 * C) ≤ (∫ x in Icc X (2 * X), moment x) / X
  apply (div_le_div_iff₀ (by positivity) hX).2
  nlinarith


private theorem positiveMoment_of_fixed_bounds
    {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ)
    (hF : AtomSpec.IsFixedObservable B F)
    (hRat : ∃ R : ℝ, 1 ≤ R ∧ B.structureConstantsHeightAtMost R ∧ B.lipschitzNorm F ≤ R)
    (fixed : FixedSpec.modelBiasStatement.{u,v}) (η : ℝ) (hη : 0 < η) :
    ∃ δ X₀ H₀ : ℝ, 0 < δ ∧
      ∀ (X H : ℝ) (f : ArithmeticSequence) (a : ModelPair),
        X₀ ≤ X → H₀ ≤ H → ShortAdmissible X H →
        OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
        η * X * H ≤ AtomSpec.localUniformity F f X H →
        δ ≤ meanMoment (k + 1) (ModelSpec.model f X a) X H := by
  obtain ⟨R, hR, hHeight, hLip⟩ := hRat
  obtain ⟨δ, hδ, hm⟩ := positive_moment_of_test_bounds B F hF d R le_rfl hR hHeight hLip η hη
  obtain ⟨_, _, hfixed⟩ := fixed η hη
  obtain ⟨X₀, H₀, hb⟩ := hfixed B F hF
  refine ⟨δ, X₀, max H₀ 2, hδ, ?_⟩
  intro X H f a hX hH hadm hf hmult ha hbias
  exact hm _ _ _ (model_bounded _ _ _ hf) ((le_max_right _ _).trans hH) hadm.2
    (hb X H f a hX ((le_max_left _ _).trans hH) hadm hf hmult ha hbias).2.2

private theorem positiveIntegerCentres_of_moment
    (hm : positiveMomentStatement.{u,v}) : positiveIntegerCentresStatement.{u,v} := by
  intro N k d M B F hF η hη
  obtain ⟨δ, X₀, H₀, hδ, hmoment⟩ := hm B F hF η hη
  refine ⟨δ / 2, max X₀ (max 1 (4 / δ)), H₀, by positivity, ?_⟩
  intro X H f a hX hH hadm hf hmult ha hbias
  let g := ModelSpec.model f X a
  have hX₁ : 1 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hX₂ : 4 / δ ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hXpos : 0 < X := by linarith
  have hpos := hmoment X H f a ((le_max_left _ _).trans hX) hH hadm hf hmult ha hbias
  have herr := fractionalEndpoints (k + 1) g X H (by omega)
    (model_bounded _ _ _ hf) hX₁ hadm.1.le
  have hsmall : 2 / X ≤ δ / 2 := by
    apply (div_le_iff₀ hXpos).2
    have := (div_le_iff₀ hδ).1 hX₂
    nlinarith
  have hweight : δ / 2 ≤
      (1 - Int.fract H) * integerCentreMean (k + 1) g X ⌊H⌋₊ +
        Int.fract H * integerCentreMean (k + 1) g X (⌊H⌋₊ + 1) := by
    have h := (le_abs_self _).trans herr
    change δ ≤ meanMoment (k + 1) g X H at hpos
    linarith
  have hfloor : (⌊H⌋₊ : ℝ) = (⌊H⌋ : ℝ) := by
    exact_mod_cast (show (⌊H⌋₊ : ℤ) = ⌊H⌋ by
      rw [← Int.floor_toNat, Int.toNat_of_nonneg (Int.floor_nonneg.mpr hadm.1.le)])
  by_cases h₀ : δ / 2 ≤ integerCentreMean (k + 1) g X ⌊H⌋₊
  · refine ⟨⌊H⌋₊, Or.inl rfl, ?_, h₀⟩
    rw [hfloor, abs_le]
    constructor <;> linarith [Int.floor_le H, Int.lt_floor_add_one H]
  · have h₁ : δ / 2 ≤ integerCentreMean (k + 1) g X (⌊H⌋₊ + 1) := by
      by_contra! h₁
      have ht := max_lt (lt_of_not_ge h₀) h₁
      have hleft := mul_le_mul_of_nonneg_left
        (le_max_left (integerCentreMean (k + 1) g X ⌊H⌋₊)
          (integerCentreMean (k + 1) g X (⌊H⌋₊ + 1))) (sub_nonneg.mpr (Int.fract_lt_one H).le)
      have hright := mul_le_mul_of_nonneg_left
        (le_max_right (integerCentreMean (k + 1) g X ⌊H⌋₊)
          (integerCentreMean (k + 1) g X (⌊H⌋₊ + 1))) (Int.fract_nonneg H)
      nlinarith
    have hfract : 0 < Int.fract H := by
      by_contra! h
      have he := le_antisymm h (Int.fract_nonneg H)
      simp [he] at hweight
      exact h₀ hweight
    refine ⟨⌊H⌋₊ + 1, Or.inr ⟨hfract, rfl⟩, ?_, h₁⟩
    rw [Nat.cast_add, Nat.cast_one, hfloor, abs_le]
    constructor <;> linarith [Int.floor_le H, Int.lt_floor_add_one H]

private theorem fixed_bounds
    {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d)
    {F : M.Quotient → ℂ} :
    ∃ R : ℝ, 1 ≤ R ∧ B.structureConstantsHeightAtMost R ∧ B.lipschitzNorm F ≤ R := by
  classical
  choose q hq using (Basis.rationalBrackets B)
  let S : ℕ := ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, rationalHeight (q i j l)
  let R := max 1 (max (S : ℝ) (B.lipschitzNorm F))
  refine ⟨R, le_max_left _ _, ?_, (le_max_right _ _).trans (le_max_right _ _)⟩
  intro i j l
  refine ⟨q i j l, hq i j l, ?_⟩
  have hr : rationalHeight (q i j l) ≤ S :=
    (Finset.single_le_sum (f := fun l => rationalHeight (q i j l)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ l)).trans
      ((Finset.single_le_sum (f := fun j => ∑ l, rationalHeight (q i j l))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, ∑ l, rationalHeight (q i j l))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
  exact (show (rationalHeight (q i j l) : ℝ) ≤ S by exact_mod_cast hr).trans
    ((le_max_left _ _).trans (le_max_right _ _))

theorem positiveMoment : positiveMomentStatement.{u,v} := by
  intro N k d M B F hF η hη
  exact positiveMoment_of_fixed_bounds B F hF (fixed_bounds B (F := F)) Fixed.modelBias η hη

theorem positiveIntegerCentres : positiveIntegerCentresStatement.{u,v} :=
  positiveIntegerCentres_of_moment positiveMoment

end

end LocalUniformity.Cubes
