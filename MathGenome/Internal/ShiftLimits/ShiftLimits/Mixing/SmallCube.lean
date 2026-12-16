import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.SmallCube
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.SmallPrimeIndependence
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCounts
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCs
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Algebra.BigOperators.Intervals

open Filter OrdinaryV89
open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (position conjugateAt cornerProduct)
open scoped BigOperators Topology

namespace ShiftLimits.SmallCube

noncomputable section

private def mean (N : ℕ) (f : ℕ → ℂ) : ℂ :=
  (∑ n ∈ Finset.Ioc N (2 * N), f n) / (N : ℂ)

private theorem intervalMean_nat (N : ℕ) (f : ℕ → ℂ) :
    SmallPrimeModel.intervalMean (N : ℝ) f = mean N f := by
  have hcast : 2 * (N : ℝ) = ((2 * N : ℕ) : ℝ) := by norm_cast
  simp only [SmallPrimeModel.intervalMean, mean, hcast, Nat.floor_natCast, Complex.ofReal_natCast]

private theorem dyadicMean_nat (N : ℕ) (f : ℕ → ℂ) :
    SmallPrimeIndependence.dyadicMean (N : ℝ) f = mean N f := by
  have h : 2 * N - N = N := by omega
  have hcast : 2 * (N : ℝ) = ((2 * N : ℕ) : ℝ) := by norm_cast
  simp only [SmallPrimeIndependence.dyadicMean, mean, hcast, Nat.floor_natCast, Nat.card_Ioc, h]

private theorem norm_mean_le (N : ℕ) (f : ℕ → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ n ∈ Finset.Ioc N (2 * N), ‖f n‖ ≤ B) :
    ‖mean N f‖ ≤ B := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa [mean] using hB
  have hc : (Finset.Ioc N (2 * N)).card = N := by simp [Nat.card_Ioc]; omega
  rw [mean, norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast hN)]
  calc
    ‖∑ n ∈ Finset.Ioc N (2 * N), f n‖ ≤ ∑ n ∈ Finset.Ioc N (2 * N), ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.Ioc N (2 * N), B := Finset.sum_le_sum hf
    _ = B * (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, hc, mul_comm]

private theorem mean_const_mul (N : ℕ) (a : ℂ) (f : ℕ → ℂ) :
    mean N (fun n ↦ a * f n) = a * mean N f := by
  rw [mean, mean, ← Finset.mul_sum, mul_div_assoc]

private theorem mean_sum {ι : Type*} (S : Finset ι) (N : ℕ) (f : ι → ℕ → ℂ) :
    mean N (fun n ↦ ∑ i ∈ S, f i n) = ∑ i ∈ S, mean N (f i) := by
  simp only [mean, Finset.sum_div]
  exact Finset.sum_comm

private theorem mean_shift_bound (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {N b : ℕ} (hb : b ≤ N) (hN : 0 < N) :
    ‖mean N (fun n ↦ f (n + b)) - mean N f‖ ≤ (2 * (b : ℝ)) / N := by
  let a := N + 1
  let z := 2 * N + 1
  have haz : a + b ≤ z := by dsimp [a, z]; omega
  have hsum : (∑ n ∈ Finset.Ico a z, f (n + b)) - (∑ n ∈ Finset.Ico a z, f n) =
      (∑ n ∈ Finset.Ico z (z + b), f n) - (∑ n ∈ Finset.Ico a (a + b), f n) := by
    rw [Finset.sum_Ico_add' f a z b]
    have h₁ := Finset.sum_Ico_consecutive f (m := a) (n := a + b) (k := z)
      (by omega) haz
    have h₂ := Finset.sum_Ico_consecutive f (m := a + b) (n := z) (k := z + b)
      haz (by omega)
    rw [← h₂, ← h₁]
    abel
  have hend (j : ℕ) : ‖∑ n ∈ Finset.Ico j (j + b), f n‖ ≤ (b : ℝ) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ hf n).trans ?_)
    simp [Nat.card_Ico]
  have hI : Finset.Ioc N (2 * N) = Finset.Ico a z := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Ico, a, z]
    omega
  rw [mean, mean, ← sub_div, hI, hsum, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (norm_sub_le _ _).trans (by linarith [hend z, hend a])

private theorem mean_shift_tendsto (X : ℕ → ℕ) (hX : Tendsto X atTop atTop)
    (f : ℕ → ℕ → ℂ) (hf : ∀ k n, ‖f k n‖ ≤ 1) (b : ℕ) :
    Tendsto (fun k ↦ mean (X k) (fun n ↦ f k (n + b)) - mean (X k) (f k))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun k ↦ 2 * (b : ℝ) / (X k : ℝ)) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [hX.eventually_ge_atTop (max b 1)] with k hk
    exact mean_shift_bound _ (hf k) ((le_max_left _ _).trans hk)
      ((le_max_right _ _).trans hk)
  · simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hX)).const_mul (2 * (b : ℝ))

/-- Centring each letter preserves asymptotic factorization. The coefficients
of the subset expansion are bounded even when the centres vary with the row. -/
private theorem centred_discrepancy {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (X : ℕ → ℕ) (f : ℕ → ι → ℕ → ℂ) (a : ℕ → ι → ℂ)
    (ha : ∀ k i, ‖a k i‖ ≤ 1)
    (hind : ∀ T : Finset ι, Tendsto (fun k ↦
      mean (X k) (fun n ↦ ∏ i ∈ T, f k i n) - ∏ i ∈ T, mean (X k) (f k i))
        atTop (𝓝 0)) :
    Tendsto (fun k ↦ mean (X k) (fun n ↦ ∏ i ∈ S, (f k i n - a k i)) -
      ∏ i ∈ S, (mean (X k) (f k i) - a k i)) atTop (𝓝 0) := by
  let coeff (k : ℕ) (T : Finset ι) : ℂ := (-1) ^ T.card * ∏ i ∈ T, a k i
  let d (T : Finset ι) (k : ℕ) :=
    mean (X k) (fun n ↦ ∏ i ∈ S \ T, f k i n) - ∏ i ∈ S \ T, mean (X k) (f k i)
  have ht (T : Finset ι) : Tendsto (fun k ↦ coeff k T * d T k) atTop (𝓝 0) := by
    have hc k : ‖coeff k T‖ ≤ 1 := by
      simp only [coeff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ ha k i)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp (hind (S \ T)))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc k)
  have hsum := tendsto_finsetSum S.powerset (fun T _ ↦ ht T)
  simp only [Finset.sum_const_zero] at hsum
  refine hsum.congr fun k ↦ ?_
  simp_rw [Finset.prod_sub, mul_right_comm ((-1 : ℂ) ^ _) _]
  rw [mean_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro T _
  simp only [d, coeff, mean_const_mul, mul_sub]

private def signed (ε : Bool) (z : ℂ) : ℂ := if ε then star z else z

@[simp] private theorem norm_signed (ε : Bool) (z : ℂ) : ‖signed ε z‖ = ‖z‖ := by
  cases ε <;> simp [signed]

private theorem signed_sub (ε : Bool) (z a : ℂ) :
    signed ε (z - a) = signed ε z - signed ε a := by
  cases ε <;> simp [signed, star_sub]

private theorem mean_signed (ε : Bool) (N : ℕ) (f : ℕ → ℂ) :
    mean N (fun n ↦ signed ε (f n)) = signed ε (mean N f) := by
  cases ε <;> simp [signed, mean, star_div₀, star_sum]

private theorem norm_phase (w : Phase) (n : ℕ) : ‖w.toArithmeticSequence n‖ ≤ 1 := by
  change ‖(w n : ℂ)‖ ≤ 1
  simp

private theorem centred_shifts {ι : Type*} [Fintype ι] [Nonempty ι] (b : ι → ℕ)
    (hb : Function.Injective b) (sign : ι → Bool) (X : ℕ → ℕ) (w : ℕ → Phase)
    (hX : Tendsto X atTop atTop)
    (hs : ∀ k p : ℕ, p.Prime → SmallPrimeModel.cutoff (X k : ℝ) < (p : ℝ) → w k p = 1)
    (hw : Phase.PrimeConvergence w) :
    Tendsto (fun k ↦ mean (X k) (fun n ↦ ∏ i, signed (sign i)
      ((w k).toArithmeticSequence (n + b i) - mean (X k) (w k).toArithmeticSequence)))
      atTop (𝓝 0) := by
  classical
  let f (k : ℕ) (i : ι) (n : ℕ) := signed (sign i) ((w k).toArithmeticSequence (n + b i))
  let a (k : ℕ) (i : ι) := signed (sign i) (mean (X k) (w k).toArithmeticSequence)
  have hind (T : Finset ι) : Tendsto (fun k ↦
      mean (X k) (fun n ↦ ∏ i ∈ T, f k i n) - ∏ i ∈ T, mean (X k) (f k i))
      atTop (𝓝 0) := by
    let e := (Fintype.equivFin T).symm
    let j (i : Fin (Fintype.card T)) : ι := (e i).val
    let q (k : ℕ) (i : Fin (Fintype.card T)) (n : ℕ) :=
      signed (sign (j i)) ((w k).zeroExtend ((n : ℤ) + (b (j i) : ℤ)))
    have hj : Function.Injective j := Subtype.val_injective.comp e.injective
    have hb' : Function.Injective (fun i ↦ (b (j i) : ℤ)) :=
      Int.ofNat_injective.comp (hb.comp hj)
    have hi := SmallPrimeIndependence.independence _ _ (fun k ↦ (X k : ℝ))
      (fun k _ ↦ w k) (sign ∘ j) hb'
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hX)
      (fun k _ p hp hpR ↦ hs k p hp hpR) (fun _ ↦ hw)
    change Tendsto (fun k ↦
      SmallPrimeIndependence.dyadicMean (X k : ℝ) (fun n ↦ ∏ i, q k i n) -
        ∏ i, SmallPrimeIndependence.dyadicMean (X k : ℝ) (q k i)) atTop (𝓝 0) at hi
    simp_rw [dyadicMean_nat] at hi
    have hq k i n (hn : n ∈ Finset.Ioc (X k) (2 * X k)) : q k i n = f k (j i) n := by
      have hpos : 0 < (n : ℤ) + (b (j i) : ℤ) := by
        have := (Finset.mem_Ioc.mp hn).1
        omega
      simp only [q, f]
      rw [Phase.zeroExtend_of_pos _ hpos, ← Nat.cast_add, Int.toNat_natCast, Phase.toArithmeticSequence]
    have hprod (g : ι → ℂ) : (∏ i, g (j i)) = ∏ i ∈ T, g i := by
      change (∏ i, (fun t : T ↦ g t.val) (e i)) = _
      exact (e.prod_comp (fun t : T ↦ g t.val)).trans (Finset.prod_attach T g)
    refine hi.congr fun k ↦ ?_
    congr 1
    · unfold mean
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      simpa only [hq k _ n hn] using hprod (fun i ↦ f k i n)
    · rw [← hprod]
      apply Finset.prod_congr rfl
      intro i _
      unfold mean
      congr 1
      exact Finset.sum_congr rfl fun n hn ↦ hq k i n hn
  have ha k i : ‖a k i‖ ≤ 1 := by
    simpa only [a, norm_signed] using norm_mean_le _ _ zero_le_one (fun n _ ↦ norm_phase _ n)
  have hdiff := centred_discrepancy Finset.univ X f a ha hind
  have hm (i : ι) : Tendsto (fun k ↦ mean (X k) (f k i) - a k i) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [f, a, mean_signed, ← signed_sub, norm_signed] using
      tendsto_zero_iff_norm_tendsto_zero.mp
        (mean_shift_tendsto X hX (fun k ↦ (w k).toArithmeticSequence)
          (fun k n ↦ norm_phase _ _) (b i))
  have hmul := tendsto_finsetProd Finset.univ (fun i _ ↦ hm i)
  have hz : (∏ _ : ι, (0 : ℂ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (Classical.choice ‹Nonempty ι›)) (by rfl)
  rw [hz] at hmul
  simpa only [sub_add_cancel, zero_add, f, a, signed_sub] using hdiff.add hmul

private def centred (N : ℕ) (w : Phase) : ArithmeticSequence :=
  fun n ↦ w.toArithmeticSequence n - mean N w.toArithmeticSequence

private def cubeValue {s : ℕ} (a : ArithmeticSequence) (c : CubeTuple s) (n : ℕ) : ℂ :=
  cornerProduct (fun _ i ↦ zeroExtend a ((n : ℤ) + i)) c.1 c.2

private theorem good_cube_tendsto {s m : ℕ} {c : CubeTuple s} (hc : c ∈ cubes s m)
    (hgood : c ∉ AffineCubeCounts.integerCollisions s m)
    (X : ℕ → ℕ) (w : ℕ → Phase) (hX : Tendsto X atTop atTop)
    (hs : ∀ k p : ℕ, p.Prime → SmallPrimeModel.cutoff (X k : ℝ) < (p : ℝ) → w k p = 1)
    (hw : Phase.PrimeConvergence w) :
    Tendsto (fun k ↦ mean (X k) (cubeValue (centred (X k) (w k)) c)) atTop (𝓝 0) := by
  classical
  let b (v : CubeVertex s) := (position c.1 c.2 v).toNat
  have hpos (v : CubeVertex s) : 0 ≤ position c.1 c.2 v := (mem_cubes.mp hc v).1
  have hcast (v : CubeVertex s) : (b v : ℤ) = position c.1 c.2 v :=
    Int.toNat_of_nonneg (hpos v)
  have hb : Function.Injective b := by
    have hinj : Function.Injective (position c.1 c.2) := by
      by_contra! hn
      exact hgood (Finset.mem_filter.mpr ⟨hc, hn⟩)
    intro i j h
    exact hinj (by simpa only [hcast] using congrArg (fun x : ℕ ↦ (x : ℤ)) h)
  let sign (v : CubeVertex s) : Bool := decide (¬ Even v.card)
  refine (centred_shifts b hb sign X w hX hs hw).congr fun k ↦ ?_
  unfold mean
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  unfold cubeValue cornerProduct
  apply Finset.prod_congr rfl
  intro v _
  have hn0 : 0 < (n : ℤ) + position c.1 c.2 v := by
    have := (Finset.mem_Ioc.mp hn).1
    have := hpos v
    omega
  simp only []
  rw [zeroExtend_positive _ _ hn0, ← hcast v, ← Nat.cast_add, Int.toNat_natCast]
  change signed (sign v) (centred (X k) (w k) (n + b v)) =
    conjugateAt v (centred (X k) (w k) (n + b v))
  by_cases hv : Even v.card <;>
    simp only [sign, signed, conjugateAt, hv, LocalUniformity.conjugate, not_true_eq_false,
      not_false_eq_true, decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true]

private theorem norm_cubeValue_centred {s : ℕ} (N : ℕ) (w : Phase) (c : CubeTuple s) (n : ℕ) :
    ‖cubeValue (centred N w) c n‖ ≤ (2 : ℝ) ^ (2 ^ s : ℕ) := by
  have hβ : ‖mean N w.toArithmeticSequence‖ ≤ 1 :=
    norm_mean_le _ _ zero_le_one (fun j _ ↦ norm_phase w j)
  have hval (i : ℤ) : ‖zeroExtend (centred N w) i‖ ≤ 2 := by
    by_cases hi : 0 < i
    · rw [zeroExtend_positive _ _ hi]
      exact (norm_sub_le _ _).trans (by linarith [norm_phase w i.toNat])
    · simp [zeroExtend_nonpositive _ _ (le_of_not_gt hi)]
  unfold cubeValue cornerProduct
  rw [norm_prod]
  calc
    _ ≤ ∏ _ : CubeVertex s, (2 : ℝ) := Finset.prod_le_prod₀
      (fun _ _ ↦ norm_nonneg _) (fun v _ ↦ by
        have he (z : ℂ) : ‖conjugateAt v z‖ = ‖z‖ := by
          by_cases hv : Even v.card <;> simp [conjugateAt, hv, LocalUniformity.conjugate]
        rw [he]
        exact hval _)
    _ = _ := by simp [Fintype.card_finset]

private theorem word_power {s m : ℕ} (hs : 0 < s) (a : ArithmeticSequence) (n : ℕ) :
    A s m a n ^ (2 ^ s : ℕ) =
      (∑ c ∈ cubes s m, (cubeValue a c n).re) / ((cubes s m).card : ℝ) := by
  have h := congrArg Complex.re
    (AffineCubeCs.intervalCube_power (blockInterval m)
      (fun i ↦ zeroExtend a ((n : ℤ) + i)) hs).2.2
  simpa only [LocalUniformity.CubeSpec.intervalCubeMean, LocalUniformity.finiteAverage,
    Finset.expect_eq_sum_div_card, cubes, ← Complex.ofReal_natCast,
    Complex.div_ofReal_re, Complex.re_sum, Complex.ofReal_re, cubeValue, blockGowers, A]
    using h.symm

private theorem word_nonneg {s m : ℕ} (hs : 0 < s) (a : ArithmeticSequence) (n : ℕ) :
    0 ≤ A s m a n := by
  exact Real.rpow_nonneg
    (AffineCubeCs.intervalCube_power (blockInterval m) (fun i ↦ zeroExtend a ((n : ℤ) + i))
      hs).2.1 _

private theorem mean_word_power {s m N : ℕ} (hs : 0 < s) (a : ArithmeticSequence) :
    (∑ n ∈ Finset.Ioc N (2 * N), (N : ℝ)⁻¹ * A s m a n ^ (2 ^ s : ℕ)) =
      (∑ c ∈ cubes s m, (mean N (cubeValue a c)).re) / ((cubes s m).card : ℝ) := by
  simp only [word_power hs, mean, ← Complex.ofReal_natCast,
    Complex.div_ofReal_re, Complex.re_sum]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_left_comm (N : ℝ)⁻¹, mul_assoc]
  rw [Finset.sum_comm]

private theorem dyadic_word_bound {s m N : ℕ} (hs : 0 < s) (hN : 0 < N)
    (a : ArithmeticSequence) :
    dyadicCubeAverage s m a (N : ℝ) ≤
      ((∑ c ∈ cubes s m, (mean N (cubeValue a c)).re) / ((cubes s m).card : ℝ)) ^
        ((2 ^ s : ℝ)⁻¹) := by
  have hcast : 2 * (N : ℝ) = ((2 * N : ℕ) : ℝ) := by norm_cast
  simp only [dyadicCubeAverage, hcast, Nat.floor_natCast]
  let S := Finset.Ioc N (2 * N)
  have hc : S.card = N := by simp only [S, Nat.card_Ioc]; omega
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hweights : (∑ _ ∈ S, (N : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, hc, mul_inv_cancel₀ hN']
  have h := Real.arith_mean_le_rpow_mean S (fun _ ↦ (N : ℝ)⁻¹) (A s m a)
    (fun _ _ ↦ by positivity) hweights (fun n _ ↦ word_nonneg hs a n)
    (show 1 ≤ (2 : ℝ) ^ s by exact one_le_pow₀ (by norm_num))
  have hp : (2 ^ s : ℝ) = ((2 ^ s : ℕ) : ℝ) := by push_cast; rfl
  simp only [S, one_div, hp, Real.rpow_natCast, mean_word_power hs] at h
  simpa only [div_eq_mul_inv, Finset.sum_mul, mul_comm (N : ℝ)⁻¹, hp] using h

/-- For each fixed length, the centred small-prime word has small dyadic upper mean. -/
theorem centred_bound : Spec.centredBound := by
  classical
  intro s hs
  obtain ⟨C, hC, hcount⟩ := AffineCubeCounts.integer_collision_bound s
  let B : ℝ := (2 : ℝ) ^ (2 ^ s : ℕ)
  let p : ℝ := (2 ^ s : ℝ)⁻¹
  refine ⟨(B * C) ^ p, by positivity, ?_⟩
  intro X w hX hcut hw m hm
  simp only [intervalMean_nat]
  let a k := centred (X k) (w k)
  let bad := AffineCubeCounts.integerCollisions s m
  let good := (cubes s m).filter (fun c ↦ c ∉ bad)
  let D : ℝ := (cubes s m).card
  let M (k : ℕ) (c : CubeTuple s) := (mean (X k) (cubeValue (a k) c)).re
  let g (k : ℕ) := (∑ c ∈ good, M k c) / D
  let F (k : ℕ) := dyadicCubeAverage s m (a k) (X k : ℝ)
  have hg : Tendsto g atTop (𝓝 0) := by
    have hterm (c : CubeTuple s) (hc : c ∈ good) : Tendsto (fun k ↦ M k c) atTop (𝓝 0) := by
      obtain ⟨hcube, hgood⟩ := Finset.mem_filter.mp hc
      simpa only [M, Function.comp_def, Complex.zero_re] using
        (Complex.continuous_re.tendsto 0).comp (good_cube_tendsto hcube hgood X w hX hcut hw)
    simpa [g] using (tendsto_finsetSum good hterm).div_const D
  have hbad k c : M k c ≤ B :=
    (Complex.re_le_norm _).trans (norm_mean_le _ _ (by positivity)
      (fun n _ ↦ norm_cubeValue_centred _ _ _ _))
  have hsplit k : (∑ c ∈ cubes s m, M k c) = (∑ c ∈ good, M k c) + ∑ c ∈ bad, M k c := by
    have hfilter : (cubes s m).filter (fun c ↦ c ∈ bad) = bad := by
      ext c
      exact Finset.mem_filter.trans
        ⟨fun h ↦ h.2, fun h ↦ ⟨(Finset.mem_filter.mp h).1, h⟩⟩
    simpa only [good, hfilter, add_comm] using
      (Finset.sum_filter_add_sum_filter_not (cubes s m) (fun c ↦ c ∈ bad) (M k)).symm
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hB : 0 ≤ B := by positivity
  have hD : 0 ≤ D := by positivity
  have hp : 0 ≤ p := by positivity
  let H (k : ℕ) := (g k + B * C / (m : ℝ)) ^ p
  have hupper : ∀ᶠ k in atTop, F k ≤ H k := by
    filter_upwards [hX.eventually_ge_atTop 1] with k hk
    apply (dyadic_word_bound (by omega : 0 < s) hk (a k)).trans
    apply Real.rpow_le_rpow _ _ hp
    · rw [← mean_word_power (by omega : 0 < s)]
      exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (by positivity)
        (pow_nonneg (word_nonneg (by omega) _ _) _)
    · change (∑ c ∈ cubes s m, M k c) / D ≤ g k + B * C / (m : ℝ)
      rw [hsplit, add_div]
      apply add_le_add_right
      calc
        (∑ c ∈ bad, M k c) / D ≤ (∑ _ ∈ bad, B) / D :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ ↦ hbad k c) hD
        _ = B * ((bad.card : ℝ) / D) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ B * C / (m : ℝ) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (hcount m hm) hB
  have hnonneg k : 0 ≤ F k :=
    div_nonneg (Finset.sum_nonneg fun n _ ↦ word_nonneg (by omega) _ _) (by positivity)
  have hH : Tendsto H atTop (𝓝 ((B * C / (m : ℝ)) ^ p)) := by
    have h := (Real.continuous_rpow_const hp).tendsto (B * C / (m : ℝ))
    exact h.comp (by simpa using hg.add_const (B * C / (m : ℝ)))
  change limsup F atTop ≤ (B * C) ^ p * (m : ℝ) ^ (-p)
  calc
    limsup F atTop ≤ limsup H atTop :=
      limsup_le_limsup hupper (isCoboundedUnder_le_of_le _ hnonneg) hH.isBoundedUnder_le
    _ = _ := by
      rw [hH.limsup_eq, Real.div_rpow (by positivity) hm'.le, Real.rpow_neg hm'.le, div_eq_mul_inv]

end
end ShiftLimits.SmallCube
