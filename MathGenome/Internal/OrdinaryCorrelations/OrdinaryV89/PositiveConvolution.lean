import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PositiveConvolution
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApSeries
import Mathlib.Algebra.BigOperators.Module

open Filter Finset MeasureTheory
open scoped Topology ComplexOrder ContDiff

namespace OrdinaryV89.PositiveConvolution

noncomputable section

abbrev harmonicConstant := @PositiveConvolutionSpec.harmonicConstant
abbrev divisorSum := @PositiveConvolutionSpec.divisorSum
abbrev weightedSum := @PositiveConvolutionSpec.weightedSum

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

private lemma divisorSum_eq (χ : DirichletCharacter ℂ q) (n : ℕ) :
    divisorSum χ n = (χ.zetaMul n).re := by
  rw [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply]
  simp only [divisorSum, PositiveConvolutionSpec.divisorSum, Complex.re_sum]
  exact sum_congr rfl fun d hd => congrArg Complex.re
    (χ.apply_eq_toArithmeticFunction_apply ((Nat.pos_of_mem_divisors hd).ne'))

private lemma divisorSum_nonneg (hχ : χ.IsQuadratic) (n : ℕ) :
    0 ≤ divisorSum χ n := by
  rw [divisorSum_eq]
  exact (Complex.le_def.mp (χ.zetaMul_nonneg hχ.sq_eq_one n)).1

omit [NeZero q] in
private lemma zetaMul_prime_even_ge_one (hχ : χ.IsQuadratic) {p : ℕ} (hp : p.Prime)
    {k : ℕ} (hk : Even k) : 1 ≤ χ.zetaMul (p ^ k) := by
  rw [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply]
  simp only [toArithmeticFunction, ArithmeticFunction.coe_mk,
    Nat.sum_divisors_prime_pow hp, pow_eq_zero_iff', hp.ne_zero, ne_eq, false_and, ↓reduceIte,
    Nat.cast_pow, map_pow]
  rcases hχ (p : ZMod q) with h | h | h
  · rw [Finset.sum_range_succ']
    simp [h]
  · simp [h]
  · simp [h, neg_one_geom_sum, Nat.even_add_one, hk]

theorem divisorSumBound : PositiveConvolutionSpec.divisorSumBoundStatement := by
  classical
  intro q _ χ hχ n hn
  change (if IsSquare n then (1 : ℝ) else 0) ≤ divisorSum χ n
  split_ifs with hs
  · rw [divisorSum_eq]
    rcases hs with ⟨m, rfl⟩
    have hm : m ≠ 0 := by rintro rfl; simp at hn
    have hmn : m * m ≠ 0 := mul_ne_zero hm hm
    let P := (m * m).primeFactors
    let F : ℕ → ℂ := fun p => χ.zetaMul (p ^ (m * m).factorization p)
    have hF (p : ℕ) (hp : p ∈ P) : 1 ≤ F p := by
      apply zetaMul_prime_even_ge_one hχ (Nat.prime_of_mem_primeFactors hp)
      rw [← sq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact even_two_mul _
    rw [χ.isMultiplicative_zetaMul.multiplicative_factorization _ hmn]
    change 1 ≤ (∏ p ∈ P, F p).re
    have hprod : ∏ p ∈ P, F p = ∏ p ∈ P, (((F p).re : ℝ) : ℂ) := by
      refine prod_congr rfl fun p hp => Complex.ext (by simp) ?_
      simpa using (Complex.le_def.mp (hF p hp)).2.symm
    rw [hprod, ← Complex.ofReal_prod, Complex.ofReal_re]
    simpa using (Finset.prod_le_prod₀ (s := P) (f := fun _ => (1 : ℝ))
      (fun _ _ => zero_le_one) (fun p hp => (Complex.le_def.mp (hF p hp)).1))
  · exact divisorSum_nonneg hχ n


private lemma character_period (χ : DirichletCharacter ℂ q) (n : ℕ) :
    characterSequence χ (n + q) = characterSequence χ n := by
  change χ ((n + q : ℕ) : ZMod q) = χ (n : ZMod q)
  simp

private lemma character_partial_bound (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (N : ℕ) : |∑ n ∈ range N, (characterSequence χ n).re| ≤ (q : ℝ) := by
  let f : ℕ → ℝ := fun n => (characterSequence χ n).re
  have period : ∀ n, f (n + q) = f n := fun n => congrArg Complex.re (character_period χ n)
  have hq : ∑ n ∈ range q, f n = 0 := by
    have he : ∀ n : Fin q, (ZMod.finEquiv q) n = ((n : ℕ) : ZMod q) := by
      cases q with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ q =>
        intro n
        apply ZMod.val_injective (n := q + 1)
        change (n : ℕ) = (↑(n : ℕ) : ZMod (q + 1)).val
        exact (ZMod.val_cast_of_lt n.isLt).symm
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [f, LocalUniformity.characterSequence, ← he, ← Complex.re_sum]
    change (∑ i, (fun x : ZMod q => χ x) ((ZMod.finEquiv q).toEquiv i)).re = 0
    rw [Equiv.sum_comp, MulChar.sum_eq_zero_of_ne_one hχ, Complex.zero_re]
  change |∑ n ∈ range N, f n| ≤ _
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N < q
    · calc
        |∑ n ∈ range N, f n| ≤ ∑ n ∈ range N, |f n| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ (N : ℝ) := by
          simpa using (sum_le_sum fun n (_ : n ∈ range N) =>
            (Complex.abs_re_le_norm (characterSequence χ n)).trans
              (χ.norm_le_one (n : ZMod q)))
        _ ≤ (q : ℝ) := by exact_mod_cast h.le
    · rw [← Nat.add_sub_of_le (le_of_not_gt h), sum_range_add, hq, zero_add]
      simp_rw [add_comm q, period]
      have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
      exact ih (N - q) (Nat.sub_lt (by omega) hqpos)

private lemma sum_by_parts_bound (u f : ℕ → ℝ) {C : ℝ}
    (hu : ∀ j, |∑ i ∈ range j, u i| ≤ C)
    {m n : ℕ} (hmn : m < n) :
    |∑ i ∈ Ico m n, u i * f i| ≤
      C * (|f (n - 1)| + |f m| + ∑ i ∈ Ico m (n - 1), |f (i + 1) - f i|) := by
  simp_rw [mul_comm (u _)]
  rw [show (∑ i ∈ Ico m n, f i * u i) = ∑ i ∈ Ico m n, f i • u i by rfl,
    Finset.sum_Ico_by_parts f u hmn]
  simp only [smul_eq_mul]
  calc
    _ ≤ |f (n - 1) * ∑ i ∈ range n, u i| + |f m * ∑ i ∈ range m, u i| +
        ∑ i ∈ Ico m (n - 1), |(f (i + 1) - f i) * ∑ j ∈ range (i + 1), u j| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) (abs_sum_le_sum_abs _ _))
    _ ≤ |f (n - 1)| * C + |f m| * C +
        ∑ i ∈ Ico m (n - 1), |f (i + 1) - f i| * C := by
      simp only [abs_mul]
      gcongr
      · exact hu n
      · exact hu m
      · exact hu _
    _ = _ := by rw [← sum_mul]; ring

private lemma harmonic_interval_bound (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    |∑ i ∈ Ico m n, (characterSequence χ i).re / (i : ℝ)| ≤ 2 * q / (m : ℝ) := by
  let f : ℕ → ℝ := fun i => (i : ℝ)⁻¹
  have hf : ∀ i ≥ m, f (i + 1) ≤ f i := by
    intro i hi
    exact inv_anti₀ (by exact_mod_cast hm.trans_le hi) (by exact_mod_cast Nat.le_succ i)
  have htel : ∑ i ∈ Ico m (n - 1), |f (i + 1) - f i| = f m - f (n - 1) := by
    calc
      _ = ∑ i ∈ Ico m (n - 1), (f i - f (i + 1)) :=
        sum_congr rfl fun i hi => by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hf i (mem_Ico.mp hi).1))]
      _ = _ := by
        rw [sum_sub_distrib]
        have H := sum_Ico_add' f m (n - 1) 1
        rw [H, sum_Ico_eq_sub _ (by omega), sum_Ico_eq_sub _ (by omega),
          sum_range_succ (f := f) (n - 1), sum_range_succ (f := f) m]
        ring
  simp_rw [div_eq_mul_inv]
  refine (sum_by_parts_bound _ f (character_partial_bound χ hχ) hmn).trans_eq ?_
  rw [htel, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  unfold f
  ring

theorem harmonicConverges : PositiveConvolutionSpec.harmonicConvergesStatement := by
  intro q _ χ _ hχ
  let S : ℕ → ℝ := fun N => ∑ n ∈ range N, (characterSequence χ n).re / (n : ℝ)
  have hzero : Tendsto (fun m : ℕ => 2 * (q : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 * (q : ℝ))
  have hc : CauchySeq S := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hzero.eventually (gt_mem_nhds hε))
    refine ⟨max N 1, ?_⟩
    intro n hn
    rcases eq_or_lt_of_le hn with he | hlt
    · simpa [← he] using hε
    rw [Real.dist_eq, show S n - S (max N 1) =
      ∑ i ∈ Ico (max N 1) n, (characterSequence χ i).re / (i : ℝ)
      from (sum_Ico_eq_sub _ hn).symm]
    exact (harmonic_interval_bound χ hχ (by omega) hlt).trans_lt (hN _ (le_max_left _ _))
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete hc
  change Tendsto S atTop (𝓝 (limUnder atTop S))
  rwa [hA.limUnder_eq]


theorem weightedLowerBound : PositiveConvolutionSpec.weightedLowerBoundStatement := by
  classical
  intro q _ W _ _ hW hWone
  refine ⟨1 / 8, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (64 : ℝ)] with Y hY
  intro χ hχ _
  let x := Real.sqrt Y
  have hYpos : 0 < Y := by linarith
  have hx2 : x ^ 2 = Y := Real.sq_sqrt hYpos.le
  have hx : 8 ≤ x := Real.le_sqrt_of_sq_le (by norm_num; exact hY)
  let a := ⌈x⌉₊
  let k := ⌊x / 4⌋₊
  have hK : x / 8 ≤ (k : ℝ) := by
    have := Nat.self_sub_floor_lt_one (x / 4)
    dsimp [k]
    linarith
  have ha : x ≤ (a : ℝ) := Nat.le_ceil _
  have ha' : (a : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hk' : (k : ℝ) ≤ x / 4 := Nat.floor_le (by linarith)
  have hidx (j : ℕ) (hj : j ∈ range k) :
      let m := a + j
      0 < m ∧ Y ≤ (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ 2 * Y := by
    have hj' : (j : ℝ) ≤ k := by exact_mod_cast (mem_range.mp hj).le
    have hlow : x ≤ (↑(a + j) : ℝ) := by push_cast; linarith
    have hu : (↑(a + j) : ℝ) ≤ (7 / 5 : ℝ) * x := by push_cast; linarith
    have hpos : (0 : ℝ) < (↑(a + j) : ℝ) := by linarith
    refine ⟨by exact_mod_cast hpos, ?_, ?_⟩
    · rw [← hx2]
      gcongr
    · rw [← hx2]
      calc
        _ ≤ ((7 / 5 : ℝ) * x) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg x]
  let e : ℕ ↪ ℕ := ⟨fun j => (a + j) ^ 2, by
    intro i j hij
    change (a + i) ^ 2 = (a + j) ^ 2 at hij
    exact Nat.add_left_cancel ((Nat.pow_left_injective (by decide : 2 ≠ 0)) hij)⟩
  let F : ℕ → ℝ := fun n => divisorSum χ n * W ((n : ℝ) / Y)
  change 1 / 8 * x ≤ ∑ n ∈ range (⌊3 * Y⌋₊ + 1), F n
  calc
    _ ≤ (k : ℝ) := by linarith
    _ = ∑ j ∈ range k, (1 : ℝ) := by simp
    _ ≤ ∑ j ∈ range k, F (e j) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hm, hlow, hu⟩ := hidx j hj
      have hsq : IsSquare (e j) := ⟨a + j, by simp [e, sq]⟩
      have hd := divisorSumBound χ hχ (e j) (show 0 < (a + j) ^ 2 by positivity)
      rw [ite_eq_left hsq] at hd
      have hw := hWone ((e j : ℕ) / (Y : ℝ)) (by
        constructor
        · apply (le_div_iff₀ hYpos).mpr
          rw [one_mul]
          change Y ≤ (((a + j) ^ 2 : ℕ) : ℝ)
          exact_mod_cast hlow
        · apply (div_le_iff₀ hYpos).mpr
          change (((a + j) ^ 2 : ℕ) : ℝ) ≤ 2 * Y
          exact_mod_cast hu)
      exact one_le_mul_of_one_le_of_one_le hd hw
    _ = ∑ n ∈ (range k).map e, F n := (sum_map _ _ _).symm
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => mul_nonneg
        (divisorSum_nonneg hχ n) (hW _))
      intro n hn
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hn
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply (Nat.le_floor_iff (by positivity)).mpr
      have hu := (hidx j hj).2.2
      change (((a + j) ^ 2 : ℕ) : ℝ) ≤ 3 * Y
      push_cast at hu ⊢
      linarith

private lemma harmonic_tail_bound (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic)
    (hne : χ ≠ 1) {D : ℕ} (hD : 0 < D) :
    |harmonicConstant χ - ∑ d ∈ Ico 1 D, (characterSequence χ d).re / (d : ℝ)|
      ≤ 2 * q / (D : ℝ) := by
  have hD' : 1 ≤ D := hD
  rw [sum_Ico_eq_sub _ hD', sum_range_one, Nat.cast_zero, div_zero, sub_zero]
  apply le_of_tendsto ((harmonicConverges χ hχ hne).sub_const
    (∑ d ∈ range D, (characterSequence χ d).re / (d : ℝ))).abs
  filter_upwards [eventually_gt_atTop D] with n hn
  rw [← sum_Ico_eq_sub _ hn.le]
  exact harmonic_interval_bound χ hne hD hn


private lemma weight_zero {W : ℝ → ℝ}
    (hs : Function.support W ⊆ Set.Ioo (1 / 2 : ℝ) 3) {x : ℝ}
    (hx : x ≤ 1 / 2 ∨ 3 ≤ x) : W x = 0 := by
  by_contra h
  obtain ⟨hl, hu⟩ := hs (Function.mem_support.mpr h)
  exact hx.elim (not_lt_of_ge · hl) (not_lt_of_ge · hu)

private lemma trapezoidal_weight_bound {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W)
    (hs : Function.support W ⊆ Set.Ioo (1 / 2 : ℝ) 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ) (N : ℕ), 0 < h → h ≤ 1 → 3 ≤ (N : ℝ) * h →
      |(∑ m ∈ Ico 1 N, W ((m : ℝ) * h)) - (∫ x, W x) / h| ≤ C * h := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := 4)).exists_bound_of_continuousOn
    ((hW.continuous_iteratedDeriv 2 (by simp)).continuousOn)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  refine ⟨C, hC0, ?_⟩
  intro h N hh h1 hN
  let M := ⌈3 / h⌉₊
  have hM : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hMh : 3 ≤ (M : ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have hMh' : (M : ℝ) * h ≤ 4 := by
    have H := Nat.ceil_lt_add_one (show 0 ≤ 3 / h by positivity)
    have := (lt_div_iff₀ hh).mp (lt_of_lt_of_eq H (show 3 / h + 1 = (3 + h) / h by field_simp))
    linarith
  have hMN : M ≤ N := Nat.ceil_le.mpr ((div_le_iff₀ hh).mpr hN)
  have hzero : W 0 = 0 := weight_zero hs (Or.inl (by norm_num))
  have hzero' : W ((M : ℝ) * h) = 0 := weight_zero hs (Or.inr hMh)
  have hsum : ∑ m ∈ Ico 1 N, W ((m : ℝ) * h) = ∑ m ∈ Ico 1 M, W ((m : ℝ) * h) := by
    symm
    refine sum_subset (fun m hm => mem_Ico.mpr ⟨(mem_Ico.mp hm).1,
      (mem_Ico.mp hm).2.trans_le hMN⟩) (fun m hm hm' => weight_zero hs (Or.inr ?_))
    have : M ≤ m := by
      by_contra! hm''
      exact hm' (mem_Ico.mpr ⟨(mem_Ico.mp hm).1, hm''⟩)
    exact hMh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast this) hh.le)
  have hMint : (∫ x in (0 : ℝ)..(M : ℝ) * h, W x) = ∫ x, W x :=
    intervalIntegral.integral_eq_integral_of_support_subset (fun x hx =>
      ⟨by linarith [(hs hx).1], (hs hx).2.le.trans hMh⟩)
  have hMreal : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hTrap : trapezoidal_integral W M 0 ((M : ℝ) * h) =
      h * ∑ m ∈ Ico 1 M, W ((m : ℝ) * h) := by
    simp only [trapezoidal_integral, sub_zero, hzero, hzero', add_zero, zero_div, zero_add]
    have H (t : ℝ) : t * ((M : ℝ) * h) / (M : ℝ) = t * h := by field_simp
    rw [show (M : ℝ) * h / (M : ℝ) = h by field_simp]
    simp_rw [H, ← Nat.cast_add_one]
    rw [Finset.range_eq_Ico, sum_Ico_add' (fun m : ℕ => W ((m : ℝ) * h)) 0 (M - 1) 1,
      zero_add, Nat.sub_add_cancel hM]
  have hbound (x : ℝ) : |iteratedDerivWithin 2 W (Set.uIcc 0 ((M : ℝ) * h)) x| ≤ C := by
    by_cases hx : x ∈ Set.uIcc 0 ((M : ℝ) * h)
    · rw [iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_uIcc (show (0 : ℝ) ≠ (M : ℝ) * h by linarith)) (hW.of_le (by simp)).contDiffAt hx]
      rw [← Real.norm_eq_abs]
      rw [Set.uIcc_of_le (show (0 : ℝ) ≤ (M : ℝ) * h by linarith)] at hx
      exact hC x ⟨hx.1, hx.2.trans hMh'⟩
    · rw [iteratedDerivWithin_succ, derivWithin_zero_of_notMem_closure]
      · simpa using hC0
      · rwa [Set.uIcc, closure_Icc]
  have H := trapezoidal_error_le_of_c2 (a := 0) (b := (M : ℝ) * h)
    (hW.of_le (by simp)).contDiffOn hbound hM
  rw [trapezoidal_error, hTrap, hMint, sub_zero, abs_of_nonneg (show (0 : ℝ) ≤ (M : ℝ) * h by linarith)] at H
  rw [hsum, ← mul_le_mul_iff_right₀ hh]
  nth_rw 1 [← abs_of_pos hh]
  rw [← abs_mul]
  have heq : h * ((∑ m ∈ Ico 1 M, W ((m : ℝ) * h)) - (∫ x, W x) / h) =
      h * (∑ m ∈ Ico 1 M, W ((m : ℝ) * h)) - ∫ x, W x := by field_simp
  rw [heq]
  refine H.trans ?_
  have hcalc : ((M : ℝ) * h) ^ 3 * C / (12 * (M : ℝ) ^ 2) =
      ((M : ℝ) * h) * (C * h ^ 2) / 12 := by field_simp
  rw [hcalc]
  nlinarith [mul_nonneg (show 0 ≤ 4 - (M : ℝ) * h by linarith)
    (mul_nonneg hC0 (sq_nonneg h)), mul_nonneg hC0 (sq_nonneg h)]


private lemma periodic_weight_bound
    {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W)
    (hs : Function.support W ⊆ Set.Ioo (1 / 2 : ℝ) 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (h : ℝ) (D N : ℕ), 0 < h → 3 ≤ (N : ℝ) * h →
        |∑ d ∈ Ico D N, (characterSequence χ d).re * W ((d : ℝ) * h)| ≤ C := by
  have hc : HasCompactSupport W :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 3))
      (hs.trans Set.Ioo_subset_Icc_self)
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hW.continuous
  obtain ⟨B, hB⟩ := hc.deriv.exists_bound_of_continuous
    (hW.continuous_deriv (by simp))
  have hA0 := (norm_nonneg (W 0)).trans (hA 0)
  have hB0 := (norm_nonneg (deriv W 0)).trans (hB 0)
  refine ⟨q * (2 * A + 3 * B), by positivity, ?_⟩
  intro χ hne h D N hh hN
  let M := ⌈3 / h⌉₊
  have hM : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hMh : 3 ≤ (M : ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have hMN : M ≤ N := Nat.ceil_le.mpr ((div_le_iff₀ hh).mpr hN)
  have hM' : (↑(M - 1) : ℝ) * h ≤ 3 := by
    have H := Nat.ceil_lt_add_one (show 0 ≤ 3 / h by positivity)
    change (M : ℝ) < 3 / h + 1 at H
    rw [Nat.cast_sub hM, Nat.cast_one, ← le_div_iff₀ hh]
    linarith
  have hsum : ∑ d ∈ Ico D N, (characterSequence χ d).re * W ((d : ℝ) * h) =
      ∑ d ∈ Ico D M, (characterSequence χ d).re * W ((d : ℝ) * h) := by
    symm
    refine sum_subset (fun m hm => mem_Ico.mpr ⟨(mem_Ico.mp hm).1,
      (mem_Ico.mp hm).2.trans_le hMN⟩) (fun m hm hm' => ?_)
    have : M ≤ m := by
      by_contra! hm''
      exact hm' (mem_Ico.mpr ⟨(mem_Ico.mp hm).1, hm''⟩)
    rw [weight_zero hs (Or.inr (hMh.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast this) hh.le))), mul_zero]
  rw [hsum]
  by_cases hDM : D < M
  · refine (sum_by_parts_bound _ _ (character_partial_bound χ hne) hDM).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
    have hdiff (i : ℕ) :
        |W ((↑(i + 1) : ℝ) * h) - W ((i : ℝ) * h)| ≤ B * h := by
      have H := convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun x _ => hW.differentiable (by simp) x) (fun x _ => hB x)
        (Set.mem_univ ((i : ℝ) * h)) (Set.mem_univ ((↑(i + 1) : ℝ) * h))
      have he : ((i : ℝ) + 1) * h - (i : ℝ) * h = h := by ring
      simpa [Real.norm_eq_abs, he, abs_of_pos hh] using H
    have hvar : (∑ i ∈ Ico D (M - 1),
          |W ((↑(i + 1) : ℝ) * h) - W ((i : ℝ) * h)|) ≤ 3 * B := by
      calc
        _ ≤ ∑ _ ∈ Ico D (M - 1), B * h := sum_le_sum (fun i _ => hdiff i)
        _ = (↑(M - 1 - D) : ℝ) * (B * h) := by simp [Nat.card_Ico, nsmul_eq_mul]
        _ ≤ (↑(M - 1) : ℝ) * (B * h) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (by positivity)
        _ ≤ _ := by
          nlinarith [mul_le_mul_of_nonneg_left hM' hB0]
    have hleft := hA ((↑(M - 1) : ℝ) * h)
    have hright := hA ((D : ℝ) * h)
    simp only [Real.norm_eq_abs] at hleft hright
    linarith
  · simp [Ico_eq_empty_of_le (le_of_not_gt hDM), show 0 ≤ (q : ℝ) * (2 * A + 3 * B) by positivity]

private lemma weightedSum_rectangle (χ : DirichletCharacter ℂ q) {W : ℝ → ℝ}
    (hs : Function.support W ⊆ Set.Ioo (1 / 2 : ℝ) 3) {Y : ℝ} (hY : 0 < Y) :
    let N := ⌊3 * Y⌋₊ + 1
    weightedSum χ W Y =
      ∑ d ∈ Ico 1 N, ∑ m ∈ Ico 1 N, (characterSequence χ d).re * W ((↑(d * m) : ℝ) / Y) := by
  classical
  intro N
  let S := Ico 1 N ×ˢ Ico 1 N
  let mulIndex : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  let f : ℕ × ℕ → ℝ := fun p =>
    (characterSequence χ p.1).re * W ((mulIndex p : ℝ) / Y)
  have hfilter (n : ℕ) (hn : n ∈ range N) :
      n.divisorsAntidiagonal = S.filter (fun p => mulIndex p = n) := by
    ext p
    simp only [Nat.mem_divisorsAntidiagonal, mem_filter, S, mem_product, mem_Ico, mulIndex]
    constructor
    · rintro ⟨he, hne⟩
      rw [← he] at hne
      have hd : 1 ≤ p.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul hne)
      have hm : 1 ≤ p.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul hne)
      refine ⟨⟨⟨hd, ?_⟩, ⟨hm, ?_⟩⟩, he⟩
      · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (he ▸ hne)) ⟨_, he.symm⟩).trans_lt (mem_range.mp hn)
      · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (he ▸ hne)) ⟨_, he.symm.trans (mul_comm ..)⟩).trans_lt
          (mem_range.mp hn)
    · rintro ⟨⟨hd, hm⟩, he⟩
      exact ⟨he, he ▸ Nat.ne_of_gt (Nat.mul_pos hd.1 hm.1)⟩
  change ∑ n ∈ range N, PositiveConvolutionSpec.divisorSum χ n * W ((n : ℝ) / Y) = _
  calc
    _ = ∑ n ∈ range N, ∑ p ∈ S with mulIndex p = n, f p := by
      apply sum_congr rfl
      intro n hn
      rw [← hfilter n hn, PositiveConvolutionSpec.divisorSum, sum_mul]
      calc
        _ = ∑ p ∈ n.divisorsAntidiagonal, (characterSequence χ p.1).re * W ((n : ℝ) / Y) :=
          (Nat.sum_divisorsAntidiagonal (fun d _ => (characterSequence χ d).re * W ((n : ℝ) / Y))).symm
        _ = _ := sum_congr rfl fun p hp => by
          dsimp only [f]
          rw [show mulIndex p = n from (Nat.mem_divisorsAntidiagonal.mp hp).1]
    _ = ∑ p ∈ S with mulIndex p ∈ range N, f p :=
      sum_fiberwise_eq_sum_filter S (range N) mulIndex f
    _ = ∑ p ∈ S, f p := by
      refine sum_subset (filter_subset _ _) (fun p hp hp' => ?_)
      have hh : N ≤ mulIndex p := by
        simpa [hp, not_lt] using hp'
      have hcut : 3 * Y < (N : ℝ) := Nat.lt_of_floor_lt (Nat.lt_succ_self _)
      dsimp only [f]
      rw [weight_zero hs (Or.inr ((le_div_iff₀ hY).mpr
        (hcut.le.trans (by exact_mod_cast hh)))), mul_zero]
    _ = _ := sum_product _ _ _


theorem weightedEstimate : PositiveConvolutionSpec.weightedEstimateStatement := by
  intro q _ W hW hs _ _
  obtain ⟨T, hT, htrap⟩ := trapezoidal_weight_bound hW hs
  obtain ⟨B, hB, hperiod⟩ := periodic_weight_bound (q := q) hW hs
  let I := ∫ t, W t
  refine ⟨T + 3 * B + 2 * (q : ℝ) * |I|, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
  intro χ hχ hne
  have hYpos : 0 < Y := by linarith
  let x := Y ^ (1 / 3 : ℝ)
  have hx : 1 ≤ x := Real.one_le_rpow hY (by norm_num)
  have hxpos : 0 < x := by linarith
  have hx3 : x ^ 3 = Y := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
    norm_num
  have hx2Y : x ^ 2 ≤ Y := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg x)]
  let D := ⌊x ^ 2⌋₊ + 1
  let N := ⌊3 * Y⌋₊ + 1
  let K := ⌊3 * Y / (D : ℝ)⌋₊ + 1
  have hD : 0 < D := Nat.succ_pos _
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have hDlo : x ^ 2 ≤ (D : ℝ) := (Nat.lt_of_floor_lt (Nat.lt_succ_self _)).le
  have hNlo : 3 * Y ≤ (N : ℝ) := (Nat.lt_of_floor_lt (Nat.lt_succ_self _)).le
  have hKlo : 3 * Y / (D : ℝ) ≤ (K : ℝ) := (Nat.lt_of_floor_lt (Nat.lt_succ_self _)).le
  have hDhi : (↑(D - 1) : ℝ) ≤ x ^ 2 := by
    simpa [D] using Nat.floor_le (sq_nonneg x)
  have hKhi : (↑(K - 1) : ℝ) ≤ 3 * Y / (D : ℝ) := by
    simpa [K] using Nat.floor_le (div_nonneg (by positivity : 0 ≤ 3 * Y) hDr.le)
  have hDN : D ≤ N := Nat.succ_le_succ (Nat.floor_mono (hx2Y.trans (by linarith)))
  have hKN : K ≤ N := Nat.succ_le_succ (Nat.floor_mono
    (div_le_self (by positivity) (by exact_mod_cast hD)))
  have hYdiv : Y / (D : ℝ) ≤ x := (div_le_iff₀ hDr).mpr <| by
    nlinarith [mul_le_mul_of_nonneg_left hDlo hxpos.le]
  let u : ℕ → ℝ := fun n => (characterSequence χ n).re
  let F : ℕ → ℕ → ℝ := fun d m => u d * W ((d : ℝ) * m / Y)
  let small := ∑ d ∈ Ico 1 D, ∑ m ∈ Ico 1 N, F d m
  let large := ∑ d ∈ Ico D N, ∑ m ∈ Ico 1 N, F d m
  let main := Y * (∑ d ∈ Ico 1 D, u d / (d : ℝ)) * I
  have hsplit : weightedSum χ W Y = small + large := by
    rw [weightedSum_rectangle χ hs hYpos]
    push_cast
    exact (sum_Ico_consecutive _ hD hDN).symm
  -- Apply the trapezoidal rule to each divisor below the cutoff.
  have hsmall : |small - main| ≤ T * x := by
    have hm : main = ∑ d ∈ Ico 1 D, u d * (I / ((d : ℝ) / Y)) := by
      unfold main
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun d hd => ?_
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero
        (by have := (mem_Ico.mp hd).1; omega : d ≠ 0)).ne'
      field_simp
    unfold small
    rw [hm, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Ico 1 D, T * (x ^ 2 / Y) := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hd1, hdD⟩ := mem_Ico.mp hd
        have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd1
        have hdle : (d : ℝ) ≤ x ^ 2 := (show (d : ℝ) ≤ ↑(D - 1) by
          exact_mod_cast Nat.le_sub_one_of_lt hdD).trans hDhi
        have hh : 0 < (d : ℝ) / Y := by positivity
        have hh1 : (d : ℝ) / Y ≤ 1 := (div_le_one hYpos).mpr (hdle.trans hx2Y)
        have hhN : 3 ≤ (N : ℝ) * ((d : ℝ) / Y) := by
          have H := mul_le_mul hNlo hdr (by norm_num : 0 ≤ (1 : ℝ)) (Nat.cast_nonneg N)
          rw [← mul_div_assoc, le_div_iff₀ hYpos]
          simpa using H
        have hb := htrap ((d : ℝ) / Y) N hh hh1 hhN
        have hu : |u d| ≤ 1 :=
          (Complex.abs_re_le_norm _).trans (χ.norm_le_one (d : ZMod q))
        unfold F
        rw [← mul_sum, ← mul_sub, abs_mul]
        have he (m : ℕ) : (d : ℝ) * m / Y = (m : ℝ) * ((d : ℝ) / Y) := by ring
        simp_rw [he]
        exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans <| by
          rw [one_mul]
          exact hb.trans (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hdle hYpos.le) hT)
      _ = (↑(D - 1) : ℝ) * (T * (x ^ 2 / Y)) := by simp [Nat.card_Ico, nsmul_eq_mul]
      _ ≤ x ^ 2 * (T * (x ^ 2 / Y)) :=
        mul_le_mul_of_nonneg_right hDhi (by positivity)
      _ = T * x := by rw [← hx3]; field_simp
  -- In the complementary range, sum over the complementary divisor first.
  have hlarge : |large| ≤ 3 * B * x := by
    have he : large = ∑ m ∈ Ico 1 K, ∑ d ∈ Ico D N, F d m := by
      unfold large
      rw [sum_comm]
      symm
      refine sum_subset (fun m hm => mem_Ico.mpr ⟨(mem_Ico.mp hm).1,
        (mem_Ico.mp hm).2.trans_le hKN⟩) (fun m hm hm' => sum_eq_zero fun d hd => ?_)
      have hKm : K ≤ m := by by_contra! h; exact hm' (mem_Ico.mpr ⟨(mem_Ico.mp hm).1, h⟩)
      have hDm : 3 * Y ≤ (d : ℝ) * m := by
        refine ((div_le_iff₀ hDr).mp hKlo).trans ?_
        rw [mul_comm (K : ℝ)]
        exact mul_le_mul (by exact_mod_cast (mem_Ico.mp hd).1) (by exact_mod_cast hKm)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      simp [F, weight_zero hs (Or.inr ((le_div_iff₀ hYpos).mpr hDm))]
    rw [he]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Ico 1 K, B := by
        apply sum_le_sum
        intro m hm
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (mem_Ico.mp hm).1
        have hh : 0 < (m : ℝ) / Y := by positivity
        have hhN : 3 ≤ (N : ℝ) * ((m : ℝ) / Y) := by
          rw [← mul_div_assoc, le_div_iff₀ hYpos]
          exact hNlo.trans (le_mul_of_one_le_right (Nat.cast_nonneg N) hm1)
        simpa only [F, u, mul_div_assoc] using hperiod χ hne ((m : ℝ) / Y) D N hh hhN
      _ = (↑(K - 1) : ℝ) * B := by simp [Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (3 * Y / (D : ℝ)) * B := mul_le_mul_of_nonneg_right hKhi hB
      _ ≤ 3 * B * x := by rw [mul_div_assoc]; nlinarith [mul_le_mul_of_nonneg_left hYdiv hB]
  -- Complete the harmonic series using the uniform interval bound.
  have hmain : |main - Y * harmonicConstant χ * I| ≤ (2 * (q : ℝ) * |I|) * x := by
    have htail := harmonic_tail_bound χ hχ hne hD
    have he : main - Y * harmonicConstant χ * I =
        -(Y * I * (harmonicConstant χ - ∑ d ∈ Ico 1 D, u d / (d : ℝ))) := by
      unfold main; ring
    rw [he, abs_neg, abs_mul, abs_mul, abs_of_pos hYpos]
    have hb := mul_le_mul_of_nonneg_left htail (show 0 ≤ Y * |I| by positivity)
    refine hb.trans ?_
    calc
      _ = (2 * (q : ℝ) * |I|) * (Y / (D : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hYdiv (by positivity)
  change |weightedSum χ W Y - Y * harmonicConstant χ * I| ≤
    (T + 3 * B + 2 * (q : ℝ) * |I|) * x
  rw [hsplit, show small + large - Y * harmonicConstant χ * I =
    ((small - main) + large) + (main - Y * harmonicConstant χ * I) by ring]
  exact (abs_add_le _ _).trans <| (add_le_add ((abs_add_le _ _).trans (add_le_add hsmall hlarge))
    hmain).trans_eq (by ring)


theorem harmonicPositive : PositiveConvolutionSpec.harmonicPositiveStatement := by
  intro q _ χ hχ hne
  let W : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hs : Function.support (W : ℝ → ℝ) ⊆ Set.Ioo (1 / 2 : ℝ) 3 := by
    rw [W.support_eq]
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    obtain ⟨hl, hu⟩ := abs_lt.mp hx
    change -(3 / 4 : ℝ) < x - 3 / 2 at hl
    change x - (3 / 2 : ℝ) < 3 / 4 at hu
    exact ⟨by linarith, by linarith⟩
  have hone (x : ℝ) (hx : x ∈ Set.Icc (1 : ℝ) 2) : 1 ≤ W x := by
    rw [W.one_of_mem_closedBall]
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -(1 / 2 : ℝ) ≤ x - 3 / 2 ∧ x - 3 / 2 ≤ 1 / 2
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨c, hc, hlower⟩ := weightedLowerBound (q := q) W W.contDiff hs W.nonneg' hone
  obtain ⟨C, _, hupper⟩ := weightedEstimate (q := q) W W.contDiff hs W.nonneg' hone
  have hI : 0 ≤ ∫ x, W x := integral_nonneg W.nonneg'
  by_contra! hA
  have hlarge : ∀ᶠ Y : ℝ in atTop, C / c + 1 ≤ Y ^ (1 / 6 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).eventually
      (eventually_ge_atTop _)
  have hevent : ∀ᶠ Y : ℝ in atTop, False := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hlower, hupper, hlarge] with Y hY hL hU hG
    have hYpos : 0 < Y := by linarith
    have hx : 0 < Y ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hYpos _
    have hmain : Y * harmonicConstant χ * (∫ x, W x) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hYpos.le hA) hI
    have H' : c * Real.sqrt Y ≤ C * Y ^ (1 / 3 : ℝ) :=
      (hL χ hχ hne).trans <| (show weightedSum χ W Y ≤ _ by linarith only [hmain]).trans <|
        (le_abs_self _).trans (hU χ hχ hne)
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = 1 / 3 + 1 / 6 by norm_num,
      Real.rpow_add hYpos] at H'
    have H'' : c * Y ^ (1 / 6 : ℝ) ≤ C :=
      (mul_le_mul_iff_right₀ hx).mp (by linarith only [H'])
    exact (not_le_of_gt (by linarith : C / c < C / c + 1))
      (hG.trans ((le_div_iff₀ hc).mpr (by linarith only [H''])))
  obtain ⟨_, hfalse⟩ := hevent.exists
  exact hfalse

private def eulerLog (ψ : DirichletCharacter ℂ q) (s : ℝ) (p : Nat.Primes) : ℂ :=
  -Complex.log (1 - ψ (p.val : ZMod q) * (p.val : ℂ) ^ (-(s : ℂ)))

omit [NeZero q] in
private lemma eulerLog_error (ψ : DirichletCharacter ℂ q) {s : ℝ} (hs : 1 < s)
    (p : Nat.Primes) :
    (eulerLog ψ s p).re ≤ (ψ (p.val : ZMod q)).re * (p.val : ℝ) ^ (-s) +
      ((p.val : ℝ)⁻¹) ^ 2 := by
  let r := (p.val : ℝ) ^ (-s)
  let z := ψ (p.val : ZMod q) * (p.val : ℂ) ^ (-(s : ℂ))
  have hp : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.prop.two_le
  have hr : r ≤ (p.val : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hz : ‖z‖ ≤ r := by
    dsimp [z]
    rw [norm_mul, ← Complex.ofReal_neg, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow (by positivity), Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (ψ.norm_le_one _)
  have hz' : ‖-z‖ ≤ (1 / 2 : ℝ) := by
    rw [norm_neg]
    exact hz.trans (hr.trans (by simpa using inv_anti₀ (by norm_num : 0 < (2 : ℝ)) hp))
  have herr := ApSeries.logOneAddEstimate (-z) hz'
  have hle : (-Complex.log (1 - z) - z).re ≤ ((p.val : ℝ)⁻¹) ^ 2 := by
    calc
      _ ≤ ‖-Complex.log (1 - z) - z‖ := Complex.re_le_norm _
      _ = ‖Complex.log (1 + -z) - -z‖ := by rw [← norm_neg]; congr 1; ring
      _ ≤ ‖z‖ ^ 2 := by simpa only [norm_neg] using herr
      _ ≤ _ := by gcongr; exact hz.trans hr
  have hzr : z.re = (ψ (p.val : ZMod q)).re * r := by
    dsimp [z, r]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow (by positivity)]
    simp [Complex.mul_re]
  change (-Complex.log (1 - z)).re ≤ _
  rw [Complex.sub_re, hzr] at hle
  linarith

private lemma eulerLog_combined_bound (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic)
    {s : ℝ} (hs : 1 < s) (p : Nat.Primes) :
    (eulerLog (1 : DirichletCharacter ℂ q) s p).re + (eulerLog χ s p).re ≤
      2 * ((if characterSequence χ p.val = 1 then 1 else 0) / (p.val : ℝ)) +
      2 * ((p.val : ℝ)⁻¹) ^ 2 := by
  classical
  have h1 := eulerLog_error (1 : DirichletCharacter ℂ q) hs p
  have h2 := eulerLog_error χ hs p
  let r := (p.val : ℝ) ^ (-s)
  have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_lt.le
  have hr : r ≤ (p.val : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp (by linarith)
  change (eulerLog (1 : DirichletCharacter ℂ q) s p).re + (eulerLog χ s p).re ≤
    2 * ((if χ (p.val : ZMod q) = 1 then 1 else 0) / (p.val : ℝ)) + _
  rcases hχ (p.val : ZMod q) with h | h | h
  · have hu := MulChar.apply_eq_zero_iff.mp h
    rw [MulChar.map_nonunit (1 : DirichletCharacter ℂ q) hu] at h1
    rw [h] at h2
    simp only [h, zero_ne_one, ↓reduceIte, zero_div, mul_zero, zero_add, Complex.zero_re, zero_mul]
      at h1 h2 ⊢
    linarith
  · have hu := MulChar.apply_ne_zero_iff.mp (show χ (p.val : ZMod q) ≠ 0 by rw [h]; norm_num)
    rw [MulChar.one_apply hu] at h1
    rw [h] at h2
    simp only [Complex.one_re, one_mul, h, ↓reduceIte, one_div] at h1 h2 ⊢
    linarith
  · have hu := MulChar.apply_ne_zero_iff.mp (show χ (p.val : ZMod q) ≠ 0 by rw [h]; norm_num)
    rw [MulChar.one_apply hu] at h1
    rw [h] at h2
    simp only [Complex.one_re, one_mul, Complex.neg_re, neg_mul,
      show (-1 : ℂ) ≠ 1 by norm_num, h, ↓reduceIte, zero_div, mul_zero, zero_add] at h1 h2 ⊢
    linarith


/-- Boundedness of the product on the real axis would annihilate its pole residue. -/
private lemma unbounded_principal_mul (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (C : ℝ)
    (hC : ∀ s : ℝ, 1 < s →
      ‖DirichletCharacter.LFunctionTrivChar q (s : ℂ) * χ.LFunction (s : ℂ)‖ ≤ C) : False := by
  let P := DirichletCharacter.LFunctionTrivChar₁ q
  let F : ℝ → ℂ := fun s => ((s : ℂ) - 1) *
    (DirichletCharacter.LFunctionTrivChar q (s : ℂ) * χ.LFunction (s : ℂ))
  have hp : ContinuousAt P 1 :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ q).continuous.continuousAt
  have hχ : ContinuousAt χ.LFunction 1 :=
    (χ.differentiableAt_LFunction 1 (Or.inr hne)).continuousAt
  have hpre : ContinuousAt (fun s : ℝ => P (s : ℂ) * χ.LFunction (s : ℂ)) 1 := by
    have hc : ContinuousAt (fun s : ℝ => (s : ℂ)) 1 := Complex.continuous_ofReal.continuousAt
    exact ((by simpa using hp : ContinuousAt P ((1 : ℝ) : ℂ)).comp hc).mul
      ((by simpa using hχ : ContinuousAt χ.LFunction ((1 : ℝ) : ℂ)).comp hc)
  have hlim : Tendsto F (𝓝[>] (1 : ℝ)) (𝓝 (P 1 * χ.LFunction 1)) := by
    have H := hpre.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simp only [Complex.ofReal_one] at H
    refine H.congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ioi 1)] with s hs
    have hs' : (s : ℂ) ≠ 1 := by exact_mod_cast (show s ≠ 1 from ne_of_gt hs)
    simp only [P, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs', F, mul_assoc]
  have hlim0 : Tendsto F (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun s : ℝ => (s - 1) * C) (Eventually.of_forall (fun s => norm_nonneg (F s))) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ioi 1)] with s hs
      have hpos : 0 ≤ s - 1 := sub_nonneg.mpr (le_of_lt hs)
      have hnorm : ‖(s : ℂ) - 1‖ = s - 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hpos]
      unfold F
      rw [norm_mul, hnorm]
      exact mul_le_mul_of_nonneg_left (hC s hs) hpos
    · have H : ContinuousAt (fun s : ℝ => (s - 1) * C) 1 := by fun_prop
      simpa using H.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  exact (mul_ne_zero (DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q)
    (χ.LFunction_apply_one_ne_zero hne)) (tendsto_nhds_unique hlim hlim0)

theorem primeReciprocalDiverges : PositiveConvolutionSpec.primeReciprocalDivergesStatement := by
  classical
  intro q _ χ hχ hne hsum
  let g : Nat.Primes → ℝ := fun p => (if characterSequence χ p.val = 1 then 1 else 0) / (p.val : ℝ)
  have hg : Summable g := by
    have H := hsum.comp_injective (i := (Subtype.val : Nat.Primes → ℕ)) Subtype.val_injective
    exact H.congr fun p => by simp [g, p.prop]
  have hsquare : Summable (fun p : Nat.Primes => ((p.val : ℝ)⁻¹) ^ 2) := by
    simp_rw [inv_pow]
    exact (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))).comp_injective Subtype.val_injective
  let G : Nat.Primes → ℝ := fun p => 2 * g p + 2 * ((p.val : ℝ)⁻¹) ^ 2
  have hG : Summable G := (hg.mul_left _).add (hsquare.mul_left _)
  apply unbounded_principal_mul χ hne (Real.exp (∑' p, G p))
  intro s hs
  let ψ : DirichletCharacter ℂ q := 1
  have hsr : 1 < (s : ℂ).re := by simpa using hs
  have hEuler (η : DirichletCharacter ℂ q) :
      η.LFunction (s : ℂ) = Complex.exp (∑' p, eulerLog η s p) := by
    rw [η.LFunction_eq_LSeries hsr]
    exact (η.LSeries_eulerProduct_exp_log hsr).symm
  have hlog (η : DirichletCharacter ℂ q) : Summable (eulerLog η s) :=
    η.summable_neg_log_one_sub_mul_prime_cpow hsr
  change ‖ψ.LFunction (s : ℂ) * χ.LFunction (s : ℂ)‖ ≤ _
  rw [hEuler ψ, hEuler χ, ← Complex.exp_add, Complex.norm_exp, Complex.add_re,
    Complex.re_tsum (hlog ψ), Complex.re_tsum (hlog χ)]
  apply Real.exp_le_exp.mpr
  have hψre := (Complex.hasSum_re (hlog ψ).hasSum).summable
  have hχre := (Complex.hasSum_re (hlog χ).hasSum).summable
  rw [← hψre.tsum_add hχre]
  exact (hψre.add hχre).tsum_le_tsum (fun p => eulerLog_combined_bound χ hχ hs p) hG


end
end OrdinaryV89.PositiveConvolution
