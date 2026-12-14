import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.QuadraticLargeSieve
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSieveStep
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSieveKernel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZRaise
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveStep
namespace LocalUniformity.Eisenstein.QuadraticLargeSieve

open SieveNormSpec

private abbrev Lengths := Set.Ici (1 : ℝ) × Set.Ici (1 : ℝ)

private def ExponentBound (S : Set (Ideal Integer)) (β : ℝ) : Prop :=
  EpsilonBound (fun X : Lengths => 2 * X.1.val * X.2.val)
    (fun X => sieveBoundValue S X.1.val X.2.val) (fun X => X.1.val + X.2.val ^ β)

private theorem scale_ge_two {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    2 ≤ 2 * M * N := by
  calc
    (2 : ℝ) = 2 * 1 * 1 := by ring
    _ ≤ 2 * M * N := by gcongr

private theorem improved_term {N L β c : ℝ} (hN : 1 ≤ N) (hb : 1 < β)
    (hc : 0 < c) (hL : c * N ^ (2 - β⁻¹) ≤ L) :
    N ^ (2 * β - 1) * L ^ (1 - β) ≤ c ^ (1 - β) * N ^ (2 - β⁻¹) := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hP : 0 < N ^ (2 - β⁻¹) := Real.rpow_pos_of_pos hNpos _
  have hβ : β ≠ 0 := by linarith
  calc
    N ^ (2 * β - 1) * L ^ (1 - β) ≤
        N ^ (2 * β - 1) * (c * N ^ (2 - β⁻¹)) ^ (1 - β) := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (mul_pos hc hP) hL (by linarith))
        (Real.rpow_nonneg hNpos.le _)
    _ = c ^ (1 - β) * N ^ (2 - β⁻¹) := by
      rw [Real.mul_rpow hc.le hP.le, ← Real.rpow_mul hNpos.le, mul_left_comm,
        ← Real.rpow_add hNpos]
      congr 1
      field_simp
      ring

private theorem exponent_improvement
    (improvement : SieveStepSpec.improvementStatement)
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hS : ValidExclusions moduli S)
    {β : ℝ} (hb : 1 < β) (hb₂ : β ≤ 2) (old : ExponentBound S β) :
    ExponentBound S (2 - β⁻¹) := by
  have improved := improvement moduli S hS β hb hb₂ old
  refine ⟨?_, ?_⟩
  · intro X hX
    exact ⟨(old.1 X hX).1, add_nonneg (le_trans zero_le_one X.1.property)
      (Real.rpow_nonneg (le_trans zero_le_one X.2.property) _)⟩
  intro ε hε
  let η := min 1 (ε / 5)
  have hη : 0 < η := lt_min zero_lt_one (by linarith)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηε : 5 * η ≤ ε := by
    have := min_le_right (1 : ℝ) (ε / 5)
    dsimp [η]
    linarith
  obtain ⟨C₀, hC₀, hold⟩ := old.2 η hη
  obtain ⟨C₁, hC₁, himproved⟩ := improved.2 η hη
  obtain ⟨R, K, hK, hraise⟩ := ZRaise.raise_bound moduli S hS η 3 hη
  have hRl : 0 < R.lower := R.lower_pos
  have hR : 0 < R.upper := R.lower_pos.trans_le R.lower_le_upper
  let C := max C₀ C₁
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  refine ⟨K * C * R.upper ^ η * (R.upper + R.lower ^ (1 - β)), by positivity, ?_⟩
  intro X hX
  rcases X with ⟨⟨M, hM⟩, ⟨N, hN⟩⟩
  change 1 ≤ M at hM
  change 1 ≤ N at hN
  let D := 2 * M * N
  let P := N ^ (2 - β⁻¹)
  let T := max M P
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hPpos : 0 < P := Real.rpow_pos_of_pos hNpos _
  have hD : 2 ≤ D := scale_ge_two hM hN
  have hD₁ : 1 ≤ D := by linarith
  have hDpos : 0 < D := by linarith
  have hDη : 1 ≤ D ^ η := Real.one_le_rpow hD₁ hη.le
  have hTpos : 0 < T := hMpos.trans_le (le_max_left _ _)
  have hMD : M ≤ D := by
    dsimp [D]
    calc
      M = 1 * M * 1 := by ring
      _ ≤ 2 * M * N := by gcongr; norm_num
  have hND : N ≤ D := by
    dsimp [D]
    calc
      N = 1 * 1 * N := by ring
      _ ≤ 2 * M * N := by gcongr; norm_num
  have hT : T ≤ D ^ (2 : ℝ) := by
    apply max_le
    · exact hMD.trans (by simpa using (Real.rpow_le_rpow_of_exponent_le hD₁
        (show (1 : ℝ) ≤ 2 by norm_num)))
    · calc
        P ≤ N ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (sub_le_self _ (inv_nonneg.mpr (by linarith)))
        _ ≤ D ^ (2 : ℝ) := Real.rpow_le_rpow hNpos.le hND (by norm_num)
  have hnew : T * D ^ η ≤ D ^ (3 : ℝ) := by
    calc
      T * D ^ η ≤ D ^ (2 : ℝ) * D ^ (1 : ℝ) := by
        exact mul_le_mul hT (Real.rpow_le_rpow_of_exponent_le hD₁ hη₁)
          (Real.rpow_nonneg hDpos.le _) (Real.rpow_nonneg hDpos.le _)
      _ = D ^ (3 : ℝ) := by rw [← Real.rpow_add hDpos]; norm_num
  -- Raising to a scale based on the larger of M and the threshold works in either size order.
  obtain ⟨L, hL, hband, hcompare⟩ := hraise M N (T * D ^ η) hM hN
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hnew
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hM'pos : 0 < T * D ^ η := by positivity
  have hLlower : R.lower * P ≤ L := calc
    R.lower * P ≤ R.lower * (T * D ^ η) := by
      apply mul_le_mul_of_nonneg_left _ hRl.le
      calc
        P ≤ T := le_max_right _ _
        _ ≤ T * D ^ η := le_mul_of_one_le_right hTpos.le hDη
    _ ≤ L := (le_div_iff₀ hM'pos).mp hband.2.1
  have hLupper : L ≤ R.upper * (T * D ^ η) :=
    (div_le_iff₀ hM'pos).mp hband.2.2
  have hLscale : 2 * L * N ≤ R.upper * D ^ (4 : ℝ) := calc
    2 * L * N ≤ 2 * (R.upper * D ^ (3 : ℝ)) * N := by
      gcongr
      exact hLupper.trans (mul_le_mul_of_nonneg_left hnew hR.le)
    _ = R.upper * (2 * N * D ^ (3 : ℝ)) := by ring
    _ ≤ R.upper * (D ^ (1 : ℝ) * D ^ (3 : ℝ)) := by
      gcongr
      rw [Real.rpow_one]
      dsimp [D]
      nlinarith
    _ = R.upper * D ^ (4 : ℝ) := by rw [← Real.rpow_add hDpos]; norm_num
  have hlocal : sieveBoundValue S L N ≤
      C * (2 * L * N) ^ η * (L + R.lower ^ (1 - β) * P) := by
    by_cases hNL : N ≤ L
    · calc
        _ ≤ C₁ * (2 * L * N) ^ η * (L + N ^ (2 * β - 1) * L ^ (1 - β)) :=
          himproved ⟨(⟨L, hL⟩, ⟨N, hN⟩), hNL⟩ (scale_ge_two hL hN)
        _ ≤ _ := by
          refine mul_le_mul (by gcongr; exact le_max_right C₀ C₁)
            (add_le_add_right (improved_term hN hb hRl hLlower) L)
            (by positivity) (by positivity)
    · -- The comparison band is allowed below N. Then the old bound suffices since
      -- N itself is at least R.lower times the threshold.
      have hthreshold : R.lower * P ≤ N := hLlower.trans (le_of_not_ge hNL)
      have hpower : N ^ β = N ^ (2 * β - 1) * N ^ (1 - β) := by
        rw [← Real.rpow_add hNpos]
        congr 1
        ring
      calc
        _ ≤ C₀ * (2 * L * N) ^ η * (L + N ^ β) :=
          hold (⟨L, hL⟩, ⟨N, hN⟩) (scale_ge_two hL hN)
        _ ≤ _ := by
          refine mul_le_mul (by gcongr; exact le_max_left C₀ C₁) (add_le_add_right ?_ L)
            (by positivity) (by positivity)
          rw [hpower]
          exact improved_term hN hb hRl hthreshold
  have hsmall : L + R.lower ^ (1 - β) * P ≤
      (R.upper + R.lower ^ (1 - β)) * D ^ η * (M + P) := calc
    _ ≤ R.upper * (D ^ η * (M + P)) + R.lower ^ (1 - β) * (D ^ η * (M + P)) := by
      have hTs : T ≤ M + P := max_le (by linarith) (by linarith)
      have hP' : P ≤ D ^ η * (M + P) := calc
        P ≤ M + P := by linarith
        _ ≤ D ^ η * (M + P) := le_mul_of_one_le_left (by positivity) hDη
      apply add_le_add
      · apply hLupper.trans
        rw [mul_comm (D ^ η) (M + P)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hTs (by positivity)) hR.le
      · exact mul_le_mul_of_nonneg_left hP' (by positivity)
    _ = _ := by ring
  have hscaleη : (2 * L * N) ^ η ≤ R.upper ^ η * D ^ (4 * η) := by
    simpa only [Real.mul_rpow hR.le (Real.rpow_nonneg hDpos.le _),
      ← Real.rpow_mul hDpos.le] using
      Real.rpow_le_rpow (show 0 ≤ 2 * L * N by positivity) hLscale hη.le
  change sieveBoundValue S M N ≤ _ * D ^ ε * (M + P)
  calc
    _ ≤ K * sieveBoundValue S L N := hcompare
    _ ≤ K * (C * (R.upper ^ η * D ^ (4 * η)) *
        ((R.upper + R.lower ^ (1 - β)) * D ^ η * (M + P))) := by
      refine (mul_le_mul_of_nonneg_left hlocal hK.le).trans ?_
      gcongr
    _ = K * C * R.upper ^ η * (R.upper + R.lower ^ (1 - β)) *
        D ^ (5 * η) * (M + P) := by
      rw [show 5 * η = 4 * η + η by ring, Real.rpow_add hDpos]
      ring
    _ ≤ _ := by
      gcongr

private theorem iterate_exponents (improvement : SieveStepSpec.improvementStatement)
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hS : ValidExclusions moduli S) (initial : ExponentBound S 2) :
    ∀ j : ℕ, ExponentBound S (1 + ((j : ℝ) + 1)⁻¹) := by
  intro j
  induction j with
  | zero => convert initial using 1; norm_num
  | succ j ih =>
    let a : ℝ := (j : ℝ) + 1
    have ha : 0 < a := by dsimp [a]; positivity
    have ha₁ : 1 ≤ a := by
      dsimp [a]
      have := Nat.cast_nonneg (α := ℝ) j
      linarith
    have hb : 1 < 1 + a⁻¹ := lt_add_of_pos_right _ (inv_pos.mpr ha)
    have hb₂ : 1 + a⁻¹ ≤ 2 := by
      have := inv_le_one_of_one_le₀ ha₁
      linarith
    have hnext := exponent_improvement improvement hS hb hb₂ ih
    have heq : 2 - (1 + a⁻¹)⁻¹ = 1 + (a + 1)⁻¹ := by
      have hsum : 0 < a + 1 := by positivity
      have hbpos : 0 < 1 + a⁻¹ := by positivity
      field_simp
      ring
    rw [heq] at hnext
    simpa only [Nat.cast_succ, a] using hnext

/-- Closing the iteration from the initial quadratic-in-column bound. -/
theorem large_sieve_of_preliminary
    (improvement : SieveStepSpec.improvementStatement)
    (preliminary : SieveKernelSpec.preliminaryBoundStatement) :
    QuadraticLargeSieveSpec.largeSieveStatement := by
  intro moduli S hS ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (2 / ε)
  let δ : ℝ := ((j : ℝ) + 1)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hden : 0 < (j : ℝ) + 1 := by positivity
  have hj' : 2 / ε ≤ (j : ℝ) + 1 := by linarith
  have hδle : δ ≤ ε / 2 := by
    dsimp [δ]
    rw [inv_eq_one_div, div_le_iff₀ hden]
    have hh := (div_le_iff₀ hε).mp hj'
    nlinarith
  obtain ⟨C, hC, h⟩ := (iterate_exponents improvement hS
    (by simpa only [ExponentBound, Real.rpow_two] using preliminary moduli S hS) j).2
      (ε / 2) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro M N hM hN z
  let D := 2 * M * N
  have hD : 2 ≤ D := scale_ge_two hM hN
  have hD₁ : 1 ≤ D := by linarith
  have hDpos : 0 < D := by linarith
  have hNpos : 0 < N := by linarith
  have hNle : N ≤ D := by
    dsimp [D]
    nlinarith
  have hpower : N ^ δ ≤ D ^ (ε / 2) :=
    (Real.rpow_le_rpow hNpos.le hNle hδ.le).trans
      (Real.rpow_le_rpow_of_exponent_le hD₁ hδle)
  have hsize : M + N ^ (1 + δ) ≤ D ^ (ε / 2) * (M + N) := by
    rw [Real.rpow_add hNpos, Real.rpow_one, mul_add]
    apply add_le_add
    · exact le_mul_of_one_le_left (by linarith) (Real.one_le_rpow hD₁ (by linarith))
    · rw [mul_comm (D ^ (ε / 2)) N]
      exact mul_le_mul_of_nonneg_left hpower hNpos.le
  have hbound : IsBound S M N (sieveBoundValue S M N) :=
    (ZSieveNorm.least_bound S M N hM hN).1
  have hz : 0 ≤ mass z := finsum_nonneg (fun _ => sq_nonneg _)
  calc
    _ ≤ sieveBoundValue S M N * mass z := hbound.2 z
    _ ≤ (C * D ^ (ε / 2) * (M + N ^ (1 + δ))) * mass z :=
      mul_le_mul_of_nonneg_right (h (⟨M, hM⟩, ⟨N, hN⟩) hD) hz
    _ ≤ (C * D ^ (ε / 2) * (D ^ (ε / 2) * (M + N))) * mass z := by gcongr
    _ = _ := by
      change _ = C * D ^ ε * (M + N) * mass z
      rw [show ε = ε / 2 + ε / 2 by ring, Real.rpow_add hDpos]
      ring

/-- A linear row bound sufficiently far above the square of the column length
also initializes the iteration, by row enlargement. -/
theorem preliminary_of_long_rows
    (longRows : ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)),
      ValidExclusions moduli S → ∀ δ c : ℝ, 0 < δ → 0 < c →
        ∃ C : ℝ, 0 < C ∧ ∀ L N : ℝ, 1 ≤ L → 1 ≤ N →
          c * (N ^ 2 * (2 * N) ^ δ) ≤ L → sieveBoundValue S L N ≤ C * L) :
    SieveKernelSpec.preliminaryBoundStatement := by
  intro moduli S hS
  refine ⟨?_, ?_⟩
  · intro ⟨⟨M, hM⟩, ⟨N, hN⟩⟩ _
    change 1 ≤ M at hM
    change 1 ≤ N at hN
    exact ⟨(ZSieveNorm.least_bound S M N hM hN).1.1, by positivity⟩
  intro ε hε
  let δ := min 1 ε
  have hδ : 0 < δ := lt_min zero_lt_one hε
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε := min_le_right _ _
  obtain ⟨R, K, hK, raise⟩ := ZRaise.raise_bound moduli S hS δ 3 hδ
  have hc : 0 < R.lower := R.lower_pos
  have hR : 0 < R.upper := hc.trans_le R.lower_le_upper
  obtain ⟨C, hC, hlong⟩ := longRows moduli S hS δ R.lower hδ hc
  refine ⟨K * C * R.upper, by positivity, ?_⟩
  intro ⟨⟨M, hM⟩, ⟨N, hN⟩⟩ _
  change 1 ≤ M at hM
  change 1 ≤ N at hN
  let D := 2 * M * N
  let T := max M (N ^ 2)
  have hD : 1 ≤ D := (by norm_num : (1 : ℝ) ≤ 2).trans (scale_ge_two hM hN)
  have hDpos : 0 < D := by linarith
  have hDN : 2 * N ≤ D := by dsimp [D]; nlinarith
  have hT : T ≤ D ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    have hMD : M ≤ D := by dsimp [D]; nlinarith
    have hND : N ≤ D := by linarith
    exact max_le (hMD.trans (by nlinarith)) (by gcongr)
  have hnew : T * D ^ δ ≤ D ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.rpow_add hDpos]
    exact mul_le_mul hT (Real.rpow_le_rpow_of_exponent_le hD hδ₁)
      (by positivity) (by positivity)
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one (hM.trans (le_max_left _ _))
  have hsizePos : 0 < T * D ^ δ := by positivity
  obtain ⟨L, hL, hband, hcompare⟩ := raise M N (T * D ^ δ) hM hN
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hnew
  have hfit : R.lower * (N ^ 2 * (2 * N) ^ δ) ≤ L := calc
    _ ≤ R.lower * (T * D ^ δ) := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow (by positivity) hDN hδ.le)
        (by positivity) hTpos.le
    _ ≤ L := (le_div_iff₀ hsizePos).mp hband.2.1
  have hupper : L ≤ R.upper * (T * D ^ δ) :=
    (div_le_iff₀ hsizePos).mp hband.2.2
  have hT' : T ≤ M + N ^ 2 := max_le (by linarith [sq_nonneg N]) (by linarith)
  have hsize : T * D ^ δ ≤ D ^ ε * (M + N ^ 2) := by
    rw [mul_comm (D ^ ε)]
    exact mul_le_mul hT' (Real.rpow_le_rpow_of_exponent_le hD hδε)
      (by positivity) (by positivity)
  change sieveBoundValue S M N ≤ K * C * R.upper * D ^ ε * (M + N ^ 2)
  calc
    _ ≤ K * sieveBoundValue S L N := hcompare
    _ ≤ K * (C * L) := mul_le_mul_of_nonneg_left (hlong L N hL hN hfit) hK.le
    _ ≤ K * (C * (R.upper * (D ^ ε * (M + N ^ 2)))) := by
      gcongr
      exact hupper.trans (mul_le_mul_of_nonneg_left hsize hR.le)
    _ = _ := by ring


open private complexGaussian gaussian gaussianRate gaussianRate_pos gaussian_smul phase_norm
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.QuadraticFormula

private theorem embedded_norm_at_least_one {n : Integer} (hn : n ≠ 0) :
    1 ≤ normSquared (embedding n) := by
  have hnorm := (embedding_norm n).1
  have hne : embedding n ≠ 0 :=
    fun he => hn (embedding_injective (he.trans (map_zero _).symm))
  have hp : 0 < normSquared (embedding n) := by
    unfold normSquared
    exact pow_pos (norm_pos_iff.mpr hne) 2
  have hi : 0 < (QuadraticAlgebra.norm n : ℤ) := by
    exact_mod_cast hnorm ▸ hp
  rw [hnorm]
  exact_mod_cast hi

/-- The Gaussian sum over a translated lattice class differs from its zero-frequency
term by an exponentially small relative error, uniformly in the translate. -/
theorem gaussian_residue_class_error (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b x : ℂ) (r : ℝ), b ≠ 0 → 0 < r →
      a ≤ (normSquared b * r ^ 2)⁻¹ →
      ‖(∑' n : Integer, (Real.exp (-gaussianRate * normSquared
          (r • (x + b * embedding n))) : ℂ)) -
        ((normSquared b * r ^ 2)⁻¹ : ℝ)‖ ≤
      (normSquared b * r ^ 2)⁻¹ * C *
        Real.exp (-(gaussianRate / 2) * (normSquared b * r ^ 2)⁻¹) := by
  let g := complexGaussian gaussianRate gaussianRate_pos
  let w (n : Integer) := Real.exp (-(gaussianRate * (a / 2)) * normSquared (embedding n))
  have hw : Summable w := by
    let g' := complexGaussian (gaussianRate * (a / 2)) (mul_pos gaussianRate_pos (by positivity))
    have h := (Poisson.scaledTranslated 1 one_ne_zero g' 0).1
    have hnorm (n : Integer) : ‖g' (0 + 1 * embedding n)‖ = w n := by
      simp only [zero_add, one_mul]
      change ‖(w n : ℂ)‖ = w n
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simpa only [hnorm] using h
  have hw_nonneg (n : Integer) : 0 ≤ w n := (Real.exp_pos _).le
  have hwSum : 0 ≤ ∑' n, w n := tsum_nonneg hw_nonneg
  refine ⟨1 + (∑' n, w n), by linarith, ?_⟩
  intro b x r hb hr hscale
  let T := (normSquared b * r ^ 2)⁻¹
  let F (n : Integer) := gaussian (r⁻¹ • (b⁻¹ * embedding n)) *
    phase (x * (b⁻¹ * embedding n))
  have hT : 0 ≤ T := le_trans ha.le hscale
  have hF (n : Integer) : ‖F n‖ =
      Real.exp (-(gaussianRate * T) * normSquared (embedding n)) := by
    simp only [F, norm_mul, phase_norm, mul_one, gaussian_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    congr 1
    have hnorm : normSquared (b⁻¹ * embedding n) =
        (normSquared b)⁻¹ * normSquared (embedding n) := by
      simp only [normSquared, norm_mul, norm_inv, mul_pow, inv_pow]
    rw [hnorm]
    simp only [T, mul_inv, inv_pow]
    ring
  obtain ⟨_, hFsum, hpoisson⟩ := Poisson.dilatedClass b hb g x r hr
  have hg : fourier g = gaussian := Poisson.gaussian
  rw [hg] at hFsum hpoisson
  have hF₀ : F 0 = 1 := by
    have hphase : phase 0 = 1 := by simp [phase, trace, LocalUniformity.additivePhase]
    simp [F, gaussian, normSquared, hphase]
  let G (n : Integer) := if n = 0 then 0 else F n
  have hGnorm : Summable (fun n => ‖G n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hFsum
    intro n
    change ‖G n‖ ≤ ‖F n‖
    by_cases hn : n = 0
    · simpa only [G, hn, ite_true, norm_zero] using norm_nonneg (F n)
    · simp [G, hn]
  have hsplit : (∑' n, F n) = 1 + ∑' n, G n := by
    have hs : Summable F := hFsum.of_norm
    simpa only [hF₀, G] using hs.tsum_eq_add_tsum_ite 0
  have hsum : ‖(∑' n, G n)‖ ≤
      (∑' n, w n) * Real.exp (-(gaussianRate / 2) * T) := by
    refine (norm_tsum_le_tsum_norm hGnorm).trans ?_
    rw [← tsum_mul_right]
    apply hGnorm.tsum_le_tsum _ (hw.mul_right _)
    intro n
    by_cases hn : n = 0
    · simpa [G, hn] using mul_nonneg (hw_nonneg n) (Real.exp_pos _).le
    · simp only [G, hn, ite_false, hF, w, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hq := embedded_norm_at_least_one hn
      have haT : 0 ≤ T - a := sub_nonneg.mpr hscale
      have h₁ := mul_nonneg gaussianRate_pos.le (mul_nonneg (by linarith : 0 ≤ T / 2)
        (sub_nonneg.mpr hq))
      have h₂ := mul_nonneg gaussianRate_pos.le (mul_nonneg haT (by linarith : 0 ≤
        (normSquared (embedding n)) / 2))
      nlinarith only [h₁, h₂]
  change ‖(∑' n : Integer, g (r • (x + b * embedding n))) - (T : ℂ)‖ ≤ _
  rw [hpoisson, show (∑' n, _) = 1 + ∑' n, G n from hsplit]
  rw [smul_add, show (T • (1 : ℂ)) = (T : ℂ) by simp, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hT]
  calc
    T * ‖∑' n, G n‖ ≤ T * ((∑' n, w n) * Real.exp (-(gaussianRate / 2) * T)) :=
      mul_le_mul_of_nonneg_left hsum hT
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr
      linarith


open QuadraticSpec (Residues residue)
open private cosetEquiv residue_finite from MathGenome.Internal.LocalUniformity.LocalUniformity2026.QuadraticFormula

/-- Estimate a Gaussian-weighted sum of a bounded periodic function after
subtracting the contribution of its complete residue sum. -/
theorem periodic_gaussian_error (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Integer) (r : ℝ), b ≠ 0 → 0 < r →
      let T := (normSquared (embedding b) * r ^ 2)⁻¹
      a ≤ T → ∀ p : Residues b → ℂ, (∀ x, ‖p x‖ ≤ 1) →
        ‖(∑' n : Integer, p (residue b n) * (Real.exp (-gaussianRate *
          normSquared (r • embedding n)) : ℂ)) - (T : ℂ) * (∑ᶠ x, p x)‖ ≤
        (Nat.card (Residues b) : ℝ) * (T * C * Real.exp (-(gaussianRate / 2) * T)) := by
  obtain ⟨C, hC, h⟩ := gaussian_residue_class_error a ha
  refine ⟨C, hC, ?_⟩
  intro b r hb hr T hT p hp
  classical
  let : Finite (Residues b) := residue_finite b hb
  let : Fintype (Residues b) := Fintype.ofFinite _
  have hbC : embedding b ≠ 0 :=
    fun he => hb (embedding_injective (he.trans (map_zero _).symm))
  let f (n : Integer) := p (residue b n) * gaussian (r • embedding n)
  let Q (y : Residues b) :=
    ∑' k : Integer, gaussian (r • (embedding (Quotient.out y) + embedding b * embedding k))
  let e := cosetEquiv b hb
  have hf : Summable f := by
    apply Summable.of_norm
    have hsum := (Poisson.dilatedClass 1 one_ne_zero
      (complexGaussian gaussianRate gaussianRate_pos) 0 r hr).1
    change Summable (fun n : Integer => ‖gaussian (r • (0 + 1 * embedding n))‖) at hsum
    simp only [zero_add, one_mul] at hsum
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hsum
    intro n
    exact (norm_mul _ _).le.trans (mul_le_of_le_one_left (norm_nonneg _) (hp _))
  have hprod : (∑' n, f n) = ∑ y : Residues b, p y * Q y := by
    rw [← e.tsum_eq f]
    change (∑' y : Residues b × Integer, (f ∘ e) y) = _
    rw [(hf.comp_injective e.injective).tsum_prod'
      (fun y => hf.comp_injective (e.injective.comp (Prod.mk_right_injective y))), tsum_fintype]
    apply Finset.sum_congr rfl
    intro y _
    have hper (k : Integer) : residue b (Quotient.out y + b * k) = y := by
      rw [map_add, map_mul, show residue b b = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self b),
        zero_mul, add_zero]
      exact Ideal.Quotient.mk_out _
    simp only [Function.comp_apply, f, show ∀ k : Integer, e (y, k) = Quotient.out y + b * k from fun _ => rfl,
      hper, map_add, map_mul, tsum_mul_left, Q]
  change ‖(∑' n, f n) - (T : ℂ) * (∑ᶠ y, p y)‖ ≤ _
  rw [hprod, finsum_eq_sum_of_fintype, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hpoint (y : Residues b) :
      ‖p y * Q y - (T : ℂ) * p y‖ ≤ T * C * Real.exp (-(gaussianRate / 2) * T) := by
    rw [mul_comm (T : ℂ) (p y), ← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hp y)).trans ?_
    exact h (embedding b) (embedding (Quotient.out y)) r hbC hr hT
  calc
    _ ≤ ∑ y : Residues b, ‖p y * Q y - (T : ℂ) * p y‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Residues b, T * C * Real.exp (-(gaussianRate / 2) * T) :=
      Finset.sum_le_sum (fun y _ => hpoint y)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]


/-- At a row scale above the squared column scale by a positive power, a bounded
periodic function of period norm at most four times that squared scale has
Gaussian sum of size at most a constant times L/N if its complete sum vanishes. -/
theorem long_row_gaussian_cancellation (δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ L N : ℝ, 1 ≤ L → 1 ≤ N →
      c * (N ^ 2 * (2 * N) ^ δ) ≤ L → ∀ b : Integer, b ≠ 0 →
        normSquared (embedding b) ≤ 4 * N ^ 2 →
        ∀ p : Residues b → ℂ, (∀ x, ‖p x‖ ≤ 1) → (∑ᶠ x, p x) = 0 →
          ‖∑' n : Integer, p (residue b n) * (Real.exp (-(gaussianRate / L) *
            normSquared (embedding n)) : ℂ)‖ ≤ C * L / N := by
  let a := c / 4
  have ha : 0 < a := by dsimp [a]; positivity
  let d := (gaussianRate / 2) * a
  have hd : 0 < d := mul_pos (by linarith [gaussianRate_pos]) ha
  obtain ⟨k, hk⟩ := exists_nat_gt δ⁻¹
  have hδk : 1 ≤ δ * (k : ℝ) := by
    have hh := (inv_eq_one_div δ) ▸ hk
    have hh' := (div_lt_iff₀ hδ).mp hh
    linarith
  obtain ⟨C, hC, hperiod⟩ := periodic_gaussian_error a ha
  refine ⟨C * ((k.factorial : ℝ) / d ^ k), by positivity, ?_⟩
  intro L N hL hN hfit b hb hsize p hp hzero
  have hLpos : 0 < L := by linarith
  have hNpos : 0 < N := by linarith
  let q := normSquared (embedding b)
  have hq : 0 < q := lt_of_lt_of_le zero_lt_one (embedded_norm_at_least_one hb)
  have hcard : (Nat.card (Residues b) : ℝ) = q := Eis.norm_index b hb
  let W := (2 * N) ^ δ
  have hbase : 1 ≤ 2 * N := by linarith
  have hW : 1 ≤ W := Real.one_le_rpow hbase hδ.le
  have hWpos : 0 < W := by linarith
  let r := (Real.sqrt L)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hrpow : r ^ 2 = L⁻¹ := by
    dsimp [r]
    rw [inv_pow, Real.sq_sqrt hLpos.le]
  have ht_eq : (normSquared (embedding b) * r ^ 2)⁻¹ = L / q := by
    rw [hrpow, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  have htW : a * W ≤ L / q := by
    rw [le_div_iff₀ hq]
    calc
      a * W * q ≤ a * W * (4 * N ^ 2) :=
        mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = c * (N ^ 2 * W) := by dsimp [a]; ring
      _ ≤ L := hfit
  have hta : a ≤ (normSquared (embedding b) * r ^ 2)⁻¹ := by
    rw [ht_eq]
    exact (le_mul_of_one_le_right ha.le hW).trans htW
  have hNpow : N ≤ W ^ k := calc
    N ≤ 2 * N := by linarith
    _ ≤ (2 * N) ^ (δ * (k : ℝ)) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hbase hδk
    _ = W ^ k := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
  have hdecay : Real.exp (-(gaussianRate / 2) * (L / q)) ≤
      ((k.factorial : ℝ) / d ^ k) / N := by
    have hdW : 0 < d * W := mul_pos hd hWpos
    have hpow := Real.pow_div_factorial_le_exp (x := d * W) hdW.le k
    have hfact : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hmono : Real.exp (-(gaussianRate / 2) * (L / q)) ≤ Real.exp (-(d * W)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_le_neg_iff]
      change d * W ≤ (gaussianRate / 2) * (L / q)
      dsimp [d]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left htW (by linarith [gaussianRate_pos])
    apply hmono.trans
    rw [Real.exp_neg, div_div, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    calc
      d ^ k * N ≤ d ^ k * W ^ k := mul_le_mul_of_nonneg_left hNpow (by positivity)
      _ = (d * W) ^ k := (mul_pow _ _ _).symm
      _ ≤ (k.factorial : ℝ) * Real.exp (d * W) := by
        simpa only [mul_comm (Real.exp (d * W)) (k.factorial : ℝ)] using
          (div_le_iff₀ hfact).mp hpow
  have h := hperiod b r hb hr hta p hp
  rw [hzero, mul_zero, sub_zero, hcard, ht_eq] at h
  have hg (n : Integer) : normSquared (r • embedding n) =
      L⁻¹ * normSquared (embedding n) := by
    simp only [normSquared, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hrpow]
  simp only [hg, show ∀ x : ℝ, -gaussianRate * (L⁻¹ * x) = -(gaussianRate / L) * x
    from fun x => by rw [div_eq_mul_inv]; ring] at h
  calc
    _ ≤ q * (L / q * C * Real.exp (-(gaussianRate / 2) * (L / q))) := h
    _ = L * C * Real.exp (-(gaussianRate / 2) * (L / q)) := by field_simp
    _ ≤ L * C * (((k.factorial : ℝ) / d ^ k) / N) :=
      mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ = _ := by ring


open QuadraticGaussSpec (OddPrimeFactors oddIdeal)
open private idealOfFactors factor_insert quadratic_den_mul prime_symbol residue_symbol_quadratic
  char_ne_two mulIdeal idealNorm_mul
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuadratic
open private norm_dvd_of_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZRaise

private theorem normalized_generator_ne_zero (I : NonzeroIdeal) :
    normalizedGenerator I ≠ 0 := by
  intro h
  exact I.property (by simpa [h, principal] using (Eis.normalized_generator_spec I).1.1.symm)

private theorem norm_of_generator {I : NonzeroIdeal} :
    normSquared (embedding (normalizedGenerator I)) = (idealNorm I : ℝ) := by
  have hgen := (Eis.normalized_generator_spec I).1.1
  simpa only [hgen, idealNorm] using (Eis.norm_index _ (normalized_generator_ne_zero I)).symm

private theorem quadratic_symbol_factors {I : NonzeroIdeal} {s : Finset NonzeroIdeal}
    (hs : OddPrimeFactors I s) (x : Integer) :
    quadraticSymbol I x = ∏ P ∈ s, residueSymbol 2 P (Ideal.Quotient.mk P.val x) := by
  classical
  have he : I = idealOfFactors s := Subtype.ext hs.2
  rw [he]
  have hp := hs.1
  clear he hs I
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact Symbols.symbol_unit_denominator 2 _ 1 x (by simp [idealOfFactors, Ideal.one_eq_top])
  | insert P s hn ih =>
    rw [factor_insert hn, quadratic_den_mul, Finset.prod_insert hn,
      prime_symbol P (hp P (Finset.mem_insert_self _ _)).1,
      ih (fun Q hQ => hp Q (Finset.mem_insert_of_mem hQ))]

private theorem prime_quadratic_norm {P : NonzeroIdeal} (hP : P.val.IsPrime)
    (ho : oddIdeal P) (x : Integer ⧸ P.val) : ‖residueSymbol 2 P x‖ ≤ 1 := by
  classical
  let : P.val.IsMaximal := (Residue.prime_residue P hP).1
  let : Field (Integer ⧸ P.val) := Ideal.Quotient.field P.val
  let : Finite (Integer ⧸ P.val) := Symbols.finite_residue P
  let : Fintype (Integer ⧸ P.val) := Fintype.ofFinite _
  rw [residue_symbol_quadratic P hP ho]
  change ‖(quadraticChar (Integer ⧸ P.val) x : ℂ)‖ ≤ 1
  by_cases hx : x = 0
  · simp [hx]
  · rcases quadraticChar_dichotomy hx with he | he <;> simp [he]

private theorem prime_quadratic_sum {P : NonzeroIdeal} (hP : P.val.IsPrime)
    (ho : oddIdeal P) : (∑ᶠ x : Integer ⧸ P.val, residueSymbol 2 P x) = 0 := by
  classical
  let : P.val.IsMaximal := (Residue.prime_residue P hP).1
  let : Field (Integer ⧸ P.val) := Ideal.Quotient.field P.val
  let : Finite (Integer ⧸ P.val) := Symbols.finite_residue P
  let : Fintype (Integer ⧸ P.val) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  simp_rw [residue_symbol_quadratic P hP ho]
  exact_mod_cast quadraticChar_sum_zero (F := Integer ⧸ P.val) (char_ne_two hP ho)

set_option maxHeartbeats 1200000 in
/-- The product of two distinct squarefree quadratic columns has mean zero on a
complete period of norm at most the product of the column norms. -/
theorem quadratic_column_complete_period {I J : NonzeroIdeal} {s t : Finset NonzeroIdeal}
    (hs : OddPrimeFactors I s) (ht : OddPrimeFactors J t) (hne : I ≠ J) :
    ∃ b : Integer, b ≠ 0 ∧ normSquared (embedding b) ≤ (idealNorm I : ℝ) * idealNorm J ∧
      ∃ p : Residues b → ℂ, (∀ x, ‖p x‖ ≤ 1) ∧ (∑ᶠ x, p x) = 0 ∧
        ∀ n : Integer, p (residue b n) =
          quadraticSymbol I n * star (quadraticSymbol J n) := by
  classical
  let u := s ∪ t
  let F (i : u) := i.val.val
  have hu (P : NonzeroIdeal) (hP : P ∈ u) : P.val.IsPrime ∧ oddIdeal P :=
    (Finset.mem_union.mp hP).elim (hs.1 P) (ht.1 P)
  have hcop : Pairwise (Function.onFun IsCoprime F) := by
    intro i j hij
    have hne' : F i ≠ F j := fun h => hij (Subtype.ext (Subtype.ext h))
    exact Ideal.isCoprime_iff_sup_eq.mpr
      ((Residue.prime_residue i.val (hu i.val i.property).1).1.coprime_of_ne
        (Residue.prime_residue j.val (hu j.val j.property).1).1 hne')
  let b := normalizedGenerator (idealOfFactors u)
  have hbgen : principal b = (idealOfFactors u).val :=
    (Eis.normalized_generator_spec (idealOfFactors u)).1.1
  have hb : b ≠ 0 := normalized_generator_ne_zero (idealOfFactors u)
  have hCRTideal : principal b = ⨅ i : u, F i := by
    rw [hbgen]
    change (∏ P ∈ u, P.val) = _
    have hpair : (u : Set NonzeroIdeal).Pairwise (Function.onFun IsCoprime Subtype.val) := by
      intro i hi j hj hij
      exact hcop (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (fun h => hij (congrArg Subtype.val h))
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime hpair]
    change (⨅ i ∈ (u : Set NonzeroIdeal), i.val) = ⨅ i : u, i.val.val
    apply le_antisymm
    · exact le_iInf fun i : u =>
        (iInf_le (fun P : NonzeroIdeal => ⨅ _ : P ∈ u, P.val) i.val).trans
          (iInf_le _ i.property)
    · exact le_iInf fun P => le_iInf fun hP => iInf_le F ⟨P, hP⟩
  let e := (Ideal.quotEquivOfEq hCRTideal).trans (Ideal.quotientInfRingEquivPiQuotient F hcop)
  have he (n : Integer) (i : u) : e (residue b n) i = Ideal.Quotient.mk (F i) n := by
    simp [e, residue]
  have hq : normSquared (embedding b) ≤ (idealNorm I : ℝ) * idealNorm J := by
    rw [norm_of_generator (I := idealOfFactors u), ← Nat.cast_mul, ← idealNorm_mul]
    apply Nat.cast_le.mpr
    apply Nat.le_of_dvd
    · have hh := embedded_norm_at_least_one (normalized_generator_ne_zero (mulIdeal I J))
      rw [norm_of_generator] at hh
      exact_mod_cast (lt_of_lt_of_le zero_lt_one hh)
    · apply norm_dvd_of_le
      rw [← hbgen, hCRTideal]
      apply le_iInf
      intro i
      rcases Finset.mem_union.mp i.property with hi | hj
      · exact Ideal.mul_le_left.trans (hs.2 ▸ Ideal.prod_le_inf.trans (Finset.inf_le hi))
      · exact Ideal.mul_le_right.trans (ht.2 ▸ Ideal.prod_le_inf.trans (Finset.inf_le hj))
  let χ (i : u) (x : Integer ⧸ F i) :=
    (if i.val ∈ s then residueSymbol 2 i.val x else 1) *
      star (if i.val ∈ t then residueSymbol 2 i.val x else 1)
  let p (x : Residues b) := ∏ i : u, χ i (e x i)
  have hloc (i : u) (x : Integer ⧸ F i) : ‖χ i x‖ ≤ 1 := by
    have h := prime_quadratic_norm (hu i.val i.property).1 (hu i.val i.property).2 x
    by_cases hs' : i.val ∈ s <;> by_cases ht' : i.val ∈ t <;>
      simp only [χ, hs', ht', ite_true, ite_false, norm_mul, norm_star, norm_one,
        mul_one, one_mul]
    · exact (mul_le_of_le_one_left (norm_nonneg _) h).trans h
    · exact h
    · exact h
    · rfl
  refine ⟨b, hb, hq, p, ?_, ?_, ?_⟩
  · intro x
    change ‖∏ i : u, χ i (e x i)‖ ≤ 1
    rw [Complex.norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hloc i _)
  · let : (i : u) → Finite (Integer ⧸ F i) := fun i => Symbols.finite_residue i.val
    let : (i : u) → Fintype (Integer ⧸ F i) := fun _ => Fintype.ofFinite _
    let : Finite (Residues b) := residue_finite b hb
    let : Fintype (Residues b) := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype]
    change (∑ x : Residues b, ∏ i : u, χ i (e.toEquiv x i)) = 0
    calc
      _ = ∑ x : (i : u) → Integer ⧸ F i, ∏ i : u, χ i (x i) :=
        e.toEquiv.sum_comp (fun x => ∏ i : u, χ i (x i))
      _ = 0 := ?_
    rw [← Fintype.prod_sum]
    have hst : s ≠ t := by
      intro hst
      apply hne
      apply Subtype.ext
      rw [hs.2, ht.2, hst]
    have hex : ∃ P : u, (P.val ∈ s ∧ P.val ∉ t) ∨ (P.val ∈ t ∧ P.val ∉ s) := by
      by_contra! hn
      apply hst
      ext P
      exact ⟨fun hP => by
        by_contra hPt
        exact hPt ((hn ⟨P, Finset.mem_union_left _ hP⟩).1 hP),
        fun hP => by
          by_contra hPs
          exact hPs ((hn ⟨P, Finset.mem_union_right _ hP⟩).2 hP)⟩
    obtain ⟨i, hi⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hz := prime_quadratic_sum (hu i.val i.property).1 (hu i.val i.property).2
    rw [finsum_eq_sum_of_fintype] at hz
    rcases hi with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · simpa only [χ, hi, hj, ite_true, ite_false, star_one, mul_one] using hz
    · simp only [χ, hi, hj, ite_true, ite_false, one_mul]
      exact (map_sum (starRingEnd ℂ) _ _).symm.trans (by rw [hz]; simp)
  · intro n
    rw [quadratic_symbol_factors hs, quadratic_symbol_factors ht]
    simp only [p, χ, he, Finset.prod_mul_distrib]
    let f (P : NonzeroIdeal) := residueSymbol 2 P (Ideal.Quotient.mk P.val n)
    change (∏ i : u, if i.val ∈ s then f i.val else 1) *
      (∏ i : u, starRingEnd ℂ (if i.val ∈ t then f i.val else 1)) =
      (∏ i ∈ s, f i) * star (∏ i ∈ t, f i)
    rw [← map_prod (starRingEnd ℂ)]
    rw [Finset.prod_coe_sort u (fun i => if i ∈ s then f i else 1),
      Finset.prod_coe_sort u (fun i => if i ∈ t then f i else 1)]
    simp only [Finset.prod_ite_mem]
    rw [show u ∩ s = s from Finset.inter_eq_right.mpr Finset.subset_union_left,
      show u ∩ t = t from Finset.inter_eq_right.mpr Finset.subset_union_right]
    rfl


open private ideal_odd generator_eq from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveNorm
open private valuation_eq_count from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

private theorem band_odd_factors {S : Set (Ideal Integer)} {moduli : Finset (Ideal Integer)}
    (hS : ValidExclusions moduli S) {N : ℝ} (n : Band S N) :
    ∃ s, OddPrimeFactors n.val s := by
  classical
  apply ZQuadratic.oddPrimeFactors_of_squarefree n.val (ideal_odd hS n.property.1)
  rw [UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors n.val.property,
    Multiset.nodup_iff_count_le_one]
  intro P
  rw [← valuation_eq_count]
  exact n.property.2.1 P

private theorem band_card_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ S : Set (Ideal Integer), ∀ N : ℝ, 1 ≤ N →
      (Nat.card (Band S N) : ℝ) ≤ A * N := by
  obtain ⟨B, hB, h⟩ := ZCount.ideal_count
  let density := Real.pi / (3 * Real.sqrt 3)
  have hd : 0 < density := by dsimp [density]; positivity
  refine ⟨2 * density + 3 * B, by positivity, ?_⟩
  intro S N hN
  let f (n : Band S N) : idealsUpTo (2 * N) := ⟨n.val, n.property.2.2.2.le⟩
  have hf : Function.Injective f := fun i j h => Subtype.ext (congrArg (fun y : idealsUpTo (2 * N) => y.val) h)
  have : Finite (idealsUpTo (2 * N)) := (ZCount.ideals_up_to_finite (2 * N)).to_subtype
  have hcard : (Nat.card (Band S N) : ℝ) ≤ Nat.card (idealsUpTo (2 * N)) := by
    exact_mod_cast Nat.card_le_card_of_injective f hf
  have habs := (abs_le.mp (h (2 * N) (by linarith))).2
  change (Nat.card (idealsUpTo (2 * N)) : ℝ) - density * (2 * N) ≤ _ at habs
  have hsqrt : Real.sqrt (2 * N) ≤ 2 * N := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  calc
    _ ≤ (Nat.card (idealsUpTo (2 * N)) : ℝ) := hcard
    _ ≤ density * (2 * N) + B * (1 + Real.sqrt (2 * N)) := by linarith
    _ ≤ density * (2 * N) + B * (3 * N) := by
      gcongr
      linarith
    _ = _ := by ring

private noncomputable def rowGaussian (L : ℝ) (n : Integer) : ℝ :=
  Real.exp (-(gaussianRate / L) * normSquared (embedding n))

private theorem rowGaussian_pos (L : ℝ) (n : Integer) : 0 < rowGaussian L n :=
  Real.exp_pos _

private theorem rowGaussian_as_scaled {L : ℝ} (hL : 0 < L) (n : Integer) :
    gaussian ((Real.sqrt L)⁻¹ • embedding n) = (rowGaussian L n : ℂ) := by
  rw [gaussian_smul, inv_pow, Real.sq_sqrt hL.le]
  rfl

private theorem rowGaussian_summable {L : ℝ} (hL : 0 < L) : Summable (rowGaussian L) := by
  have hr : 0 < (Real.sqrt L)⁻¹ := by positivity
  have h := (Poisson.dilatedClass 1 one_ne_zero
    (complexGaussian gaussianRate gaussianRate_pos) 0 _ hr).1
  change Summable (fun n : Integer => ‖gaussian ((Real.sqrt L)⁻¹ •
    (0 + 1 * embedding n))‖) at h
  simp only [one_mul, zero_add, rowGaussian_as_scaled hL, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (rowGaussian_pos L _)] at h
  exact h

private theorem rowGaussian_mass :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L → (∑' n, rowGaussian L n) ≤ B * L := by
  obtain ⟨C, hC, h⟩ := gaussian_residue_class_error 1 zero_lt_one
  refine ⟨C + 1, by positivity, ?_⟩
  intro L hL
  have hLpos : 0 < L := by linarith
  have hr : 0 < (Real.sqrt L)⁻¹ := by positivity
  have hrpow : (normSquared (1 : ℂ) * ((Real.sqrt L)⁻¹) ^ 2)⁻¹ = L := by
    simp [normSquared, inv_pow, Real.sq_sqrt hLpos.le]
  have hh := h 1 0 _ one_ne_zero hr (by rwa [hrpow])
  have hrw (n : Integer) : (Real.exp (-gaussianRate * normSquared
      ((Real.sqrt L)⁻¹ • (0 + 1 * embedding n))) : ℂ) = (rowGaussian L n : ℂ) := by
    simpa only [zero_add, one_mul, gaussian] using rowGaussian_as_scaled hLpos n
  rw [hrpow] at hh
  simp only [hrw] at hh
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hh
  have hdecay : Real.exp (-(gaussianRate / 2) * L) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (by linarith [gaussianRate_pos]) hLpos.le)
  have herr := (abs_le.mp (hh.trans (mul_le_of_le_one_right (by positivity) hdecay))).2
  linarith

private theorem weighted_summable (L : ℝ) (hL : 0 < L) {f : Integer → ℂ}
    {B : ℝ} (hf : ∀ n, ‖f n‖ ≤ B) :
    Summable (fun n => f n * (rowGaussian L n : ℂ)) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    ((rowGaussian_summable hL).mul_left B)
  intro n
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rowGaussian_pos L n)]
  exact mul_le_mul_of_nonneg_right (hf n) (rowGaussian_pos L n).le

private theorem gaussian_matrix_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {L N B C : ℝ} (hL : 0 < L) (hN : 0 < N) (hC : 0 ≤ C)
    (f : ι → Integer → ℂ) (hf : ∀ j n, ‖f j n‖ ≤ 1) (z : ι → ℂ)
    (hdiag : (∑' n, rowGaussian L n) ≤ B * L)
    (hoff : ∀ j k, j ≠ k →
      ‖∑' n, (f j n * star (f k n)) * (rowGaussian L n : ℂ)‖ ≤ C * L / N) :
    Summable (fun n => ‖∑ j, z j * f j n‖ ^ 2 * rowGaussian L n) ∧
      (∑' n, ‖∑ j, z j * f j n‖ ^ 2 * rowGaussian L n) ≤
        (B + C * ((Fintype.card ι : ℝ) / N)) * L * ∑ j, ‖z j‖ ^ 2 := by
  let K (j k : ι) (n : Integer) := (f j n * star (f k n)) * (rowGaussian L n : ℂ)
  have hnorm (j k : ι) (n : Integer) : ‖f j n * star (f k n)‖ ≤ 1 := by
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf j n)).trans (hf k n)
  have hk (j k : ι) : Summable (K j k) := weighted_summable L hL (hnorm j k)
  have hdiag' (j : ι) : ‖∑' n, K j j n‖ ≤ B * L := by
    have hle (n : Integer) : ‖K j j n‖ ≤ rowGaussian L n := by
      dsimp only [K]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rowGaussian_pos L n)]
      exact mul_le_of_le_one_left (rowGaussian_pos L n).le (hnorm j j n)
    have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (rowGaussian_summable hL)
    exact ((norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hle (rowGaussian_summable hL))).trans hdiag
  let v (n : Integer) := ‖∑ j, z j * f j n‖ ^ 2 * rowGaussian L n
  have hv_nonneg (n : Integer) : 0 ≤ v n := mul_nonneg (sq_nonneg _) (rowGaussian_pos L n).le
  have hexpand (n : Integer) : (v n : ℂ) = ∑ j, ∑ k, (z j * star (z k)) * K j k n := by
    change ((‖∑ j, z j * f j n‖ ^ 2 * rowGaussian L n : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul, Complex.sq_norm, ← Complex.mul_conj]
    simp only [← Complex.star_def, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    dsimp [K]
    ring
  have hrow (j : ι) : Summable (fun n => ∑ k, (z j * star (z k)) * K j k n) :=
    summable_sum fun k _ => (hk j k).mul_left _
  have hsumC : Summable (fun n => (v n : ℂ)) := by
    simp_rw [hexpand]
    exact summable_sum fun j _ => hrow j
  have hv : Summable v := (Complex.summable_ofReal).mp hsumC
  refine ⟨hv, ?_⟩
  have htsum : ((∑' n, v n : ℝ) : ℂ) = ∑ j, ∑ k, (z j * star (z k)) * ∑' n, K j k n := by
    rw [Complex.ofReal_tsum]
    simp_rw [hexpand]
    rw [Summable.tsum_finsetSum (fun i _ => hrow i)]
    apply Finset.sum_congr rfl
    intro j _
    rw [Summable.tsum_finsetSum (fun k _ => (hk j k).mul_left _)]
    simp only [tsum_mul_left]
  have hpair (j k : ι) : ‖∑' n, K j k n‖ ≤ (if j = k then B * L else 0) + C * L / N := by
    by_cases hj : j = k
    · subst k
      exact (hdiag' j).trans (by simp; positivity)
    · simpa only [hj, ite_false, zero_add] using hoff j k hj
  have hcs : (∑ j, ‖z j‖) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ j, ‖z j‖ ^ 2 := by
    simpa only [mul_one, one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) (fun i => ‖z i‖))
  calc
    (∑' n, v n) = ‖((∑' n, v n : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg hv_nonneg)]
    _ ≤ ∑ j, ∑ k, ‖z j‖ * ‖z k‖ * ((if j = k then B * L else 0) + C * L / N) := by
      rw [htsum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
      rw [norm_mul, norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (hpair j k) (by positivity)
    _ = B * L * (∑ j, ‖z j‖ ^ 2) + (C * L / N) * (∑ j, ‖z j‖) ^ 2 := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hd (j : ι) :
          (∑ k, ‖z j‖ * ‖z k‖ * (if j = k then B * L else 0)) =
            B * L * ‖z j‖ ^ 2 := by
        rw [Finset.sum_eq_single j]
        · simp; ring
        · intro k _ hne
          simp [Ne.symm hne]
        · simp
      simp_rw [hd]
      have hoffsum : (∑ j : ι, ∑ k : ι, ‖z j‖ * ‖z k‖ * (C * L / N)) =
          (C * L / N) * (∑ j : ι, ‖z j‖) ^ 2 := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        rw [← Finset.sum_mul]
        ring
      rw [hoffsum, ← Finset.mul_sum]
    _ ≤ B * L * (∑ j, ‖z j‖ ^ 2) + (C * L / N) *
        ((Fintype.card ι : ℝ) * ∑ j, ‖z j‖ ^ 2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hcs (by positivity)) _
    _ = _ := by ring


set_option maxHeartbeats 600000 in
/-- The preliminary estimate follows from complete-period orthogonality at an
enlarged row scale, where the Gaussian makes every off-diagonal term small. -/
theorem preliminary_via_gaussian : SieveKernelSpec.preliminaryBoundStatement := by
  apply preliminary_of_long_rows
  intro moduli S hS δ c hδ hc
  obtain ⟨A, hA, hcard⟩ := band_card_bound
  obtain ⟨B, hB, hmass⟩ := rowGaussian_mass
  obtain ⟨C, hC, hcancel⟩ := long_row_gaussian_cancellation δ c hδ hc
  let E := Real.exp (2 * gaussianRate)
  have hE : 0 < E := Real.exp_pos _
  refine ⟨E * (B + C * A), by positivity, ?_⟩
  intro L N hL hN hfit
  have hLpos : 0 < L := by linarith
  have hNpos : 0 < N := by linarith
  have hgRate : 0 < gaussianRate := gaussianRate_pos
  classical
  let : Finite (Band S L) := ZSieveNorm.finite_band S L
  let : Finite (Band S N) := ZSieveNorm.finite_band S N
  let : Fintype (Band S L) := Fintype.ofFinite _
  let : Fintype (Band S N) := Fintype.ofFinite _
  let f (j : Band S N) (n : Integer) := quadraticSymbol j.val n
  have hfac (j : Band S N) := band_odd_factors hS j
  have hf (j : Band S N) (n : Integer) : ‖f j n‖ ≤ 1 := by
    obtain ⟨s, hs⟩ := hfac j
    change ‖quadraticSymbol j.val n‖ ≤ 1
    rw [quadratic_symbol_factors hs]
    rw [Complex.norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) ?_
    intro P hP
    exact prime_quadratic_norm (hs.1 P hP).1 (hs.1 P hP).2 _
  have hoff (j k : Band S N) (hne : j ≠ k) :
      ‖∑' n, (f j n * star (f k n)) * (rowGaussian L n : ℂ)‖ ≤ C * L / N := by
    obtain ⟨s, hs⟩ := hfac j
    obtain ⟨t, ht⟩ := hfac k
    obtain ⟨b, hb, hbN, p, hp, hzero, hper⟩ :=
      quadratic_column_complete_period hs ht (fun h => hne (Subtype.ext h))
    have hNj : (idealNorm j.val : ℝ) ≤ 2 * N := j.property.2.2.2.le
    have hNk : (idealNorm k.val : ℝ) ≤ 2 * N := k.property.2.2.2.le
    have hsize : normSquared (embedding b) ≤ 4 * N ^ 2 := calc
      _ ≤ (idealNorm j.val : ℝ) * idealNorm k.val := hbN
      _ ≤ (2 * N) * (2 * N) := by gcongr
      _ = _ := by ring
    simpa only [hper, rowGaussian, f] using hcancel L N hL hN hfit b hb hsize p hp hzero
  apply (ZSieveNorm.least_bound S L N hL hN).2
  refine ⟨by positivity, ?_⟩
  intro z
  obtain ⟨hv, hmatrix⟩ := gaussian_matrix_bound hLpos hNpos hC.le f hf z (hmass L hL) hoff
  let g (m : Band S L) := normalizedGenerator m.val
  let v (n : Integer) := ‖∑ j, z j * f j n‖ ^ 2 * rowGaussian L n
  have hinj : Function.Injective g := by
    intro i j hij
    exact Subtype.ext (Subtype.ext ((generator_eq i.val).symm.trans
      ((congrArg principal hij).trans (generator_eq j.val))))
  change Summable v at hv
  have hsum : (∑ m : Band S L, v (g m)) ≤ ∑' n, v n := by
    have himage := hv.sum_le_tsum (Finset.univ.image g) (fun n _ =>
      mul_nonneg (sq_nonneg _) (rowGaussian_pos L n).le)
    rwa [Finset.sum_image (fun i _ j _ he => hinj he)] at himage
  have hmajor (m : Band S L) : 1 ≤ E * rowGaussian L (g m) := by
    change 1 ≤ Real.exp (2 * gaussianRate) *
      Real.exp (-(gaussianRate / L) * normSquared (embedding (g m)))
    rw [← Real.exp_add]
    apply Real.one_le_exp_iff.mpr
    have hm : normSquared (embedding (g m)) ≤ 2 * L :=
      norm_of_generator.trans_le m.property.2.2.2.le
    have hh := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ gaussianRate / L)
    rw [show (gaussianRate / L) * (2 * L) = 2 * gaussianRate by field_simp] at hh
    linarith
  have hcount : (Fintype.card (Band S N) : ℝ) / N ≤ A :=
    (div_le_iff₀ hNpos).mpr (by simpa [Nat.card_eq_fintype_card, mul_comm] using hcard S N hN)
  simp only [outputMass, mass, finsum_eq_sum_of_fintype]
  change (∑ m : Band S L, ‖∑ j, z j * f j (g m)‖ ^ 2) ≤ _
  calc
    _ ≤ E * ∑ m : Band S L, v (g m) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m _
      dsimp [v]
      calc
        _ ≤ ‖∑ j, z j * f j (g m)‖ ^ 2 * (E * rowGaussian L (g m)) :=
          le_mul_of_one_le_right (sq_nonneg _) (hmajor m)
        _ = _ := by ring
    _ ≤ E * ∑' n, v n := mul_le_mul_of_nonneg_left hsum hE.le
    _ ≤ E * ((B + C * ((Fintype.card (Band S N) : ℝ) / N)) * L *
        ∑ j, ‖z j‖ ^ 2) := mul_le_mul_of_nonneg_left hmatrix hE.le
    _ ≤ E * ((B + C * A) * L * ∑ j, ‖z j‖ ^ 2) := by gcongr
    _ = _ := by ring

theorem large_sieve_conditional (improvement : SieveStepSpec.improvementStatement) :
    QuadraticLargeSieveSpec.largeSieveStatement :=
  large_sieve_of_preliminary improvement preliminary_via_gaussian

end LocalUniformity.Eisenstein.QuadraticLargeSieve

theorem _root_.«LocalUniformity».«Eisenstein».«QuadraticLargeSieve».«large_sieve» : _root_.«LocalUniformity».«Eisenstein».«QuadraticLargeSieveSpec».«largeSieveStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«QuadraticLargeSieve».«large_sieve_conditional» (@_root_.«LocalUniformity».«Eisenstein».«ZSieveStep».«improvement»)
