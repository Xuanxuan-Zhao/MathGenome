import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticInitial
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticPoissonPair
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticSieveDefs
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticInitial

open LocalUniformity.Eisenstein
open SexticSieveDefs.Spec (matrixValue sieveNormValue)
open SexticPoissonPair.Spec (pairSum)
open Spec
open scoped BigOperators

noncomputable section

set_option linter.style.haveILetI false

open private character_norm_le from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticPoissonPair
open private ideal_count_linear from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticIdealSizes
open private radical_inf val_le_iff prime_of_mem mem_primes from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticSieveSymbols

private theorem symbol_norm_le {moduli S B} (hS : ValidExclusions moduli S)
    (b : Columns S B) (x : Integer) : ‖sexticSymbol b.val x‖ ≤ 1 := by
  obtain ⟨χ, hχ, _⟩ := SexticSieveSymbols.primitive_column moduli S b.val hS
    b.property.1 b.property.2.1
  let I : NonzeroIdeal := ⟨SexticSieveDefs.Spec.radicalValue b.val, by
    intro h
    -- The radical contains the original nonzero ideal.
    have hd : b.val.val ≤ SexticSieveDefs.Spec.radicalValue b.val := by
      change b.val.val ≤ idealRadical b.val
      rw [radical_inf]
      exact le_iInf fun P => le_iInf fun hP =>
        (val_le_iff b.val (prime_of_mem hP)).mp ((mem_primes b.val P).mp hP)
    exact b.val.property (le_bot_iff.mp (hd.trans_eq h))⟩
  rw [← hχ]
  exact character_norm_le I χ _

private theorem generator_injective : Function.Injective (fun I : NonzeroIdeal =>
    normalizedGenerator I) := by
  intro I J h
  change normalizedGenerator I = normalizedGenerator J at h
  apply Subtype.ext
  rw [← (SexticIdeals.normalized_generator_spec I).1.1,
    ← (SexticIdeals.normalized_generator_spec J).1.1, h]

theorem weighted_expansion : Spec.weightedExpansion := by
  classical
  intro moduli S hS Φ f CΦ hΦ A B hA z
  letI := (SexticSieveDefs.columns_finite S A).fintype
  letI := (SexticSieveDefs.columns_finite S B).fintype
  let W (x : Integer) := Φ (normSquared (embedding x) / A)
  have hW (x : Integer) : 0 ≤ W x := hΦ.2.2.1 _
    (div_nonneg (sq_nonneg ‖embedding x‖) (show 0 ≤ A by linarith))
  obtain ⟨_, _, hrad⟩ := SexticIdealSizes.radial_sum Φ f CΦ hΦ
  have hsum : Summable W := (hrad A hA).1
  have hcol (x : Integer) : ‖columnSum z x‖ ≤ ∑ b, ‖z b‖ := by
    rw [columnSum, finsum_eq_sum_of_fintype]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (symbol_norm_le hS b x)
  have henergy : Summable (fun x : Integer => W x * ‖columnSum z x‖ ^ 2) := by
    apply (hsum.mul_right ((∑ b, ‖z b‖) ^ 2)).of_norm_bounded
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW x) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hcol x) 2) (hW x)
  refine ⟨henergy, ?_, ?_⟩
  · rw [finsum_eq_sum_of_fintype]
    let g (m : Columns S A) := normalizedGenerator m.val
    have hg : Function.Injective g :=
      generator_injective.comp Subtype.val_injective
    have hmajor (m : Columns S A) : 1 ≤ W (g m) := by
      apply hΦ.2.2.2.1
      change normSquared (embedding (normalizedGenerator m.val)) / A ∈ Set.Icc 0 1
      rw [show normSquared (embedding (normalizedGenerator m.val)) = (idealNorm m.val : ℝ)
        from SexticIdeals.ideal_element_norm m.val]
      exact ⟨div_nonneg (Nat.cast_nonneg _) (by linarith),
        (div_le_one (by linarith : 0 < A)).mpr m.property.2.2⟩
    calc
      _ ≤ ∑ m : Columns S A, W (g m) * ‖columnSum z (g m)‖ ^ 2 :=
        Finset.sum_le_sum fun m _ => le_mul_of_one_le_left (sq_nonneg _) (hmajor m)
      _ = ∑ x ∈ Finset.univ.image g, W x * ‖columnSum z x‖ ^ 2 :=
        (Finset.sum_image (f := fun x => W x * ‖columnSum z x‖ ^ 2)
          (fun x _ y _ h => hg h)).symm
      _ ≤ weightedEnergy Φ A z :=
        henergy.sum_le_tsum _ (fun x _ => mul_nonneg (hW x) (sq_nonneg _))
  · let G (b b' : Columns S B) (x : Integer) : ℂ :=
      z b * star (z b') * (sexticSymbol b.val x * star (sexticSymbol b'.val x) * (W x : ℂ))
    have hpair (b b' : Columns S B) : Summable (G b b') := by
      apply (hsum.mul_left (‖z b‖ * ‖z b'‖)).of_norm_bounded
      intro x
      simp only [G, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hW x)]
      have hχ : ‖sexticSymbol b.val x‖ * ‖sexticSymbol b'.val x‖ ≤ 1 :=
        (mul_le_of_le_one_right (norm_nonneg _) (symbol_norm_le hS b' x)).trans
          (symbol_norm_le hS b x)
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hW x) hχ) (by positivity)
    have hexpand (x : Integer) :
        ((W x * ‖columnSum z x‖ ^ 2 : ℝ) : ℂ) = ∑ b, ∑ b', G b b' x := by
      calc
        _ = columnSum z x * star (columnSum z x) * (W x : ℂ) := by
          push_cast
          rw [← Complex.mul_conj']
          exact mul_comm _ _
        _ = _ := by
          rw [columnSum, finsum_eq_sum_of_fintype, star_sum, Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro b' _
          rw [star_mul]
          dsimp only [G]
          ring
    unfold weightedEnergy
    rw [Complex.ofReal_tsum]
    change (∑' x : Integer, ((W x * ‖columnSum z x‖ ^ 2 : ℝ) : ℂ)) = _
    simp_rw [hexpand]
    rw [Summable.tsum_finsetSum (fun b _ => summable_sum fun b' _ => hpair b b')]
    have hfinite (b : Columns S B) :
        (∑' x : Integer, ∑ b' : Columns S B, G b b' x) =
          ∑ b' : Columns S B, pairContribution Φ A z b b' := by
      rw [Summable.tsum_finsetSum (fun b' _ => hpair b b')]
      apply Finset.sum_congr rfl
      intro b' _
      simp only [G, pairContribution, pairSum, W, tsum_mul_left]
    simp_rw [hfinite]
    unfold diagonal offDiagonal
    simp only [finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    calc
      _ = (∑ b', if b' = b then pairContribution Φ A z b b' else 0) +
          ∑ b', if b = b' then 0 else pairContribution Φ A z b b' := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro b' _
        by_cases h : b = b' <;> simp [h, Ne.symm]
      _ = _ := by simp

private theorem diagonal_pair_bound {moduli S B Φ A} (hS : ValidExclusions moduli S)
    (b : Columns S B) (hW : ∀ x : Integer, 0 ≤ Φ (normSquared (embedding x) / A))
    (hsum : Summable (fun x : Integer => Φ (normSquared (embedding x) / A))) :
    ‖pairSum Φ A b.val b.val‖ ≤ ∑' x : Integer, Φ (normSquared (embedding x) / A) := by
  apply tsum_of_norm_bounded hsum.hasSum
  intro x
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW x)]
  exact mul_le_of_le_one_left (hW x)
    ((mul_le_of_le_one_right (norm_nonneg _) (symbol_norm_le hS b x)).trans
      (symbol_norm_le hS b x))

theorem diagonal_bound : Spec.diagonalBound := by
  classical
  intro moduli S hS Φ f CΦ hΦ
  obtain ⟨K, hK, hrad⟩ := SexticIdealSizes.radial_sum Φ f CΦ hΦ
  refine ⟨K, hK, ?_⟩
  intro A B hA z
  letI := (SexticSieveDefs.columns_finite S B).fintype
  obtain ⟨hsum, hbound⟩ := hrad A hA
  have hW (x : Integer) : 0 ≤ Φ (normSquared (embedding x) / A) :=
    hΦ.2.2.1 _ (div_nonneg (sq_nonneg ‖embedding x‖) (show 0 ≤ A by linarith))
  rw [diagonal, coefficientMass, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [pairContribution, norm_mul, norm_mul, norm_star, pow_two, mul_comm (K * A)]
  exact mul_le_mul_of_nonneg_left ((diagonal_pair_bound hS b hW hsum).trans hbound) (by positivity)

private theorem off_diagonal_bound {S Φ A B} (z : Columns S B → ℂ)
    {P N : ℝ} (hP : 0 ≤ P)
    (hpair : ∀ b b' : Columns S B, b ≠ b' → ‖pairSum Φ A b.val b'.val‖ ≤ P)
    (hN : (Nat.card (Columns S B) : ℝ) ≤ N) :
    ‖offDiagonal Φ A z‖ ≤ P * N * coefficientMass z := by
  classical
  letI := (SexticSieveDefs.columns_finite S B).fintype
  simp only [offDiagonal, coefficientMass, finsum_eq_sum_of_fintype]
  have hcard : (Fintype.card (Columns S B) : ℝ) ≤ N := by
    simpa only [Nat.card_eq_fintype_card] using hN
  calc
    _ ≤ ∑ b : Columns S B, ∑ b' : Columns S B, P * (‖z b‖ * ‖z b'‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun b' _ => ?_))
      split_ifs with h
      · simp only [norm_zero]
        positivity
      · rw [pairContribution, norm_mul, norm_mul, norm_star, mul_comm P]
        exact mul_le_mul_of_nonneg_left (hpair b b' h) (by positivity)
    _ = P * (∑ b : Columns S B, ‖z b‖) ^ 2 := by
      rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      simp only [Finset.mul_sum]
    _ ≤ P * (N * ∑ b : Columns S B, ‖z b‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hP
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Columns S B)) (fun _ => (1 : ℝ)) (fun b => ‖z b‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_univ] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ = _ := by ring

private theorem sieve_norm_nonneg (S : Set (Ideal Integer)) (A B : ℝ) :
    0 ≤ sieveNormValue S A B := by
  unfold sieveNormValue
  split
  · exact sq_nonneg _
  · exact le_rfl

/-- A uniform bound for the squared output controls the squared sieve norm. -/
theorem sieve_norm_of_quadratic_bound {S A B L} (hL : 0 ≤ L)
    (h : ∀ z : Columns S B → ℂ,
      (∑ᶠ m : Columns S A, ‖columnSum z (normalizedGenerator m.val)‖ ^ 2) ≤
        L * coefficientMass z) :
    sieveNormValue S A B ≤ L := by
  classical
  letI : Finite (Columns S A) := (SexticSieveDefs.columns_finite S A).to_subtype
  letI : Finite (Columns S B) := (SexticSieveDefs.columns_finite S B).to_subtype
  letI := Fintype.ofFinite (Columns S A)
  letI := Fintype.ofFinite (Columns S B)
  let T := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (matrixValue S A B))
  unfold sieveNormValue
  rw [dite_eq_left ⟨inferInstance, inferInstance⟩]
  change ‖T‖ ^ 2 ≤ L
  have hT (v : EuclideanSpace ℂ (Columns S B)) : ‖T v‖ ^ 2 ≤ L * ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    specialize h (WithLp.ofLp v)
    have hrow (m : Columns S A) :
        (T v).ofLp m = columnSum v.ofLp (normalizedGenerator m.val) := by
      change (∑ b : Columns S B, sexticSymbol b.val (normalizedGenerator m.val) * v.ofLp b) = _
      simp only [columnSum, finsum_eq_sum_of_fintype, mul_comm]
    simpa only [hrow, finsum_eq_sum_of_fintype, coefficientMass] using h
  have hop : ‖T‖ ≤ Real.sqrt L := by
    refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun v => ?_
    apply le_of_sq_le_sq _ (by positivity)
    simpa only [mul_pow, Real.sq_sqrt hL] using hT v
  simpa only [Real.sq_sqrt hL] using pow_le_pow_left₀ (norm_nonneg _) hop 2

theorem initial_bound : Spec.initialBound := by
  classical
  intro moduli S hS
  refine ⟨fun p hA _ => ⟨sieve_norm_nonneg S p.1 p.2, add_nonneg (by linarith) (sq_nonneg _)⟩, ?_⟩
  intro ε hε
  obtain ⟨Φ, f, CΦ, hΦ⟩ := SexticIdeals.radial_majorant_exists
  obtain ⟨Kd, hKd, hd⟩ := diagonal_bound moduli S hS Φ f CΦ hΦ
  obtain ⟨Kp, hKp, hp⟩ := SexticPoissonPair.sieve_pair_bound moduli S hS Φ f CΦ hΦ ε hε
  obtain ⟨N, hN, hn⟩ := ideal_count_linear
  let K := max Kd (Kp * N)
  have hK : 0 < K := hKd.trans_le (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  rintro ⟨A, B⟩ (hA : 1 ≤ A) (hB : 1 ≤ B)
  change sieveNormValue S A B ≤ K * (2 * A * B) ^ ε * (A + B ^ 2)
  have hAB : 1 ≤ 2 * A * B := by
    calc
      1 ≤ 2 * A := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by linarith) hB
  let R := (2 * A * B) ^ ε
  have hR : 1 ≤ R := Real.one_le_rpow hAB hε.le
  apply sieve_norm_of_quadratic_bound (by positivity)
  intro z
  have hmass : 0 ≤ coefficientMass z := by
    letI := (SexticSieveDefs.columns_finite S B).fintype
    rw [coefficientMass, finsum_eq_sum_of_fintype]
    positivity
  have hcard : (Nat.card (Columns S B) : ℝ) ≤ N * B := by
    letI : Finite (idealsUpTo B) := (ZCount.ideals_up_to_finite B).to_subtype
    let incl (b : Columns S B) : idealsUpTo B := ⟨b.val, b.property.2.2⟩
    have hi : Function.Injective incl := fun _ _ h =>
      Subtype.ext (congrArg (fun c : idealsUpTo B => c.val) h)
    exact (Nat.cast_le.mpr (Nat.card_le_card_of_injective incl hi)).trans (hn B hB)
  obtain ⟨_, hmaj, hexp⟩ := weighted_expansion moduli S hS Φ f CΦ hΦ A B hA z
  have hoff := off_diagonal_bound z (by positivity : 0 ≤ Kp * R * B)
    (hp A B hA hB) hcard
  have hdiag := hd A B hA z
  calc
    _ ≤ weightedEnergy Φ A z := hmaj
    _ ≤ ‖diagonal Φ A z + offDiagonal Φ A z‖ := by
      rw [← hexp, Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ ‖diagonal Φ A z‖ + ‖offDiagonal Φ A z‖ := norm_add_le _ _
    _ ≤ Kd * A * coefficientMass z + Kp * R * B * (N * B) * coefficientMass z :=
      add_le_add hdiag hoff
    _ ≤ _ := by
      have hd' : Kd ≤ K * R :=
        (le_max_left _ _).trans (le_mul_of_one_le_right hK.le hR)
      have hp' : Kp * N * R ≤ K * R :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
      change _ ≤ K * R * (A + B ^ 2) * coefficientMass z
      rw [← add_mul]
      have hl : Kd * A + Kp * R * B * (N * B) ≤ K * R * (A + B ^ 2) := by
        rw [mul_add, show Kp * R * B * (N * B) = (Kp * N * R) * B ^ 2 by ring]
        exact add_le_add (mul_le_mul_of_nonneg_right hd' (by linarith))
          (mul_le_mul_of_nonneg_right hp' (sq_nonneg _))
      exact mul_le_mul_of_nonneg_right hl hmass

theorem hypothesis_two : Spec.hypothesisTwo := by
  intro moduli S hS
  obtain ⟨hnonneg, hbound⟩ := initial_bound moduli S hS
  have hterm (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
      A + B ^ (2 : ℕ) ≤ A + B ^ (2 : ℝ) + A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ) +
        A ^ (1 / 3 : ℝ) * B ^ (5 / 6 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  refine ⟨fun p hA hB => ⟨(hnonneg p hA hB).1,
    (hnonneg p hA hB).2.trans (hterm p.1 p.2 hA hB)⟩, ?_⟩
  intro ε hε
  obtain ⟨K, hK, hb⟩ := hbound ε hε
  exact ⟨K, hK, fun p hA hB => (hb p hA hB).trans
    (mul_le_mul_of_nonneg_left (hterm p.1 p.2 hA hB) (by positivity))⟩

end

end OrdinaryV89.SexticInitial
