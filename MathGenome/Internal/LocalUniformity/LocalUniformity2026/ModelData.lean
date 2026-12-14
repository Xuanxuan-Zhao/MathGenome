import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ModelData
import Mathlib.NumberTheory.DirichletCharacter.Bounds

open scoped BigOperators
open Filter

namespace LocalUniformity.ModelData

noncomputable section

abbrev modelLog := LocalUniformity.modelLog
abbrev modelLogLog := LocalUniformity.modelLogLog
abbrev modelCutoff := LocalUniformity.modelCutoff
abbrev modelHeight := LocalUniformity.modelHeight
abbrev modelLower := LocalUniformity.modelLower
abbrev modelUpper := LocalUniformity.modelUpper
abbrev modelUpperLog := LocalUniformity.modelUpperLog
abbrev modelDivisorCutoff := LocalUniformity.modelDivisorCutoff
abbrev roughDensity := LocalUniformity.roughDensity
abbrev smoothNumbers := LocalUniformity.smoothNumbers
abbrev roughNumbers := LocalUniformity.roughNumbers
abbrev roughDistanceSq := @LocalUniformity.roughDistanceSq
abbrev roughCoefficients := @LocalUniformity.roughCoefficients
abbrev roughDirichletSeries := @LocalUniformity.roughDirichletSeries
abbrev completeExtension := LocalUniformity.completeExtension
abbrev modelSequence := @LocalUniformity.modelSequence
abbrev completeModel := @LocalUniformity.completeModel

theorem cutoff_eventually_gt (A : ℝ) :
    ∀ᶠ X : ℝ in atTop, Real.rpow (modelLog X) A < modelCutoff X := by
  have hloglog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0,
    hloglog.eventually_gt_atTop (max A 0)] with X hL hl
  change 0 < modelLog X at hL
  change max A 0 < modelLogLog X at hl
  have hA := (le_max_left A 0).trans_lt hl
  have hpos := (le_max_right A 0).trans_lt hl
  change modelLog X ^ A < LocalUniformity.modelCutoff X
  rw [Real.rpow_def_of_pos hL, LocalUniformity.modelCutoff, Real.exp_lt_exp]
  change modelLogLog X * A < modelLogLog X ^ 2
  simpa only [pow_two] using mul_lt_mul_of_pos_left hA hpos

theorem one_smooth (R : ℝ) : 1 ∈ smoothNumbers R := by
  simp only [LocalUniformity.smoothNumbers, Set.mem_ofPred_eq, Nat.primeFactors_one]
  exact ⟨Nat.one_pos, fun p hp => (Finset.notMem_empty p hp).elim⟩

theorem one_rough (R : ℝ) : 1 ∈ roughNumbers R := by
  simp only [LocalUniformity.roughNumbers, Set.mem_ofPred_eq, Nat.primeFactors_one]
  exact ⟨Nat.one_pos, fun p hp => (Finset.notMem_empty p hp).elim⟩

private theorem characterSequence_norm_le_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ℕ) : ‖characterSequence χ n‖ ≤ 1 :=
  χ.norm_le_one _

private theorem characterTwist_norm_le_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) : ‖characterTwist χ τ n‖ ≤ 1 := by
  have hnorm : ‖archimedeanTwist τ n‖ = 1 := by
    simp only [archimedeanTwist, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, Real.exp_zero]
  rw [characterTwist, norm_mul, hnorm, mul_one]
  exact characterSequence_norm_le_one χ n

theorem rough_summable (R : ℝ) (b : ArithmeticSequence) {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (s : ℂ) (hb : OneBounded b) (hs : 1 < s.re) :
    LSeriesSummable (roughCoefficients R b ψ) s := by
  classical
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => ?_) hs
  unfold roughCoefficients LocalUniformity.roughCoefficients
  split_ifs
  · rw [norm_mul]
    simp only [conjugate, norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg _) (characterSequence_norm_le_one ψ n)).trans
      (hb n (Nat.pos_of_ne_zero hn))
  · simp

theorem completeExtension_one (f : ArithmeticSequence) : completeExtension f 1 = 1 := by
  simp [LocalUniformity.completeExtension]

theorem completeExtension_multiplicative (f : ArithmeticSequence) :
    CompletelyMultiplicative (completeExtension f) := by
  intro m n hm hn
  simp only [LocalUniformity.completeExtension, ← Nat.prod_factorization_eq_prod_primeFactors]
  rw [Nat.factorization_mul hm.ne' hn.ne']
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

private theorem completeExtension_prime_pow (f : ArithmeticSequence) (p a : ℕ)
    (hp : p.Prime) : completeExtension f (p ^ a) = f p ^ a := by
  change (p ^ a).factorization.prod (fun r k => f r ^ k) = f p ^ a
  rw [hp.factorization_pow, Finsupp.prod_single_index]
  exact pow_zero _

theorem completeExtension_prime (f : ArithmeticSequence) (p : ℕ) (hp : p.Prime) :
    completeExtension f p = f p := by
  simpa using completeExtension_prime_pow f p 1 hp

private theorem norm_product_le_one {s : Finset ℕ} {a : ℕ → ℂ}
    (h : ∀ p ∈ s, ‖a p‖ ≤ 1) : ‖∏ p ∈ s, a p‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) h

theorem completeExtension_one_bounded (f : ArithmeticSequence) (hf : OneBounded f) :
    OneBounded (completeExtension f) := by
  intro n _
  apply norm_product_le_one
  intro p hp
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hf p (Nat.prime_of_mem_primeFactors hp).pos)

variable (R : ℝ) (f : ArithmeticSequence) {q : ℕ} [NeZero q]
  (ξ : DirichletCharacter ℂ q) (τ : ℝ)

theorem model_one : modelSequence R f ξ τ 1 = 1 := by
  simp [LocalUniformity.modelSequence]

theorem model_multiplicative : CoprimeMultiplicative (modelSequence R f ξ τ) := by
  intro m n _ _ hmn
  let value (p a : ℕ) :=
    if (p : ℝ) ≤ R then f (p ^ a) else characterTwist ξ τ p ^ a
  change (m * n).factorization.prod value = m.factorization.prod value * n.factorization.prod value
  rw [Nat.factorization_mul_of_coprime hmn]
  exact Finsupp.prod_add_index_of_disjoint hmn.disjoint_primeFactors value

theorem model_prime_pow (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    modelSequence R f ξ τ (p ^ a) =
      if (p : ℝ) ≤ R then f (p ^ a) else characterTwist ξ τ p ^ a := by
  let value (r k : ℕ) :=
    if (r : ℝ) ≤ R then f (r ^ k) else characterTwist ξ τ r ^ k
  change (p ^ a).factorization.prod value = value p a
  rw [hp.factorization_pow]
  simp [Finsupp.prod, Finsupp.support_single _ ha.ne']

theorem model_one_bounded (hf : OneBounded f) : OneBounded (modelSequence R f ξ τ) := by
  intro n _
  apply norm_product_le_one
  intro p hp
  split_ifs
  · exact hf _ (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (characterTwist_norm_le_one ξ τ p)

theorem completeModel_one : completeModel R f ξ τ 1 = 1 :=
  completeExtension_one _

theorem completeModel_multiplicative : CompletelyMultiplicative (completeModel R f ξ τ) :=
  completeExtension_multiplicative _

theorem completeModel_prime_pow (p a : ℕ) (hp : p.Prime) :
    completeModel R f ξ τ (p ^ a) = modelSequence R f ξ τ p ^ a :=
  completeExtension_prime_pow _ p a hp

theorem completeModel_one_bounded (hf : OneBounded f) : OneBounded (completeModel R f ξ τ) :=
  completeExtension_one_bounded _ (model_one_bounded R f ξ τ hf)

theorem small_prime_agreement (p : ℕ) (hp : p.Prime) (hR : (p : ℝ) ≤ R) :
    completeExtension f p = f p ∧ modelSequence R f ξ τ p = f p ∧
      completeModel R f ξ τ p = f p := by
  have hmodel : modelSequence R f ξ τ p = f p := by
    simpa [hR] using model_prime_pow R f ξ τ p 1 hp Nat.one_pos
  exact ⟨completeExtension_prime f p hp, hmodel,
    (completeExtension_prime (modelSequence R f ξ τ) p hp).trans hmodel⟩

end
end LocalUniformity.ModelData
