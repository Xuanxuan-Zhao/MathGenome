import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PrimeList
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.KernelDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.GramBound
open scoped BigOperators
open LocalUniformity (primesUpTo)
open LocalUniformity.GramSpec (twist)

namespace OrdinaryV89.PrimeList

open private twist_neg_conj from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.KernelDefs

private theorem band_coefficients (Φ : ℝ → ℝ) (hΦ : GramCutoff Φ) (P : ℝ) (hP : 2 ≤ P)
    (left right : Bool) (c : ℕ → ℂ) (hc : ∀ p ∈ primeBand P left right, ‖c p‖ ≤ 1) :
    ∃ a : ℕ → ℂ,
      (∑ p ∈ primesUpTo (3 * P), ‖a p‖ ^ 2) ≤ (primeBandCard P left right : ℝ) / Real.log P ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
        star (primeInner P a (primeVector Φ P χ t)) = bandSum P left right c χ t := by
  classical
  let B := primeBand P left right
  let weight (p : ℕ) := Φ ((p : ℝ) / P) * Real.log p
  let a (p : ℕ) : ℂ := if p ∈ B then c p / (Real.sqrt (weight p) : ℂ) else 0
  have hPpos : 0 < P := by linarith
  have hlog : 0 < Real.log P := Real.log_pos (by linarith)
  have hband (p : ℕ) (hp : p ∈ B) : p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P := by
    obtain ⟨hp', hl, hr⟩ := (mem_primeBand P left right p).mp hp
    refine ⟨hp', ?_, ?_⟩
    · cases left
      · exact hl.le
      · exact hl
    · cases right
      · exact hr.le
      · exact hr
  have hsub : B ⊆ primesUpTo (3 * P) := by
    intro p hp
    obtain ⟨hpp, _, hhi⟩ := hband p hp
    exact (LocalUniformity.mem_primesUpTo _ _).mpr ⟨hpp, by linarith⟩
  have hweight (p : ℕ) (hp : p ∈ B) : Real.log P ≤ weight p := by
    obtain ⟨_, hlo, hhi⟩ := hband p hp
    have hcut : 1 ≤ Φ ((p : ℝ) / P) := hΦ.2.2.2.2 _
      ⟨(le_div_iff₀ hPpos).mpr (by simpa using hlo), (div_le_iff₀ hPpos).mpr hhi⟩
    have hlogp := Real.log_le_log hPpos hlo
    exact hlogp.trans (le_mul_of_one_le_left (hlog.le.trans hlogp) hcut)
  refine ⟨a, ?_, ?_⟩
  · rw [← Finset.sum_subset hsub (fun p _ hp => by simp [a, hp])]
    calc
      _ ≤ ∑ p ∈ B, 1 / Real.log P := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [a, ite_eq_left hp, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), div_pow,
          Real.sq_sqrt (hlog.le.trans (hweight p hp))]
        exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc p hp) 2)
          (hlog.le.trans (hweight p hp))).trans (by
            rw [one_pow]
            exact one_div_le_one_div_of_le hlog (hweight p hp))
      _ = _ := by simp [B, primeBandCard, div_eq_mul_inv]
  · intro q _ χ t
    rw [primeInner_conj, star_star, ← Finset.sum_subset hsub
      (fun p _ hp => by simp [a, hp])]
    change (∑ p ∈ B, a p * star (primeVector Φ P χ t p)) =
      ∑ p ∈ B, c p * χ p * twist p t
    apply Finset.sum_congr rfl
    intro p hp
    have hm : (Real.sqrt (weight p) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos_of_pos (hlog.trans_le (hweight p hp))).ne'
    have hreal (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
    simp only [a, ite_eq_left hp, LocalUniformity.GramSpec.primeVector, star_mul, star_star,
      hreal, twist_neg_conj (hband p hp).1.ne_zero]
    change c p / (Real.sqrt (weight p) : ℂ) *
      (twist p t * (χ p * (Real.sqrt (weight p) : ℂ))) = _
    field_simp

theorem prime_gram_conditional (gram : GramBoundSpec.primeGramStatement) :
    PrimeListSpec.primeGramStatement :=
  gram

theorem sparse_prime_list_conditional (gram : GramBoundSpec.primeGramStatement) :
    PrimeListSpec.sparsePrimeListStatement := by
  obtain ⟨K, hK, hgram⟩ := gram gramCutoff gramCutoff_valid
  obtain ⟨d, _, P₀, hd, _, hP₀, hcount⟩ := PrimeCounts.dyadicPrimesAllEndpoints
  refine ⟨2 * K / d, P₀, by positivity, by linarith, ?_⟩
  intro q _ P V J χ t hlarge hlist hsparse
  have hP : 2 ≤ P := by linarith
  have hlog : 0 < Real.log P := Real.log_pos (by linarith)
  have hE := sparse_kernelError P q J V hP hsparse
  refine ⟨hE, ?_⟩
  intro left right c hc
  let M : ℝ := primeBandCard P left right
  have hM : d * (P / Real.log P) ≤ M := (hcount P hlarge left right).1
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM
  obtain ⟨a, ha, hinner⟩ := band_coefficients gramCutoff gramCutoff_valid P hP left right c hc
  have hgram' :
      (∑ j, ‖bandSum P left right c (χ j) (t j)‖ ^ 2) ≤ 2 * K * (P / Real.log P) * M := by
    calc
      _ = ∑ j, ‖primeInner P a (primeVector gramCutoff P (χ j) (t j))‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← hinner q (χ j) (t j), norm_star]
      _ ≤ K * (P + (J : ℝ) * kernelError P q V) *
          (∑ p ∈ primesUpTo (3 * P), ‖a p‖ ^ 2) := hgram q P V J χ t a hP hlist
      _ ≤ K * (2 * P) * (M / Real.log P) := by
        calc
          _ ≤ K * (2 * P) * (∑ p ∈ primesUpTo (3 * P), ‖a p‖ ^ 2) := by
            gcongr
            linarith
          _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = _ := by ring
  have hratio : P / Real.log P ≤ M / d := (le_div_iff₀ hd).mpr (by simpa [mul_comm] using hM)
  have hnorm : (∑ j, ‖bandAverage P left right c (χ j) (t j)‖ ^ 2) =
      (∑ j, ‖bandSum P left right c (χ j) (t j)‖ ^ 2) / M ^ 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    simp [bandAverage, M, div_pow]
  rw [hnorm, div_le_iff₀ (sq_pos_of_pos hMpos)]
  calc
    _ ≤ 2 * K * (P / Real.log P) * M := hgram'
    _ ≤ 2 * K * (M / d) * M := by gcongr
    _ = _ := by ring

end OrdinaryV89.PrimeList

theorem _root_.«OrdinaryV89».«PrimeList».«prime_gram» : _root_.«OrdinaryV89».«PrimeListSpec».«primeGramStatement» :=
  @_root_.«OrdinaryV89».«PrimeList».«prime_gram_conditional» (@_root_.«OrdinaryV89».«GramBound».«prime_gram»)
theorem _root_.«OrdinaryV89».«PrimeList».«sparse_prime_list» : _root_.«OrdinaryV89».«PrimeListSpec».«sparsePrimeListStatement» :=
  @_root_.«OrdinaryV89».«PrimeList».«sparse_prime_list_conditional» (@_root_.«OrdinaryV89».«GramBound».«prime_gram»)
