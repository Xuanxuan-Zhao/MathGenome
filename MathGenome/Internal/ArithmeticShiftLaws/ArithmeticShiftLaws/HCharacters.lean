import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.HCharacters
import Mathlib.NumberTheory.LSeries.Nonvanishing

open Complex DirichletCharacter Filter
open scoped BigOperators Topology LSeries.notation

namespace ArithmeticShiftLaws.HCharacters

variable {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) {s : ℂ}

theorem dirichletSeries (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ ‖χ n * (n : ℂ) ^ (-s)‖) ∧
    HasSum (fun n : ℕ ↦ χ n * (n : ℂ) ^ (-s)) (LFunction χ s) := by
  -- The zero-index summand vanishes, so the natural-number sum starts at one.
  have h := summable_dirichletSummand χ hs
  have hsum := h.of_norm.hasSum
  rw [tsum_dirichletSummand χ hs, ← LFunction_eq_LSeries χ hs] at hsum
  exact ⟨h, hsum⟩

theorem eulerProduct (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes ↦ ‖-Complex.log (1 - χ p * (p : ℂ) ^ (-s))‖) ∧
    HasProd (fun p : Nat.Primes ↦ (1 - χ p * (p : ℂ) ^ (-s))⁻¹) (LFunction χ s) := by
  refine ⟨summable_norm_iff.mpr (χ.summable_neg_log_one_sub_mul_prime_cpow hs), ?_⟩
  rw [LFunction_eq_LSeries χ hs]
  exact χ.LSeries_eulerProduct_hasProd hs

theorem negativeLogDerivative (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ ‖χ n * (ArithmeticFunction.vonMangoldt n : ℂ) *
      (n : ℂ) ^ (-s)‖) ∧
    HasSum (fun n : ℕ ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s))
      (-deriv (LFunction χ) s / LFunction χ s) := by
  have hsum : LSeriesHasSum (↗χ * ↗ArithmeticFunction.vonMangoldt) s (LSeries _ s) :=
    (show Summable _ from χ.LSeriesSummable_twist_vonMangoldt hs).hasSum
  have hterm (n : ℕ) :
      LSeries.term (fun m : ℕ ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) s n =
        χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s) := by
    rw [LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re hs), cpow_neg, div_eq_mul_inv]
  rw [LSeries_twist_vonMangoldt_eq χ hs, ← deriv_LFunction_eq_deriv_LSeries χ hs,
    ← LFunction_eq_LSeries χ hs] at hsum
  change HasSum (fun n ↦ LSeries.term
    (fun m : ℕ ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) s n) _ at hsum
  simp only [hterm] at hsum
  exact ⟨summable_norm_iff.mpr hsum.summable, hsum⟩

theorem analyticContinuation (h : χ ≠ 1 ∨ s ≠ 1) : AnalyticAt ℂ (LFunction χ) s := by
  rcases h with hχ | hs
  · exact (differentiable_LFunction hχ).analyticAt s
  · apply DifferentiableOn.analyticAt (s := {(1 : ℂ)}ᶜ)
    · intro z hz
      exact (differentiableAt_LFunction χ z (.inl hz)).differentiableWithinAt
    · exact isOpen_compl_singleton.mem_nhds hs

theorem principalFactor (hs : s ≠ 1) :
    LFunction (1 : DirichletCharacter ℂ Q) s =
      riemannZeta s * ∏ p ∈ Q.primeFactors, (1 - (p : ℂ) ^ (-s)) := by
  simpa only [mul_comm] using LFunctionTrivChar_eq_mul_riemannZeta (N := Q) hs

theorem principalSimplePole (Q : ℕ) [NeZero Q] :
    let residue : ℂ := ∏ p ∈ Q.primeFactors, (1 - (p : ℂ)⁻¹)
    residue ≠ 0 ∧
      AnalyticAt ℂ (Function.update
        (fun s ↦ (s - 1) * LFunction (1 : DirichletCharacter ℂ Q) s) 1 residue) 1 ∧
      Tendsto (fun s ↦ (s - 1) * LFunction (1 : DirichletCharacter ℂ Q) s)
        (𝓝[≠] 1) (𝓝 residue) := by
  refine ⟨?_, (differentiable_LFunctionTrivChar₁ Q).analyticAt 1,
    LFunctionTrivChar_residue_one⟩
  simpa only [LFunctionTrivChar₁, Function.update_self] using
    LFunctionTrivChar₁_apply_one_ne_zero Q

theorem boundaryNonvanishing (hχs : χ ≠ 1 ∨ s ≠ 1) (hs : 1 ≤ s.re) :
    LFunction χ s ≠ 0 :=
  χ.LFunction_ne_zero_of_one_le_re hχs hs

end ArithmeticShiftLaws.HCharacters
