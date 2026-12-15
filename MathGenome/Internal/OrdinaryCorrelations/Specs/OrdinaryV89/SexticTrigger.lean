import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticDyadicWeights

/-! The weighted ideal sum forced by a counterexample to the prime-power
coefficient bound (Appendix B, paper.tex 6117–6144). -/

namespace OrdinaryV89.SexticTriggerSpec

open SexticDyadicWeights.Spec
open LocalUniformity.Eisenstein
open scoped ContDiff

/-- The scale and weight can vary with (N). All derivative bounds are uniform,
and the pair and the counterexample index are fixed before (N) tends to infinity. -/
def triggerStatement : Prop :=
  ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧
      ∀ (m : ℕ), m₀ ≤ m →
        ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ),
          ψ.IsPrimitive → ¬ sexticExceptional ψ v →
          Real.log (sexticHeight ψ v) ≤ Real.exp ((1 / 10 ^ 7 : ℝ) * m) →
          Real.exp (-(5 / 10 ^ 7 : ℝ) * m) < ‖sexticCoefficient ψ v m‖ →
          ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
            ∃ (k : ℕ) (l : ℤ), N ≤ k ∧ k ≤ 2 * N ∧ l ∈ retained N ∧
              Real.exp ((N : ℝ) / 5) ≤ scale l ∧ scale l ≤ Real.exp (6 * N) ∧
              ContDiff ℝ ∞ (weight (scale l) k) ∧
              Function.support (weight (scale l) k) ⊆ Set.Icc (1 / 2 : ℝ) 2 ∧
              (∀ j i : ℕ, i ≤ j → ∀ x : ℝ, ‖iteratedDeriv i (weight (scale l) k) x‖ ≤ C j) ∧
              scale l * Real.exp (-(5 / 10 ^ 6 : ℝ) * N) ≤
                ‖∑' I : StarredIdeal ψ, twist ψ v I *
                  (weight (scale l) k ((idealNorm I.val : ℝ) / scale l) : ℂ)‖

end OrdinaryV89.SexticTriggerSpec
