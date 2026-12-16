import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticDyadicWeights

namespace ShiftLimits.Analytic.FiniteTrigger.Spec

open OrdinaryV89 OrdinaryV89.SexticInverseSeriesSpec
open OrdinaryV89.SexticDyadicWeights.Spec (StarredIdeal)
open LocalUniformity.Eisenstein
open scoped ContDiff

/-- Appendix B. A violation at an eligible moment `m` forces a large
coefficient of the starred ideal Möbius series in every late window. -/
def largeInverseCoefficientStatement : Prop :=
  ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∀ m : ℕ, m₀ ≤ m →
      ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ),
        ψ.IsPrimitive → ¬ sexticExceptional ψ v →
        Real.log (sexticHeight ψ v) ≤ Real.exp ((1 / 10 ^ 7 : ℝ) * m) →
        Real.exp (-(5 / 10 ^ 7 : ℝ) * m) < ‖sexticCoefficient ψ v m‖ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∃ k : ℕ, N ≤ k ∧ k ≤ 2 * N ∧
            Real.exp (-(4 / 10 ^ 6 : ℝ) * N) <
              ‖PowerSeries.coeff k (mobiusSeries ψ v)‖

/-- Appendix B, (cut-trigger). The derivative bounds are uniform in the
moment, character, frequency and length. The threshold for the length can
depend on the fixed offending triple. -/
def weightedIdealSumStatement : Prop :=
  ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧
      ∀ m : ℕ, m₀ ≤ m →
        ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ),
          ψ.IsPrimitive → ¬ sexticExceptional ψ v →
          Real.log (sexticHeight ψ v) ≤ Real.exp ((1 / 10 ^ 7 : ℝ) * m) →
          Real.exp (-(5 / 10 ^ 7 : ℝ) * m) < ‖sexticCoefficient ψ v m‖ →
          ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
            ∃ l : ℤ, ∃ W : ℝ → ℝ,
              let D : ℝ := (2 : ℝ) ^ l
              let summand (I : StarredIdeal ψ) : ℂ :=
                let n := idealNorm I.val
                (idealMobius I.val : ℂ) * LocalUniformity.characterSequence ψ n *
                  LocalUniformity.archimedeanTwist v n * (W ((n : ℝ) / D) : ℂ)
              Real.exp ((N : ℝ) / 5) ≤ D ∧ D ≤ Real.exp (6 * N) ∧
              ContDiff ℝ ∞ W ∧ tsupport W ⊆ Set.Icc (1 / 2 : ℝ) 2 ∧
              (∀ j i : ℕ, i ≤ j → ∀ x : ℝ, ‖iteratedDeriv i W x‖ ≤ C j) ∧
              (Function.support summand).Finite ∧
              D * Real.exp (-(5 / 10 ^ 6 : ℝ) * N) ≤
                ‖∑' I : StarredIdeal ψ, summand I‖

end ShiftLimits.Analytic.FiniteTrigger.Spec
