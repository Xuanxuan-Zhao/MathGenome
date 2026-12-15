import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticInverseSeries

namespace OrdinaryV89.SexticLargeInverseCoefficientSpec

open SexticInverseSeriesSpec

/-- A large prime-power coefficient at sufficiently small height forces a large
ideal Möbius coefficient in every sufficiently late window `[N, 2N]`.
The threshold for `m` is absolute, while the threshold for `N` may depend
on the pair and on `m`. -/
def largeInverseCoefficientStatement : Prop :=
  ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∀ (m : ℕ), m₀ ≤ m →
      ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ),
        ψ.IsPrimitive → ¬ sexticExceptional ψ v →
        Real.log (sexticHeight ψ v) ≤ Real.exp ((1 / 10 ^ 7 : ℝ) * m) →
        Real.exp (-(5 / 10 ^ 7 : ℝ) * m) < ‖sexticCoefficient ψ v m‖ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∃ k : ℕ, N ≤ k ∧ k ≤ 2 * N ∧
            Real.exp (-(4 / 10 ^ 6 : ℝ) * N) < ‖mobiusCoefficient ψ v k‖

end OrdinaryV89.SexticLargeInverseCoefficientSpec
