import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Entropy
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Loglaw
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SignMaximum

open scoped BigOperators

namespace LocalUniformity.OrbitBoundSpec

noncomputable section

/-- The Liouville observable along the orbit starting at `y`. -/
def orbitSequence {Y : Type*} (T : Y → Y) (F : Y → ℂ)
    (w : ArithmeticSequence) (y : Y) : ArithmeticSequence :=
  fun n => w n * liouville n * F ((T^[n]) y)

/-- The largest correlation of a fixed sign word with a length-`J` orbit segment,
allowing all `q` phases of the periodic weight. Indices are shifted from Fin indices
to the indices 1 through `J` and 1 through `q`. -/
def signOrbitMaximum {Y : Type*} (T : Y → Y) (F : Y → ℂ)
    (w : ArithmeticSequence) (q J : ℕ) (σ : Fin J → Bool) : ℝ :=
  ⨆ (z : Y) (r : Fin q),
    ‖(∑ j : Fin J, (SignMaximumSpec.sign (σ j) : ℂ) *
      (w ((r.val + 1) + (j.val + 1)) * F ((T^[j.val + 1]) z))) / (J : ℂ)‖

/-- Uniform product expectation of the maximum over orbit segments and phases. -/
def signOrbitMean {Y : Type*} (T : Y → Y) (F : Y → ℂ)
    (w : ArithmeticSequence) (q J : ℕ) : ℝ :=
  finiteAverage (Finset.univ : Finset (Fin J → Bool)) (signOrbitMaximum T F w q J)

/-- The uniform upper limit in the logarithmic window is bounded by the mean
over independent signs at every fixed positive length. -/
def orbitLimsupStatement : Prop :=
  ∀ {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (T : Y → Y), Continuous T → HasZeroOrbitBallEntropy T →
    ∀ (F : Y → ℂ), Continuous F → (∀ y, ‖F y‖ ≤ 1) →
    ∀ (w : ArithmeticSequence), OneBounded w →
    ∀ (q : ℕ), 0 < q → (∀ n, 0 < n → w (n + q) = w n) →
    ∀ (J : ℕ), 0 < J →
    ∀ ε : ℝ, 0 < ε → ∃ Ω : ℝ, ∀ X ω : ℝ, LogAdmissible X ω → Ω ≤ ω →
      (⨆ y : Y, ‖LoglawSpec.harmonicExpectation X ω (orbitSequence T F w y)‖)
        ≤ signOrbitMean T F w q J + ε

/-- At one continuity radius, the mean has the stated quantitative estimate
at all positive lengths. The covering number uses times 0 through `J`. -/
def orbitCoverBoundStatement : Prop :=
  ∀ {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (T : Y → Y), Continuous T → HasZeroOrbitBallEntropy T →
    ∀ (F : Y → ℂ), Continuous F → (∀ y, ‖F y‖ ≤ 1) →
    ∀ (w : ArithmeticSequence), OneBounded w →
    ∀ (q : ℕ), 0 < q → (∀ n, 0 < n → w (n + q) = w n) →
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ J : ℕ, 0 < J →
        signOrbitMean T F w q J ≤
          η + 2 * Real.sqrt
            (2 * Real.log (4 * (q : ℝ) * ((orbitBallCoverNumber T δ (J + 1)).toNat : ℝ)) /
              (J : ℝ))

end
end LocalUniformity.OrbitBoundSpec
