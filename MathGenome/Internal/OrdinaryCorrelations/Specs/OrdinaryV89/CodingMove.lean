import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingPairData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSeed
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingScale

open Filter

namespace OrdinaryV89.CodingMoveSpec

open CodingModelSpec CodingObservableSpec CodingSeedSpec CodingScaleSpec
  CodingDrawsSpec CodingPairDataSpec

universe v

/-- Pair exchange, Theorem 8.1. The constants are absolute, and the
height threshold is uniform in both the step and the risk threshold. -/
def MoveStatement : Prop :=
  ∃ c K : ℝ, 0 < c ∧ c < 1 ∧ 0 < K ∧
    ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
      {η : ℝ} (s : Seed O η),
      ∃ Q : PrefixModel Ω, Rescales P Q s.T₀.val s.T₀.property ∧
        ∃ O' : Observable Q, O'.V = O.V ∧ O'.χ = O.χ ∧
          (∀ i, letter O' i = letter O i) ∧
          ∀ C D : ℝ, 1 < D → D + 20 < C →
            ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
              ∀ j : ℕ, walkLength H C / 2 ≤ j → j + 2 ≤ walkLength H C →
                ∀ t : ℝ, 0 ≤ t → t ≤ walkLength H C →
                  let h := meanDilatedRisk O' s.π₀ s.wIn H C D
                  h (j + 2) t ≤ (1 - c) * h j t + c * h j (t - 1 / 2) +
                    K * Real.sqrt η + ε

end OrdinaryV89.CodingMoveSpec
