import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCell
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingScores
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingVersions

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace OrdinaryV89.CodingJointSpec

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec
  CodingPairDataSpec CodingCellSpec CodingScoresSpec CodingVersionsSpec CodingInvariantSpec

universe v

/-- The selected-cell mean risk at fixed marks and offset. The lower prefix
retains its seed weight, and the multiplier has its conditional cell law. -/
noncomputable def fixedCellRisk {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {primes : Finset Nat.Primes} (O : Observable P) (π₀ : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes) (H : ℕ) (C τ : ℝ) (k : ℕ)
    (w : Marks H C) (ξ : ℝ) : ℝ :=
  ∫ a : ℕ, if ha : 0 < a then
    weightedExpectation P π₀ wIn
      (fun x => risk O H C w (P.D ⟨a, ha⟩ x) ξ (τ * walkLength H C))
    else 0 ∂cond (productLaw H C) (logCell H k)

/-- The simultaneous deterministic choice in equation (joint) along the
localized diagonal. The finite-table predictors retain their prefix versions
at the chosen marks and offset. -/
def JointStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (Q : ℕ → PrefixModel Ω)
    (O : ∀ n, Observable (Q n)) (primes : ℕ → Finset Nat.Primes)
    (π₀ : ℕ → CodingWeightSpec.DivisorLaw)
    (wIn : ∀ n, CodingWeightSpec.Cutoff (primes n)) (H k : ℕ → ℕ) (C D τ : ℝ),
    1 < D → D + 20 < C → 0 < τ → 8 < D * τ →
    Tendsto H atTop atTop →
    (∀ᶠ n in atTop, productLaw (H n) C (logCell (H n) (k n)) ≠ 0) →
    Tendsto (fun n => cellRisk (O n) (π₀ n) (wIn n) (H n) C D τ (k n))
      atTop (𝓝 0) →
    ∃ (w : ∀ n, Marks (H n) C) (ξ : ℕ → ℝ),
      (∀ n, (∀ p, w n p ∈ Set.Icc 0 1) ∧ ξ n ∈ Set.Ico 0 1) ∧
      (∀ᶠ n in atTop,
        scoreTail (H n) C (w n) (τ * walkLength (H n) C) ≤
          ENNReal.ofReal (Real.exp (-6 * walkLength (H n) C * logLogHeight (H n)))) ∧
      Tendsto (fun n => fixedCellRisk (O n) (π₀ n) (wIn n) (H n) C τ (k n)
        (w n) (ξ n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ (t : Cutoff) (ht : (Q n).M t ≪ (Q n).toPrefixData.reference),
        let s := τ * walkLength (H n) C
        let ν := completedPrefix (Q n).toPrefixData t ht
        let pred := fun j y => tablePrediction (O n) (H n) j
          (revealedIndices (Q n) (H n) C (w n) y (ξ n) s) y
        ∀ᵐ y ∂(Q n).M t, ∀ j,
          pred j y = ν[letter (O n) j | revelationInformation (O n) (H n) C (w n) (ξ n) s] y ∧
          finiteRisk (O n) (H n) j (revealedIndices (Q n) (H n) C (w n) y (ξ n) s) y =
            ν[(fun x => (letter (O n) j x - pred j x) ^ 2) |
              (Q n).toPrefixData.lowPrimeInformation (H n)] y

end OrdinaryV89.CodingJointSpec
