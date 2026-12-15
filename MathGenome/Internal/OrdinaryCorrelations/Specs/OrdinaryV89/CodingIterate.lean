import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingMove
import Mathlib.Probability.Distributions.Binomial

open Filter MeasureTheory ProbabilityTheory

namespace OrdinaryV89.CodingIterateSpec

open CodingModelSpec CodingObservableSpec CodingSeedSpec CodingScaleSpec
  CodingDrawsSpec CodingRiskSpec CodingPairDataSpec

/-- The weighted mean squared prediction error at a fixed threshold. -/
noncomputable def meanPointRisk {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {primes : Finset Nat.Primes} (O : Observable P) (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes) (H : ℕ) (C D : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ∫ a, (let (x, (b, d, w), ξ) := a
    if hb : 0 < b then
      if hd : 0 < d then risk O H C w (P.D (⟨b, hb⟩ * ⟨d, hd⟩) x) ξ t else 0
    else 0) ∂weightedSampleLaw P π wIn H C D j

abbrev meanPointRiskType :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {primes : Finset Nat.Primes},
    Observable P → CodingWeightSpec.DivisorLaw → CodingWeightSpec.Cutoff primes →
      ℕ → ℝ → ℝ → ℕ → ℝ → ℝ

/-- The contribution of the surviving positive thresholds under the binomial law. -/
noncomputable def binomialPositivePart (n : ℕ) (c : Set.Icc (0 : ℝ) 1) (t : ℝ) : ℝ :=
  ∫ y : ℕ, max (t - (y : ℝ) / 2) 0 ∂binomial n c

universe v

/-- Iteration and the endpoint bound in Section 8.2. All seed data and the
fixed parameters are chosen before the eventual estimates in height. -/
def IterateStatement : Prop :=
  ∃ (c : Set.Icc (0 : ℝ) 1) (K : ℝ), 0 < c.val ∧ c.val < 1 ∧ 0 < K ∧
    ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
      {η : ℝ} (s : Seed O η),
      ∃ Q : PrefixModel Ω, Rescales P Q s.T₀.val s.T₀.property ∧
        ∃ O' : Observable Q, O'.V = O.V ∧ O'.χ = O.χ ∧
          (∀ i, letter O' i = letter O i) ∧
          let τ := c.val / 100
          ∀ D C : ℝ, 8 / τ < D → D + 20 < C →
            ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
              let m := walkLength H C
              let h := meanDilatedRisk O' s.π₀ s.wIn H C D
              let B := binomialPositivePart (m / 4) c (2 * τ * m)
              0 < m ∧
                h m (2 * τ * m) ≤ B + (K * Real.sqrt η + ε) * m ∧
                B ≤ ε * m ∧
                meanPointRisk O' s.π₀ s.wIn H C D m (τ * m) ≤
                  h m (2 * τ * m) / (τ * m) ∧
                h m (2 * τ * m) / (τ * m) ≤ K * Real.sqrt η + ε

end OrdinaryV89.CodingIterateSpec
