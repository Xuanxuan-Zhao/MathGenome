import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingIterate
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingPairGain

open Filter MeasureTheory
open OrdinaryV89

namespace ShiftLimits.Specs.Coding.Exchange

open CodingModelSpec CodingObservableSpec CodingSeedSpec CodingScaleSpec
  CodingDrawsSpec CodingPairDataSpec CodingIterateSpec

universe v

/-- Section 16, equation (lower). The integral uses residue Haar probability. -/
def GainLower : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ C D : ℝ, 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop, ∀ b : ℕ, AdmissibleMultiplier H C b →
      a ≤ ∫ z, gainWeight H C b z ∂ProfiniteInt.haar

/-- The integrated risks, pair exchange and binomial iteration use one rescaling
and one exchange coefficient. The height is taken to infinity with the seed and
the prime range parameters fixed. -/
def PairExchange : Prop :=
  ∃ (c : Set.Icc (0 : ℝ) 1) (K K' : ℝ), 0 < c.val ∧ c.val < 1 ∧ 0 < K ∧ 0 < K' ∧
    ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
      {η : ℝ} (s : Seed O η),
      ∃ Q : PrefixModel Ω, Rescales P Q s.T₀.val s.T₀.property ∧
        ∃ O' : Observable Q, O'.V = O.V ∧ O'.χ = O.χ ∧
          (∀ i, letter O' i = letter O i) ∧
          (∀ C D : ℝ, 1 < D → D + 20 < C →
            ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
              let m := walkLength H C
              let h := meanDilatedRisk O' s.π₀ s.wIn H C D
              (∀ j ≤ m, ∀ t, h j t ∈ Set.Icc 0 (max t 0)) ∧
              (∀ t, AntitoneOn (fun j => h j t) (Set.Iic m)) ∧
              (∀ j : ℕ, m / 2 ≤ j → j + 2 ≤ m → ∀ t : ℝ, 0 ≤ t → t ≤ m →
                h (j + 2) t ≤ (1 - c.val) * h j t + c.val * h j (t - 1 / 2) +
                  K * Real.sqrt η + ε)) ∧
          (let τ := c.val / 100
           ∀ D C : ℝ, 8 / τ < D → D + 20 < C →
            ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
              let m := walkLength H C
              let h := meanDilatedRisk O' s.π₀ s.wIn H C D
              let B := binomialPositivePart (m / 4) c (2 * τ * m)
              0 < m ∧
                h m (2 * τ * m) ≤ B + (K' * Real.sqrt η + ε) * m ∧
                B ∈ Set.Icc 0 (ε * m) ∧
                meanPointRisk O' s.π₀ s.wIn H C D m (τ * m) ≤
                  h m (2 * τ * m) / (τ * m) ∧
                h m (2 * τ * m) / (τ * m) ≤ K' * Real.sqrt η + ε)

end ShiftLimits.Specs.Coding.Exchange
