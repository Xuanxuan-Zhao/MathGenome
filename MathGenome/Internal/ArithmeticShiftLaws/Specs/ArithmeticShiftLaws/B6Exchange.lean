import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BCodingData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BRiskData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingIterate

open Filter MeasureTheory OrdinaryV89

namespace ArithmeticShiftLaws.B6ExchangeSpecs

open CodingModelSpec (PrefixModel)
open CodingObservableSpec (Observable letter)
open CodingIterateSpec (binomialPositivePart)

universe u

abbrev meanIntegratedRiskType := CodingPairDataSpec.meanDilatedRiskType.{u}
abbrev meanPointRiskType := CodingIterateSpec.meanPointRiskType.{u}

/-- The lower prefix, weighted by the initial density `ρ`, times the
independent laws of the multiplier, auxiliary factor, marks and offset. -/
noncomputable def weightedExperiment {Ω : Type u} [MeasurableSpace Ω]
    (Q : PrefixModel Ω) {primes : Finset Nat.Primes} (π : BCodingDataSpecs.divisorLawValue)
    (wIn : BCodingDataSpecs.valuationCutoffValue primes) (H : ℕ) (C D : ℝ) (j : ℕ) :
    Measure (Ω × ((ℕ × ℕ × BScoresSpecs.marksValue H C) × ℝ)) :=
  ((Q.M CodingPairDataSpec.unitCutoff).withDensity
    (fun x => ENNReal.ofReal (BCodingDataSpecs.weightValue π wIn (Q.z x)))).prod
      ((BScoresSpecs.jointLawValue H C D j).prod BRiskDataSpecs.offsetLawValue)

/-- `h_j(t)` in the temporary units. Both multipliers are positive
almost surely in the large-height regime. -/
noncomputable def meanIntegratedRiskValue : meanIntegratedRiskType.{u} :=
  fun {_} [_] {primes} {Q} O π wIn H C D j t =>
    ∫ a, (let (x, (b, d, w), ξ) := a
      if hb : 0 < b then
        if hd : 0 < d then
          BRiskDataSpecs.integratedRiskValue O H C w (Q.D (⟨b, hb⟩ * ⟨d, hd⟩) x) ξ t
        else 0
      else 0) ∂weightedExperiment Q (primes := primes) π wIn H C D j

/-- The same experiment with squared prediction risk at a fixed threshold. -/
noncomputable def meanPointRiskValue : meanPointRiskType.{u} :=
  fun {_} [_] {Q} {primes} O π wIn H C D j t =>
    ∫ a, (let (x, (b, d, w), ξ) := a
      if hb : 0 < b then
        if hd : 0 < d then
          BRiskDataSpecs.riskValue O H C w (Q.D (⟨b, hb⟩ * ⟨d, hd⟩) x) ξ t
        else 0
      else 0) ∂weightedExperiment Q (primes := primes) π wIn H C D j

/-- Appendix B.6 and its iteration. The coefficient is absolute. Each
eventual estimate fixes the seed and the two prime range parameters before
taking the limit in height. -/
def pairExchangeStatement : Prop :=
  ∃ (c : Set.Icc (0 : ℝ) 1) (K K' : ℝ),
    0 < c.val ∧ c.val < 1 ∧ 0 < K ∧ 0 < K' ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
      {η : ℝ} (s : BCodingDataSpecs.seedValue O η),
      ∃ Q : PrefixModel Ω,
        CodingScaleSpec.Rescales P Q s.T₀.val s.T₀.property ∧
        Q.M CodingPairDataSpec.unitCutoff = P.M s.T₀ ∧
        ∃ O' : Observable Q, O'.V = O.V ∧ O'.χ = O.χ ∧
          (∀ i, letter O' i = letter O i) ∧
          (∀ C D : ℝ, 1 < D → D + 20 < C →
            ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
              let m := BScoresSpecs.walkLengthValue H C
              let h := meanIntegratedRiskValue O' s.π₀ s.wIn H C D
              (∀ j ≤ m, ∀ t, h j t ∈ Set.Icc 0 (max t 0)) ∧
              (∀ t, AntitoneOn (fun j => h j t) (Set.Iic m)) ∧
              (∀ j : ℕ, m / 2 ≤ j → j + 2 ≤ m → ∀ t : ℝ, 0 ≤ t → t ≤ m →
                h (j + 2) t ≤ (1 - c.val) * h j t + c.val * h j (t - 1 / 2) +
                  K * Real.sqrt η + ε)) ∧
          (let τ := c.val / 100
           ∀ D C : ℝ, 8 / τ < D → D + 20 < C →
            ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
              let m := BScoresSpecs.walkLengthValue H C
              let h := meanIntegratedRiskValue O' s.π₀ s.wIn H C D
              let B := binomialPositivePart (m / 4) c (2 * τ * m)
              0 < m ∧
                h m (2 * τ * m) ≤ B + (K' * Real.sqrt η + ε) * m ∧
                B ∈ Set.Icc 0 (ε * m) ∧
                meanPointRiskValue O' s.π₀ s.wIn H C D m (τ * m) ≤
                  h m (2 * τ * m) / (τ * m) ∧
                h m (2 * τ * m) / (τ * m) ≤ K' * Real.sqrt η + ε)

end ArithmeticShiftLaws.B6ExchangeSpecs
