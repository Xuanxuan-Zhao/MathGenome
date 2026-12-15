import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingIterate

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace OrdinaryV89.CodingCellSpec

open CodingDrawsSpec CodingModelSpec CodingObservableSpec CodingSeedSpec CodingScaleSpec
  CodingPairDataSpec CodingRiskSpec

noncomputable section

/-- The law of the product of the independent multiplier and auxiliary draws. -/
def productLaw (H : ℕ) (C : ℝ) : Measure ℕ :=
  Measure.map (fun p : ℕ × ℕ => p.1 * p.2)
    ((multiplierLaw H C (walkLength H C)).prod (auxiliaryLaw H))

/-- Cell (k) has left endpoint (k/(2\ell)) in logarithmic coordinates. -/
def logCell (H k : ℕ) : Set ℕ :=
  {a | 0 < a ∧ Real.log (a : ℝ) ∈
    Set.Ico ((k : ℝ) / (2 * logLogHeight H)) (((k : ℝ) + 1) / (2 * logLogHeight H))}

def cellLeft (H k : ℕ) : ℝ := Real.exp ((k : ℝ) / (2 * logLogHeight H))

/-- The endpoint loss integrated on the cell, divided by its probability in
the original multiplier law. The seed weight is included only in the numerator. -/
def cellRisk {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {primes : Finset Nat.Primes} (O : Observable P) (π₀ : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes) (H : ℕ) (C D τ : ℝ) (k : ℕ) : ℝ :=
  (∫ v in {v | v.2.1.1 * v.2.1.2.1 ∈ logCell H k},
    (let (x, (b, d, w), ξ) := v
     if hb : 0 < b then
       if hd : 0 < d then
         risk O H C w (P.D (⟨b, hb⟩ * ⟨d, hd⟩) x) ξ (τ * walkLength H C)
       else 0
     else 0) ∂weightedSampleLaw P π₀ wIn H C D (walkLength H C)) /
    (productLaw H C (logCell H k)).toReal

universe v

/-- Section 9.1 up to the choice of the local scale. The diagonal height
is selected after the seed data, with fixed parameters in the two draw laws. -/
def CellStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧
    ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
      {η : ℕ → ℝ} (s : ∀ n, Seed O (η n)),
      Antitone η → Tendsto η atTop (𝓝 0) →
      (∀ bound : ℕ, ∀ᶠ n in atTop, CodingWeightSpec.primesAbove (s n).primes bound) →
      let τ := c / 100
      ∀ D C : ℝ, 8 / τ < D → D + 20 < C →
        ∃ (Q : ℕ → PrefixModel Ω)
          (O' : ∀ n, Observable (Q n))
          (H k : ℕ → ℕ),
          (∀ n, Rescales P (Q n) (s n).T₀.val (s n).T₀.property ∧
            (O' n).V = O.V ∧ (O' n).χ = O.χ ∧ ∀ i, letter (O' n) i = letter O i) ∧
          Tendsto H atTop atTop ∧
          Tendsto (fun n =>
            Real.log (2 + (s n).T₀.val * (s n).M₀ * max 1 (s n).F₀) / logHeight (H n))
            atTop (𝓝 0) ∧
          Tendsto (fun n => CodingIterateSpec.meanPointRisk (O' n) (s n).π₀ (s n).wIn
            (H n) C D (walkLength (H n) C) (τ * walkLength (H n) C)) atTop (𝓝 0) ∧
          Tendsto (fun n => cellRisk (O' n) (s n).π₀ (s n).wIn (H n) C D τ (k n))
            atTop (𝓝 0) ∧
          Tendsto (fun n => ⌈(H n : ℝ) * cellLeft (H n) (k n)⌉₊) atTop atTop ∧
          ∀ n,
            let L := logHeight (H n)
            let ℓ := logLogHeight (H n)
            let T₁ := cellLeft (H n) (k n)
            let N := ⌈(H n : ℝ) * T₁⌉₊
            let μ := productLaw (H n) C
            let E := logCell (H n) (k n)
            let π := cond μ E
            0 < ℓ ∧
            (∀ p ∈ pool (H n) C ∪ auxiliaryPrimes (H n), max 1 (s n).F₀ < (p.val : ℝ)) ∧
            IsProbabilityMeasure μ ∧
            (ENNReal.ofReal ((L ^ 2)⁻¹) ≤ μ E) ∧ IsProbabilityMeasure π ∧
            1 ≤ T₁ ∧ L ≤ Real.log N ∧ Real.log N ≤ 1.002 * L ∧
            ∀ᵐ a : ℕ ∂π, T₁ ≤ (a : ℝ) ∧ (a : ℝ) ≤ T₁ * Real.exp (1 / (2 * ℓ)) ∧
              (a : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ)

end
end OrdinaryV89.CodingCellSpec
