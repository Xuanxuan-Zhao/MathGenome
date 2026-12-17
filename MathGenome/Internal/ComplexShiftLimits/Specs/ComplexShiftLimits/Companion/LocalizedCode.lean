import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.InitialCodeData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.RiskData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDensity
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDecode

open Filter MeasureTheory OrdinaryV89 ProbabilityTheory
open scoped ENNReal Topology

namespace ComplexShiftLimits.Companion.LocalizedCodeSpec

open CodingModelSpec CodingObservableSpec CodingScaleSpec CodingSeedSpec
  CodingDrawsSpec CodingCellSpec CodingWeightSpec

universe u

/-- Localization of the random dilation and a single deterministic choice of
marks and window offset for each selected cell. The parameters (D,C) are
fixed before the diagonal heights are chosen. -/
noncomputable def localizedStatement : Prop :=
  ∃ c K : ℝ, 0 < c ∧ c < 1 ∧ 0 < K ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
      {η : ℕ → ℝ} (seed : ∀ n, Seed O (η n)),
      Antitone η → Tendsto η atTop (𝓝 0) →
      (∀ bound : ℕ, ∀ᶠ n in atTop, primesAbove (seed n).primes bound) →
      let τ := c / 100
      ∀ D C : ℝ, 8 / τ < D → D + 20 < C →
        ∃ (Q : ℕ → PrefixModel Ω) (O' : ∀ n, Observable (Q n))
          (H k : ℕ → ℕ) (π : ℕ → DivisorLaw)
          (w₁ : ∀ n, CodingWeightSpec.Cutoff (pool (H n) C ∪ auxiliaryPrimes (H n)))
          (w : ∀ n, Marks (H n) C) (ξ : ℕ → ℝ),
          let L := fun n => logHeight (H n)
          let ℓ := fun n => logLogHeight (H n)
          let m := fun n => walkLength (H n) C
          let T₁ := fun n => cellLeft (H n) (k n)
          let N := fun n => ⌈(H n : ℝ) * T₁ n⌉₊
          let μ := fun n => productLaw (H n) C
          let E := fun n => logCell (H n) (k n)
          let M := fun n => (seed n).M₀ * Real.exp (2 * (m n : ℝ) * ℓ n)
          (∀ n, Rescales P (Q n) (seed n).T₀.val (seed n).T₀.property ∧
            (O' n).V = O.V ∧ (O' n).χ = O.χ ∧ ∀ i, letter (O' n) i = letter O i) ∧
          Tendsto H atTop atTop ∧ Tendsto N atTop atTop ∧
          Tendsto (fun n =>
            Real.log (2 + (seed n).T₀.val * (seed n).M₀ * max 1 (seed n).F₀) / L n)
            atTop (𝓝 0) ∧
          Tendsto (fun n => CodingIterateSpec.meanPointRisk (O' n) (seed n).π₀
            (seed n).wIn (H n) C D (m n) (τ * m n)) atTop (𝓝 0) ∧
          Tendsto (fun n => cellRisk (O' n) (seed n).π₀ (seed n).wIn (H n) C D τ (k n))
            atTop (𝓝 0) ∧
          (∀ n, 0 < ℓ n ∧
            (∀ p ∈ pool (H n) C ∪ auxiliaryPrimes (H n), (seed n).F₀ < (p.val : ℝ)) ∧
            IsProbabilityMeasure (μ n) ∧
            ENNReal.ofReal ((L n ^ 2)⁻¹) ≤ μ n (E n) ∧
            IsProbabilityMeasure (cond (μ n) (E n)) ∧
            1 ≤ T₁ n ∧ L n ≤ Real.log (N n) ∧ Real.log (N n) ≤ 1.002 * L n) ∧
          (∀ᶠ n in atTop,
            (π n).usesPrimes (pool (H n) C ∪ auxiliaryPrimes (H n)) ∧
            (∀ a : ℕ+, (π n).mass a = (cond (μ n) (E n) {a.val}).toReal) ∧
            (∀ a ∈ (π n).mass.support,
              T₁ n ≤ (a.val : ℝ) ∧ (a.val : ℝ) ≤ T₁ n * Real.exp (1 / (2 * ℓ n)) ∧
              (a.val : ℝ) ≤ (N n : ℝ) ^ (1 / 4 : ℝ)) ∧
            (∀ a : ℕ+, (a.val : ℝ) * (π n).mass a ≤
              L n ^ 2 * Real.exp (L n ^ (7 / 12 : ℝ)) * ((m n).factorial : ℝ) * K ^ m n) ∧
            1 ≤ M n ∧ M n ≤ (N n : ℝ) ^ (1 / 8 : ℝ) ∧
            (∀ z, 0 ≤ weight (π n) (w₁ n) z ∧
              weight (π n) (w₁ n) z ≤ Real.exp (2 * (m n : ℝ) * ℓ n) ∧
              0 ≤ (seed n).rho z * weight (π n) (w₁ n) z ∧
              (seed n).rho z * weight (π n) (w₁ n) z ≤ M n)) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
            L n ^ 2 * Real.exp (L n ^ (7 / 12 : ℝ)) * ((m n).factorial : ℝ) * K ^ m n ≤
              Real.exp ((1 + ε) * (m n : ℝ) * ℓ n)) ∧
          (∀ n, (w₁ n).toFun = CodingDensitySpec.cutoffFun (H n) C) ∧
          Tendsto (fun n => ∫ z, (w₁ n).toFun z ∂ProfiniteInt.haar) atTop (𝓝 1) ∧
          (∀ n, (∀ p, w n p ∈ Set.Icc 0 1) ∧ ξ n ∈ Set.Ico 0 1) ∧
          (∀ᶠ n in atTop,
            (∫ z, {z | τ * m n ≤ score (H n) C (w n) z}.indicator (fun _ => (1 : ℝ)) z
              ∂ProfiniteInt.haar) ≤ Real.exp (-6 * (m n : ℝ) * ℓ n)) ∧
          Tendsto (fun n => CodingDecodeSpec.dilatedMean (O' n) (H n) C (w n) (ξ n)
            (τ * m n) (π n) (seed n).rho) atTop (𝓝 0)

end ComplexShiftLimits.Companion.LocalizedCodeSpec
