import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.RiskData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ScoreData
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Risk

/-! The window predictions and comparisons in the companion's
equations (window), (dilate), (drops), and (inter). -/

open Filter MeasureTheory OrdinaryV89

namespace ComplexShiftLimits.Companion.RiskComparisonsSpec

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec
  CodingVersionsSpec ShiftLimits.Coding.RiskSpec

universe u

/-- The pool coordinates are available in the prior, and the mark law is
nondegenerate at every sufficiently large height. -/
def heightConditions : Prop :=
  ∀ C₀ D₀ : ℝ, ScoreDataSpec.AllowedParameters C₀ D₀ →
    ∀ᶠ H : ℕ in atTop, 0 < H ∧ PoolReadable H C₀ ∧
      markProbability H D₀ ∈ Set.Ioc 0 1

/-- Common versions at all prefixes, joint measurability, and the comparison
and charging identities on one reference-conull set at each height. -/
def windowEstimates : Prop :=
  WindowVersions.{u} ∧
  ∀ C₀ D₀ : ℝ, ScoreDataSpec.AllowedParameters C₀ D₀ →
    ∀ᶠ H : ℕ in atTop,
      0 < H ∧ PoolReadable H C₀ ∧ markProbability H D₀ ∈ Set.Ioc 0 1 ∧
      (∀ᵐ w ∂marksLaw H C₀ D₀, ∀ p, w p ∈ Set.Icc 0 1) ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] (P : PrefixModel Ω),
        ∀ᵐ w ∂marksLaw H C₀ D₀, ∀ y ξ s i,
          i ∈ scoreGroup P H C₀ w y ξ s →
          groupPrimes P H C₀ w y ξ s = positivePrimes P H C₀ w y i) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P),
        ∀ᵐ y ∂P.toPrefixData.reference,
          0 < P.u y ∧
          (∀ (j : ℤ) (A : Finset ℤ),
            (∀ b a, 0 ≤ jointMass O H j A b a y) ∧
            (∑ b : Pattern O A, ∑ a : ↥(alphabet O), jointMass O H j A b a y) = 1 ∧
            tablePrediction O H j A y = finitePrediction O H j A y ∧
            tableRisk O H j A y = finiteRisk O H j A y ∧
            (∀ b, |tableMean O H j A b y| ≤ 1)) ∧
          ∀ ξ ∈ Set.Ico (0 : ℝ) 1,
            (∀ w : Marks H C₀, (∀ p, w p ∈ Set.Icc 0 1) →
              (∀ s, risk O H C₀ w y ξ s ∈ Set.Icc 0 1) ∧
              Monotone (risk O H C₀ w y ξ) ∧
              (∀ s ≤ 0, risk O H C₀ w y ξ s = 0) ∧
              (∀ w' : Marks H C₀, w ≤ w' →
                (∀ s, risk O H C₀ w' y ξ s ≤ risk O H C₀ w y ξ s) ∧
                (∀ t, integratedRisk O H C₀ w' y ξ t ≤ integratedRisk O H C₀ w y ξ t)) ∧
              (∀ s, 0 ≤ riskDrop O H C₀ w 0 y ξ s ∧
                riskDrop O H C₀ w 0 y ξ s = incrementEnergy O H 0
                  ((window P H y ξ).filter fun i => s < positionScore P H C₀ w y i)
                  (revealedIndices P H C₀ w y ξ s) y) ∧
              (∑ s ∈ scoreLevels P H C₀ w y ξ, riskDrop O H C₀ w 0 y ξ s) ≤ 1 ∧
              (∀ t, risk O H C₀ w y ξ t =
                ∑ s ∈ (scoreLevels P H C₀ w y ξ).filter (· < t),
                  riskDrop O H C₀ w 0 y ξ s) ∧
              (∀ t, integratedRisk O H C₀ w y ξ t =
                ∑ s ∈ scoreLevels P H C₀ w y ξ,
                  riskDrop O H C₀ w 0 y ξ s * max (t - s) 0) ∧
              (∀ p : pool H C₀,
                let a : ℕ+ := ⟨p.val.val, p.val.property.pos⟩
                (∀ s, risk O H C₀ w (P.D a y) ξ s ≤ risk O H C₀ w y ξ (s - w p)) ∧
                ∀ t, integratedRisk O H C₀ w (P.D a y) ξ t ≤
                  integratedRisk O H C₀ w y ξ (t - w p))) ∧
            ∀ (p : pool H C₀) (t : ℝ),
              (∀ w : Marks H C₀,
                Continuous (fun x : ℝ => integratedRisk O H C₀ (Function.update w p x) y ξ t)) ∧
              let h := fun w => integratedRisk O H C₀ w y ξ t
              let d := fun w => markCost O H C₀ w p y ξ
              let μ := marksLaw H C₀ D₀
              let μ' := RiskDataSpec.upperMarksLawValue H C₀ D₀ p
              Integrable h μ ∧ Integrable h μ' ∧ Integrable d μ ∧
              0 ≤ (∫ w, h w ∂μ) - (∫ w, h w ∂μ') ∧
              (∫ w, h w ∂μ) - (∫ w, h w ∂μ') ≤
                (markProbability H D₀)⁻¹ * ∫ w, d w ∂μ

end ComplexShiftLimits.Companion.RiskComparisonsSpec
