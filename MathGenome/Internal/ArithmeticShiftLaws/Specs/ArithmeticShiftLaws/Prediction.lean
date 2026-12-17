import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.KernelFields
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Residues

open MeasureTheory Set
open scoped ENNReal
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.PredictionSpecs

/-- A Haar residue draw and conditionally independent samples with laws
`k (Z + j)` at sites `j`. -/
def IsResidueSampling {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (p : ProbabilityMeasure Ω) (Z : Ω → ResidueSpecs.profiniteIntValue)
    (X : Ω → Path E) (k : ResidueSpecs.profiniteIntValue → ProbabilityMeasure E) : Prop :=
  MeasurePreserving Z (p : Measure Ω) ResidueSpecs.haarValue ∧ Measurable X ∧ Measurable k ∧
    RecoveryBridgeSpecs.RealizationProduct (p : Measure Ω)
      (fun ω j => ResidueSpecs.translateValue j (Z ω)) X
      (fun ω j => k (ResidueSpecs.translateValue j (Z ω)))

/-- The entropy rate of the observed law in bits, including infinite entropy. -/
def ResidueEntropy : Prop :=
  ∀ {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [StandardBorelSpace E]
    (p : ProbabilityMeasure Ω) (Z : Ω → ResidueSpecs.profiniteIntValue)
    (X : Ω → Path E) (k : ResidueSpecs.profiniteIntValue → ProbabilityMeasure E),
    IsResidueSampling p Z X k →
      processEntropy (p.map X) = ∫⁻ z, atomicEntropy (k z) ∂ResidueSpecs.haarValue

/-- The Haar integral of the largest singleton mass is the attained greatest
success probability over all measurable functions of the entire strict past. -/
def ResiduePrediction : Prop :=
  ∀ {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSingletonClass E] [Finite E]
    (p : ProbabilityMeasure Ω) (Z : Ω → ResidueSpecs.profiniteIntValue)
    (X : Ω → Path E) (k : ResidueSpecs.profiniteIntValue → ProbabilityMeasure E),
    IsResidueSampling p Z X k →
      IsGreatest
        {s : ℝ≥0∞ | ∃ g : ({j : ℤ // j < 0} → E) → E, Measurable g ∧
          s = (p : Measure Ω) {ω | g (fun j => X ω j) = X ω 0}}
        (∫⁻ z, ⨆ a : E, (k z : Measure E) {a} ∂ResidueSpecs.haarValue)

end ArithmeticShiftLaws.PredictionSpecs
