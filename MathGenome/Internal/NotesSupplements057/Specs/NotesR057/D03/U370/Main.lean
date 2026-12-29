import MathGenome.Internal.SingleVariableAnalysis.Specs.SingleVariableAnalysis.Ch19.Representation

/-! R057-D03-370. The finite-change principles use the full unit 294 specifications. -/
noncomputable section
namespace Specs.NotesR057.D03.U370
open Specs.SingleVariableAnalysis.Ch08.Integral
open Specs.SingleVariableAnalysis.Ch19.PeriodicSetup
open Specs.SingleVariableAnalysis.Ch19.Representation
open scoped Classical Real

def integrabilityChangePrinciple : Prop := finiteChangesIntegrable
def complexChangePrinciple : Prop := coefficientsFiniteChanges
def realChangePrinciple : Prop := realCoefficientsFiniteChanges

abbrev realType := ℝ → ℝ → ℝ
abbrev complexType := ℝ → ℝ → ℂ

def spikeValue : realType := fun c x =>
  if ∃ k : ℤ, x = c + (k : ℝ) * (2 * π) then 1 else 0

def complexSpikeValue : complexType := fun c x => (spikeValue c x : ℂ)

def spikeExample : Prop := ∀ c : ℝ,
  periodicRealValue (spikeValue c) ∧ periodicComplexValue (complexSpikeValue c) ∧
  spikeValue c c = 1 ∧ complexSpikeValue c c = 1 ∧
  spikeValue c ≠ 0 ∧ complexSpikeValue c ≠ 0 ∧
  ¬ Continuous (spikeValue c) ∧ ¬ Continuous (complexSpikeValue c) ∧
  (∀ a b : ℝ, a ≤ b →
    {x | x ∈ Set.Icc a b ∧ spikeValue c x ≠ 0}.Finite ∧
    {x | x ∈ Set.Icc a b ∧ complexSpikeValue c x ≠ 0}.Finite ∧
    realIntegrableValue (spikeValue c) a b ∧ complexIntegrableValue (complexSpikeValue c) a b) ∧
  ∃ (hi : realIntegrableValue (spikeValue c) (-π) π)
    (hw : ComplexWeights (complexSpikeValue c))
    (ha : CosineWeights (spikeValue c)) (hb : SineWeights (spikeValue c)),
    (∀ n : ℤ, coefficientValue (complexSpikeValue c) n (hw n) = 0) ∧
    aZeroValue (spikeValue c) hi = 0 ∧
    ∀ n : ℕ+, cosineCoefficientValue (spikeValue c) n (ha n) = 0 ∧
      sineCoefficientValue (spikeValue c) n (hb n) = 0

end Specs.NotesR057.D03.U370
