import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.VerticalIntegral
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch08.Residue
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

open MeasureTheory Complex

namespace Specs.JointExpansions.AN16

/-- The regular representative is holomorphic on a neighborhood of the strip
minus the finite exceptional set. The shift also works for isolated
singularities more general than poles. -/
def rectangleShift : Prop :=
  ∀ (a b : ℝ) (Ω : Set ℂ) (P : Finset ℂ) (F : ℂ → ℂ),
    a < b → IsOpen Ω → (∀ z : ℂ, z.re ∈ Set.Icc a b → z ∈ Ω) →
    (∀ z ∈ P, z.re ∈ Set.Ioo a b) →
    (∀ z ∈ Ω, z ∉ P → DifferentiableAt ℂ F z) →
    (∃ C δ T : ℝ, 0 < δ ∧ ∀ z : ℂ, z.re ∈ Set.Icc a b → T ≤ |z.im| →
      ‖F z‖ ≤ C * (1 + |z.im|) ^ (-1 - δ)) →
    ∀ h : ℂ → ℂ, ((∃ t : ℝ, 0 < t ∧ h = fun z => exp (z * t)) ∨
      (∃ x : ℝ, 0 < x ∧ h = fun z => (x : ℂ) ^ (-z))) →
    let H := fun z => h z * F z
    Integrable (fun y : ℝ => H (a + I * y)) ∧
    Integrable (fun y : ℝ => H (b + I * y)) ∧
    verticalIntegral b H = verticalIntegral a H +
      ∑ z ∈ P, D12Complex.Residue.residue H z

end Specs.JointExpansions.AN16
