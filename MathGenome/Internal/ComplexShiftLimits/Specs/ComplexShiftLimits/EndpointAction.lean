import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexModel

namespace ComplexShiftLimits.EndpointActionSpec

open ComplexModelSpec
open PhaseModelSpec (PhaseModelData)

noncomputable section

/-- The change of endpoint on the phase data of a model, for a positive ratio. -/
def rescalePhaseData (c : ℝ) : PhaseModelData → PhaseModelData
  | .haar => .haar
  | .fixed r χ w t η => .fixed r χ w t (η * Circle.exp (t * Real.log c))
  | .moving r χ w d β ρ => .moving r χ w d ((c ^ (d : ℕ))⁻¹ * β) ρ

def rescaleModelData (c : ℝ) : ComplexModelData → ComplexModelData
  | .zero => .zero
  | .nonzero B a ℓ p => .nonzero B a ℓ (rescalePhaseData c p)

/-- The observed laws on the complex model list. -/
def ComplexModelLaws : Set (ShiftSpec.ProcessLaw ℂ) :=
  {μ | ∃ m, IsAdmissibleComplexModel m ∧ complexModelLaw m = μ}

/-- Apply the change of endpoint using a representative of the observed law.
The admissibility and representative-independence statements justify this
formula at every positive ratio. -/
def endpointAction (c : ℝ) (μ : ComplexModelLaws) : ComplexModelLaws := by
  classical
  let m := μ.property.choose
  exact if h : IsAdmissibleComplexModel (rescaleModelData c m) then
    ⟨complexModelLaw (rescaleModelData c m), ⟨rescaleModelData c m, h, rfl⟩⟩
  else μ

def rescaleModelAdmissibleStatement : Prop :=
  ∀ (c : ℝ), 0 < c → ∀ m, IsAdmissibleComplexModel m →
    IsAdmissibleComplexModel (rescaleModelData c m)

def rescaleModelsLawEqStatement : Prop :=
  ∀ (c : ℝ), 0 < c → ∀ m₁ m₂,
    IsAdmissibleComplexModel m₁ → IsAdmissibleComplexModel m₂ →
    complexModelLaw m₁ = complexModelLaw m₂ →
    complexModelLaw (rescaleModelData c m₁) = complexModelLaw (rescaleModelData c m₂)

def endpointActionModelStatement : Prop :=
  ∀ (c : ℝ), 0 < c → ∀ m (hm : IsAdmissibleComplexModel m),
    (endpointAction c ⟨complexModelLaw m, ⟨m, hm, rfl⟩⟩).val =
      complexModelLaw (rescaleModelData c m)

def endpointActionOneStatement : Prop :=
  ∀ μ : ComplexModelLaws, endpointAction 1 μ = μ

def endpointActionMulStatement : Prop :=
  ∀ (c v : ℝ), 0 < c → 0 < v → ∀ μ : ComplexModelLaws,
    endpointAction c (endpointAction v μ) = endpointAction (c * v) μ

abbrev rescalePhaseDataType := type_of% rescalePhaseData
abbrev rescaleModelDataType := type_of% rescaleModelData
abbrev ComplexModelLawsType := type_of% ComplexModelLaws
abbrev endpointActionType := type_of% endpointAction

end
end ComplexShiftLimits.EndpointActionSpec
