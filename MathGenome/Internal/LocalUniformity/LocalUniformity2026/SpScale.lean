import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpScale

namespace LocalUniformity.SpScale

noncomputable def L : ℝ → ℝ := SpScaleSpec.L

noncomputable def tStar : ℝ → ℝ := SpScaleSpec.tStar

noncomputable def N : ℝ → ℝ → ℝ := SpScaleSpec.N

noncomputable def S : ℝ → ℝ → ℝ := SpScaleSpec.S

def HasFixedLogPowerSize : SpScaleSpec.scalePredicateType := SpScaleSpec.HasFixedLogPowerSize

def IsLogarithmicScale : SpScaleSpec.scalePredicateType := SpScaleSpec.IsLogarithmicScale

noncomputable def spectralEnvelope : ℝ → ℝ → ℝ := SpScaleSpec.spectralEnvelope

def IsSpectralBound : SpScaleSpec.scalePredicateType := SpScaleSpec.IsSpectralBound

def IsSmall : SpScaleSpec.scalePredicateType := SpScaleSpec.IsSmall

def IsSubpowerBound : SpScaleSpec.scalePredicateType := SpScaleSpec.IsSubpowerBound

def StructuralParametersAdmissible : ℕ → ℕ → ℝ → Prop :=
  SpScaleSpec.StructuralParametersAdmissible

def a0 : ℕ → ℕ := SpScaleSpec.a0

def A1 : ℕ → ℕ := SpScaleSpec.A1

def K0 : ℕ → ℕ := SpScaleSpec.K0

def IsGraphExponent : ℕ → ℝ → ℝ → Prop := SpScaleSpec.IsGraphExponent

noncomputable def gramError : ℝ → ℝ → ℝ → ℝ := SpScaleSpec.gramError

def GramRequirement : SpScaleSpec.gramRequirementType := SpScaleSpec.GramRequirement

end LocalUniformity.SpScale
