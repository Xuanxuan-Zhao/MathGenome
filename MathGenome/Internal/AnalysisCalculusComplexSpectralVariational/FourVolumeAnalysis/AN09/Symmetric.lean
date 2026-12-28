import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Symmetric

noncomputable section
open ExpandedFA.Unbounded
namespace FourVolumeAnalysis.AN09

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Dense domain and graph inclusion in the adjoint. -/
def symmetric (S : Operator ℂ H H) : Prop := SymmetricSpec.symmetric S

/-- Dense domain and equality with the adjoint on the exact domain. -/
def selfAdjoint (S : Operator ℂ H H) : Prop := SymmetricSpec.selfAdjoint S

/-- Dense domain, closability and self-adjointness of the closure. -/
def essentiallySelfAdjoint (S : Operator ℂ H H) : Prop :=
  SymmetricSpec.essentiallySelfAdjoint S

/-- K₊ is the i-eigenspace of the adjoint. -/
def deficiencyPlus (S : Operator ℂ H H) : Submodule ℂ H := SymmetricSpec.deficiencyPlus S

/-- K₋ is the (-i)-eigenspace of the adjoint. -/
def deficiencyMinus (S : Operator ℂ H H) : Submodule ℂ H := SymmetricSpec.deficiencyMinus S

/-- Closed, densely defined, with N* N = N N* as partial operators. -/
def normal (N : Operator ℂ H H) : Prop := SymmetricSpec.normal N

end FourVolumeAnalysis.AN09
