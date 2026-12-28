import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Unbounded.SymmetryAndDeficiencies

noncomputable section
open ExpandedFA.Unbounded
namespace FourVolumeAnalysis.AN09.SymmetricSpec

def predicateType :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    Operator ℂ H H → Prop

def spaceType :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    Operator ℂ H H → Submodule ℂ H

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def symmetric (S : Operator ℂ H H) : Prop :=
  SymmetryAndDeficienciesSpec.symmetricValue S

def selfAdjoint (S : Operator ℂ H H) : Prop :=
  SymmetryAndDeficienciesSpec.selfAdjointValue S

def essentiallySelfAdjoint (S : Operator ℂ H H) : Prop :=
  SymmetryAndDeficienciesSpec.essentiallySelfAdjointValue S

/-- The D16 shift acts by z • x - S* x on D(S*), with the same kernel as S* - z. -/
def deficiencyPlus (S : Operator ℂ H H) : Submodule ℂ H :=
  SymmetryAndDeficienciesSpec.deficiencyPlusValue S

def deficiencyMinus (S : Operator ℂ H H) : Submodule ℂ H :=
  SymmetryAndDeficienciesSpec.deficiencyMinusValue S

/-- AN09 includes closedness in normality. D16 normalValue includes density
and equality of the two partial maps, hence equality of product domains. -/
def normal (N : Operator ℂ H H) : Prop :=
  N.IsClosed ∧ SymmetryAndDeficienciesSpec.normalValue N

end FourVolumeAnalysis.AN09.SymmetricSpec
