import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.CountingBridge
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch10.Mobius

open D12Complex D12Complex.Mobius
namespace FourVolumeAnalysis.Nevanlinna.Expected

def mobiusCounts : Prop :=
  ∀ (M : Coefficients), Regular M → ∀ F : Map, NonconstantMap F →
    NonconstantMap (mobiusMap M ∘ F) ∧
    ∀ a : RiemannSphere,
      (∀ z, multiplicity (mobiusMap M ∘ F) (mobiusMap M a) z = multiplicity F a z) ∧
      counting (mobiusMap M ∘ F) (mobiusMap M a) = counting F a ∧
      reducedCounting (mobiusMap M ∘ F) (mobiusMap M a) = reducedCounting F a

def mobiusToInfinity : Prop :=
  ∀ a : RiemannSphere, ∃ M : Coefficients, Regular M ∧ mobiusMap M a = sphereInfty

end FourVolumeAnalysis.Nevanlinna.Expected
