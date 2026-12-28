import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_01
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Semigroups.EulerAndTrotterProducts

open ExpandedFA.Semigroups C0SemigroupSpec EulerTrotterSpec

namespace FourVolumeAnalysis.AN09.ProductSpec
universe u v

/-- Both inverse laws and membership of every output in the generator domain. -/
def positiveStep : Prop := EulerInverseExpected.{u,v}

/-- At zero the implicit step and all its powers act on the entire space. -/
def zeroStep : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (T : C0Semigroup 𝕜 X),
    implicitStep (generatorValue T) 0 = ContinuousLinearMap.id 𝕜 X ∧
    ∀ (n : ℕ) (x : X), (implicitStep (generatorValue T) 0 ^ n) x = x

/-- Strong convergence on each [0,b], uniformly in time for each vector. -/
def euler : Prop := EulerFormulaExpected.{u,v}

/-- The partial sum must be closable and its closure must generate TC. -/
def trotter : Prop := TrotterFormulaExpected.{u,v}

end FourVolumeAnalysis.AN09.ProductSpec
