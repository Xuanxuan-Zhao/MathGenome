import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Mild
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C06_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.DualGraph

noncomputable section
open ExpandedFA.Semigroups
open scoped NNReal

namespace FourVolumeAnalysis.AN09

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- Variation of constants for the generator of T. -/
def duhamel (T : C0Semigroup 𝕜 X) (x : X) (f : ℝ → X) (t : ℝ) : X :=
  InhomogeneousEvolutionSpec.solution T x f t

/-- A continuous realization of the Duhamel formula on [0,b]. -/
def IsMildSolution (T : C0Semigroup 𝕜 X) (b : ℝ≥0) (x : X) (f u : ℝ → X) : Prop :=
  MildSpec.IsMildSolution T b x f u

/-- The integrated equation tested on the domain of the Banach adjoint. -/
def IsWeakSolution (T : C0Semigroup 𝕜 X) (b : ℝ≥0) (x : X) (f u : ℝ → X) : Prop :=
  MildSpec.IsWeakSolution T b x f u

/-- A C¹ solution with values in the generator domain and pointwise forcing. -/
def IsClassicalSolution (T : C0Semigroup 𝕜 X) (b : ℝ≥0) (x : X) (f u : ℝ → X) : Prop :=
  MildSpec.IsClassicalSolution T b x f u

end FourVolumeAnalysis.AN09
