import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ACMaximal

open Set
namespace FourVolumes.EQ02.D02_06.Spec
universe u

def maximalExtension : Prop :=
  ACMaximal.exists_extensionType.{u} ∧ ACMaximal.isOpen_intervalType.{u} ∧
    ACMaximal.escapeType.{u}

def uniqueExtension : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E},
    LocalCaratheodoryLipschitz U f → ACSolution U f I x →
    ∃ J y, MaximalACSolution U f J y ∧ ExtendsCurve I x J y ∧
      ∀ K z, MaximalACSolution U f K z → ExtendsCurve I x K z → SameCurve J y K z

end FourVolumes.EQ02.D02_06.Spec
