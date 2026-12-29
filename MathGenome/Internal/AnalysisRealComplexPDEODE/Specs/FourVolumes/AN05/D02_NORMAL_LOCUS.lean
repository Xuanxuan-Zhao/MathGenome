import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.WeakFunctions

universe u
namespace FourVolumes.AN05.Expected

/-- Lemma 7.8. The nonnormal points form a closed analytic subset. -/
def normalLocus : Prop :=
  ∀ {X : TopCat.{u}} (A : ComplexSpace X), SpaceReduced A →
    IsClosed {x | ¬ NormalAt A x} ∧ SpaceAnalyticSubset A {x | ¬ NormalAt A x}

end FourVolumes.AN05.Expected
