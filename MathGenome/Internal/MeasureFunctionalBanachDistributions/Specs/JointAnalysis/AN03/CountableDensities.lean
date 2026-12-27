import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_12
import Mathlib.Analysis.Normed.Lp.lpSpace

namespace Specs.JointAnalysis.AN03.CountableDensities

def rnp_lp_one.{u,v,w} : Prop :=
  ∀ {J : Type w} [Countable J] {E : J → Type v}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    [∀ j, CompleteSpace (E j)],
    (∀ j, C03_12.RNPValue.{v,u} (E j)) → C03_12.RNPValue.{max w v,u} (lp E 1)

end Specs.JointAnalysis.AN03.CountableDensities
