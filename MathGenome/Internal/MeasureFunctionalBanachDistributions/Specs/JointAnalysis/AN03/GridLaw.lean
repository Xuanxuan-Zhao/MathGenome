import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.UniformGrid
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.UnitVolume
import Mathlib.Dynamics.Ergodic.MeasurePreserving

open MeasureTheory MeasurableSpace JointAnalysis.Loeb JointAnalysis.Loeb.Grid
open scoped unitInterval
namespace Specs.JointAnalysis.AN03.GridLaw

def gridLaw : Prop :=
  ∀ {U : Ultrafilter ℕ} (N : StarNat U), InfiniteSize N →
    ∀ M : InternalMass U (H N), M.family = subFamily (H N) →
    (∀ A ∈ realize M.family, evalFun M.map A = hfSum A (weight N)) →
    ∀ ν : @Measure (realize (H N)) (generateFrom M.algebra),
    (∀ E ∈ M.algebra, ν E = M.cost E) →
    ∀ f : realize (H N) → I, (∀ j, (f j : ℝ) = T N j) →
    @MeasurePreserving _ UnitVolume.CompletedValue
      (eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)) _
      f ν.completion UnitVolume.lebesgueVolumeValue

end Specs.JointAnalysis.AN03.GridLaw
