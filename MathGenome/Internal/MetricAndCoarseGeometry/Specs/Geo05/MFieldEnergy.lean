import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPeriodic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Topology.Semicontinuity.Basic

namespace Geo05.MFieldEnergySpec

open MeasureTheory
open MTorusSpec (PlaneNorm dualNorm haar)
open MPeriodicSpec (TorusVectorL2 fieldEnergy)

def IntegrableSquaredDualNorm : Prop :=
  ∀ (F : PlaneNorm) (G : TorusVectorL2),
    Integrable (fun x => (dualNorm F (WithLp.ofLp (G x))) ^ 2) haar

def QuadraticBounds : Prop :=
  ∀ F : PlaneNorm, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ G : TorusVectorL2, c * ‖G‖ ^ 2 ≤ fieldEnergy F G ∧ fieldEnergy F G ≤ C * ‖G‖ ^ 2

def EnergyConvex : Prop :=
  ∀ F : PlaneNorm, ConvexOn ℝ Set.univ (fieldEnergy F)

def StrongContinuity : Prop :=
  ∀ F : PlaneNorm, Continuous (fieldEnergy F)

def WeakLowerSemicontinuity : Prop :=
  ∀ F : PlaneNorm,
    LowerSemicontinuous (fun G : WeakSpace ℝ TorusVectorL2 =>
      fieldEnergy F ((toWeakSpace ℝ TorusVectorL2).symm G))

end Geo05.MFieldEnergySpec
