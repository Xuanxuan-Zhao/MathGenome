import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Smooth
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homotopy.Equiv

open scoped Manifold ContDiff

namespace IndexGeometry.TOP08.Geometry

/-- The unit sphere with Mathlib's stereographic atlas. -/
abbrev StandardSphere (n : ℕ) :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- TOP-08, Definition 5.1. The equivalence is unpointed. -/
def IsHomotopySphere (n : ℕ) (M : Space) : Prop :=
  M.dim = n ∧ ClosedSpace M ∧
    Nonempty (ContinuousMap.HomotopyEquiv M (StandardSphere n))

/-- The atlas of M is the smooth structure being tested. Any diffeomorphism
to the standard sphere rules out exoticity, regardless of the homeomorphism. -/
def IsExoticSphere (n : ℕ) (M : Space) : Prop :=
  Nonempty (Homeomorph M (StandardSphere n)) ∧
    ¬ Nonempty (Diffeomorph M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (StandardSphere n) ∞)

end IndexGeometry.TOP08.Geometry

namespace Specs.IndexGeometry.TOP08

abbrev StandardSphereType := ℕ → Type
abbrev SpherePredicateType := ℕ → _root_.IndexGeometry.TOP08.Geometry.Space → Prop

end Specs.IndexGeometry.TOP08
