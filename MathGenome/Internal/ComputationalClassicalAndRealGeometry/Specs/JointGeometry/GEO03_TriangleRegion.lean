import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.PlaneTurningData
import Mathlib.Analysis.Convex.Topology

noncomputable section
open Set
open P202Specs.PlanarRegionTopology
open P202Specs.PlaneTurning (ArcPresentation)

namespace JointGeometry.Triangle

/-- The standard oriented area form on the Euclidean plane. -/
def det (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

/-- The affine extension of the side from vertex i to its cyclic successor. -/
def side (v : Fin 3 → Plane) (i : Fin 3) (t : ℝ) : Plane :=
  v i + t • (v (finRotate 3 i) - v i)

namespace Expected

/-- A positively ordered triangle supplies the geometric region input for
Gauss–Bonnet in the planar charts of GEO03-C05-03 and GEO03-C05-08. -/
def triangleRegion : Prop :=
  ∀ v : Fin 3 → Plane, 0 < det (v 1 - v 0) (v 2 - v 0) →
    ∃ (R : PlanarRegion) (hR : R.boundaryCount = 1),
      R.domain = interior (convexHull ℝ (range v)) ∧
      R.carrier = convexHull ℝ (range v) ∧
      IsInducedBoundaryOrientation R (fun _ => 1) ∧
      ∃ (A : ArcPresentation (R.curve ⟨0, by omega⟩)) (hA : A.count = 3),
        (∀ j, A.time j = (j.val : ℝ) / 3) ∧
        ∀ i, A.arc i = side v (i.cast hA)

end Expected
end JointGeometry.Triangle
