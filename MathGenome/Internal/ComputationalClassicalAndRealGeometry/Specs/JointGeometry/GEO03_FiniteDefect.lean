import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_KleinTriangle
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_LorentzDistance

/-! The finite-vertex case of GEO03-C05-08, with unit curvature normalization. -/
set_option autoImplicit false

namespace JointGeometry.FiniteDefectSpecs

open SmoothManifolds.AtlasData P202.MetricData P202.ModelPolarData
open SpaceFormSpecs KleinTriangleSpecs

/-- The area of a triangle whose three Klein vertices are finite is finite and equals
its angular defect. The metric is the induced Lorentz metric in the spatial
projection smooth structure on the unit upper sheet. -/
def finiteDefectType : Prop :=
  ∀ {S : SmoothManifold 2 .euclidean (Hyperboloid 2)}
    (g : RiemannianMetric S) (hg : IsInducedHyperboloidMetric g),
    HasProjectionChart S →
    ∀ T : Triangle, (∀ i, T.vertex i ∈ openDisk) →
      area g hg T < ⊤ ∧ (area g hg T).toReal = Real.pi - ∑ i : Fin 3, angle T i

end JointGeometry.FiniteDefectSpecs
