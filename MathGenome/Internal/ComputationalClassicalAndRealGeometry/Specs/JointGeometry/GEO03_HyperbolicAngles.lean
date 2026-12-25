import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_LorentzDistance
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option autoImplicit false

noncomputable section

namespace JointGeometry.HyperbolicAngleSpecs

open SmoothManifolds.AtlasData
open P202.ConnectionData P202.LeviCivitaData P202.MetricData P202.ModelPolarData
open P202.HyperboloidData (Ambient)
open SpaceFormSpecs

/-- The determinant of the three ambient vertex vectors in spatial-spatial-time
coordinates. Its nonvanishing expresses noncollinearity in the projective model. -/
def vertexDet (p q r : Hyperboloid 2) : ℝ :=
  (!![p.val.1 0, p.val.1 1, p.val.2;
      q.val.1 0, q.val.1 1, q.val.2;
      r.val.1 0, r.val.1 1, r.val.2] : Matrix (Fin 3) (Fin 3) ℝ).det

/-- Project the endpoint to the tangent plane at the initial vertex. This is a
positive multiple of the outgoing unit tangent for distinct endpoints. -/
def sideTangent (p q : Hyperboloid 2) : Ambient 2 :=
  q.val + lorentz p.val q.val • p.val

/-- The interior angle at the first vertex, from the two outgoing tangents. -/
def vertexAngle (p q r : Hyperboloid 2) : ℝ :=
  let u := sideTangent p q
  let v := sideTangent p r
  Real.arccos (lorentz u v / (Real.sqrt (lorentz u u) * Real.sqrt (lorentz v v)))

/-- Inward unit spacelike normals to the sides opposite the ordered vertices.
Each adjacent pair has Lorentz pairing minus the cosine at the common vertex. -/
def inward_normalsType : Prop :=
  ∀ p q r : Hyperboloid 2, vertexDet p q r ≠ 0 →
    ∃ m : Module.Basis (Fin 3) ℝ (Ambient 2),
      (∀ i j, lorentz (m i) (![p.val, q.val, r.val] j) =
        if i = j then lorentz (m i) (![p.val, q.val, r.val] i) else 0) ∧
      (∀ i, 0 < lorentz (m i) (![p.val, q.val, r.val] i)) ∧
      (∀ i, lorentz (m i) (m i) = 1) ∧
      lorentz (m 1) (m 2) = -Real.cos (vertexAngle p q r) ∧
      lorentz (m 2) (m 0) = -Real.cos (vertexAngle q r p) ∧
      lorentz (m 0) (m 1) = -Real.cos (vertexAngle r p q)

/-- The angle cosine laws with side lengths from the induced metric. -/
def angle_cosine_lawsType : Prop :=
  ∀ {S : SmoothManifold 2 .euclidean (Hyperboloid 2)}
    {g : RiemannianMetric S} {C : Connection (tangentBundle S)},
    HasProjectionChart S → IsInducedHyperboloidMetric g → IsLeviCivita g C →
    ∀ p q r : Hyperboloid 2, vertexDet p q r ≠ 0 →
      let A := vertexAngle p q r
      let B := vertexAngle q r p
      let D := vertexAngle r p q
      Real.cos A = -Real.cos B * Real.cos D +
        Real.sin B * Real.sin D * Real.cosh (lengthDistance g q r) ∧
      Real.cos B = -Real.cos D * Real.cos A +
        Real.sin D * Real.sin A * Real.cosh (lengthDistance g r p) ∧
      Real.cos D = -Real.cos A * Real.cos B +
        Real.sin A * Real.sin B * Real.cosh (lengthDistance g p q)

end JointGeometry.HyperbolicAngleSpecs
