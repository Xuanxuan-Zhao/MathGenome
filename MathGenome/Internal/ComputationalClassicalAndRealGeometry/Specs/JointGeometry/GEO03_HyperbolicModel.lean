import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SpaceForms
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ConstantCurvaturePolar

/-! The intrinsic unit hyperboloid in GEO-03, Chapter 5. -/
set_option autoImplicit false

namespace JointGeometry.HyperbolicModelSpecs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.GeodesicData
open P202.CurvatureData P202.ConstantCurvaturePolarData
open P202.HopfRinowData P202.CompletenessData
open P202.HyperboloidData (Ambient ambientDifferential graphPoint)
open SpaceFormSpecs

/-- The upper sheet has the induced metric in the spatial projection atlas.
Complete unit-speed geodesics are characterized by their ambient positions
and velocities, and every Lorentz-unit tangent initial direction is realized. -/
def model_existsType : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∃ S : SmoothManifold n .euclidean (Hyperboloid n),
      (∃ c ∈ S.smoothStructure.val,
        c.source = Set.univ ∧ c.target = Set.univ ∧
        (∀ p, (c p).val = p.val.1) ∧
        (∀ x, (c.symm x).val = graphPoint 1 x.val)) ∧
      ∃ (g : RiemannianMetric S) (C : Connection (tangentBundle S)),
        IsInducedHyperboloidMetric g ∧ IsLeviCivita g C ∧
        (∀ p, Function.Injective (ambientDifferential S p) ∧
          Set.range (ambientDifferential S p) = hyperboloidTangentPlane p) ∧
        (∀ (p : Hyperboloid n) (v : Ambient n),
          v ∈ hyperboloidTangentPlane p → v ≠ 0 → 0 < lorentz v v) ∧
        (∃ R : CurvatureTensor S, RepresentsCurvature C R ∧ ConstantSectional g R (-1) ∧
          ∀ p v w z, R.val p v w z =
            (-1 : ℝ) • (pairing g p w z • v - pairing g p v z • w)) ∧
        GeodesicallyComplete S C ∧ LengthMetricComplete g ∧
        (∀ (p : Hyperboloid n) (e : Ambient n),
          lorentz p.val e = 0 → lorentz e e = 1 →
          ∃ q : ℝ → Phase S,
            IsCompleteUnitSpeedGeodesic g C q ∧
            (q 0).1 = p ∧ ambientDifferential S (q 0).1 (q 0).2 = e ∧
            ∀ t : ℝ,
              (q t).1.val = Real.cosh t • p.val + Real.sinh t • e ∧
              ambientDifferential S (q t).1 (q t).2 =
                Real.sinh t • p.val + Real.cosh t • e) ∧
        (∀ q : ℝ → Phase S, IsCompleteUnitSpeedGeodesic g C q →
          let p := (q 0).1
          let e := ambientDifferential S p (q 0).2
          lorentz p.val e = 0 ∧ lorentz e e = 1 ∧
            ∀ t : ℝ,
              (q t).1.val = Real.cosh t • p.val + Real.sinh t • e ∧
              ambientDifferential S (q t).1 (q t).2 =
                Real.sinh t • p.val + Real.cosh t • e)

end JointGeometry.HyperbolicModelSpecs
