import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LowerShape

set_option autoImplicit false

open scoped ENNReal Topology
open Filter Set
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.CurvatureData
  P202.LeviCivitaData
open P202.CutTimeData (UnitDirection)
open Specs.Geo0701.ModelFunctions

namespace Geo0701Specs.LowerDensity

universe u

/-- An upper bound on radial sectional curvature gives lower comparison of
the polar density strictly before cut and before the model's first zero. -/
def density_lower_boundType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M}
    {g : RiemannianMetric S} {C : Connection (tangentBundle S)}
    {R : CurvatureTensor S} {F : CurveFamily (Phase S)},
    IsLeviCivita g C → RepresentsCurvature C R → IsMaximalFamily S C F →
    2 ≤ n → ∀ (p : M) (v : UnitDirection g p) {k t : ℝ},
    t ∈ comparisonIntervalValue k →
    ENNReal.ofReal t < RadialData.cutTime g F p v →
    (let q := F.curve ⟨p, v.val⟩
     ∀ a ∈ Icc 0 t, ∀ X : TangentSpace S (q a).1,
       pairing g (q a).1 X (q a).2 = 0 →
       ∀ hX : LinearIndependent ℝ ![X, (q a).2],
         sectionalCurvature g R (q a).1 X (q a).2 hX ≤ k) →
    let j := RadialData.radialDensity g F p v
    let modelDensity := fun a => sValue k a ^ (n - 1)
    let ratio := fun a => j a / modelDensity a
    MonotoneOn ratio (Ioc 0 t) ∧
      Tendsto ratio (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      modelDensity t ≤ j t

end Geo0701Specs.LowerDensity
