import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.HyperbolicHalfSpace

set_option autoImplicit false

namespace Specs.Geo0701.C0204

open P202.SpaceFormData P202.HyperboloidData P202.HalfSpaceData
  P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
  P202.GeodesicData P202.CompletenessData P202.HopfRinowData
  SmoothManifolds.AtlasData SmoothManifolds.TangentData

/-- C02.04. The horizontal dimension `m` is `n - 1`. The half-space
isometry has the same target metric as the hyperboloid conclusions. -/
def threeModelsType : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (a : ℝ), 0 < a →
    ∃ m : ℕ, m + 1 = n ∧
    ∃ (G : EuclideanModel (m + 1)) (A : EuclideanModel (m + 2))
      (B : SphericalModel (m + 1) a A),
      G.Conclusion ∧ B.Conclusion ∧
      (∀ p u, tangentNorm G.metric p u = 1 →
        ∃ q : ℝ → Phase G.manifold,
          IsMaximalThrough G.manifold G.connection ⟨p, u⟩
            D13Unified.OpenTimeInterval.whole q ∧
          ∀ t, (q t).1 = line p (G.coordinates p u) t ∧
            tangentNorm G.metric (q t).1 (q t).2 = 1) ∧
    ∃ S : SmoothManifold (m + 1) .euclidean (Hyperboloid (m + 1) a),
      (∃ c ∈ S.smoothStructure.val,
        c.source = Set.univ ∧ c.target = Set.univ ∧
        (∀ p, (c p).val = p.val.1) ∧
        (∀ x, (c.symm x).val = graphPoint a x.val)) ∧
    ∃ g : RiemannianMetric S,
      IsInduced g ∧
      (∀ p, Function.Injective (ambientDifferential S p) ∧
        Set.range (ambientDifferential S p) = tangentPlane p.val) ∧
      ConnectedSpace (Hyperboloid (m + 1) a) ∧
      SimplyConnectedSpace (Hyperboloid (m + 1) a) ∧
      LengthMetricComplete g ∧
    ∃ C : Connection (tangentBundle S),
      IsLeviCivita g C ∧ GeodesicallyComplete S C ∧
      (∃ T : CurvatureTensor S, RepresentsCurvature C T ∧
        ∀ p X Y h, sectionalCurvature g T p X Y h = -(a ^ 2)⁻¹) ∧
      (∀ (p : Hyperboloid (m + 1) a) (u : TangentSpace S p),
        tangentNorm g p u = 1 →
        ∃ q : ℝ → Phase S,
          q 0 = ⟨p, u⟩ ∧ IsGeodesicOn S C Set.univ q ∧
          (∀ r : ℝ → Phase S, r 0 = ⟨p, u⟩ → IsGeodesicOn S C Set.univ r → r = q) ∧
          ∀ t : ℝ,
            (q t).1.val = unitCurve a p.val (ambientDifferential S p u) t ∧
            ambientDifferential S (q t).1 (q t).2 =
              unitVelocity a p.val (ambientDifferential S p u) t ∧
            tangentNorm g (q t).1 (q t).2 = 1) ∧
    ∃ H : HalfSpaceModel m a,
    ∃ d : SmoothManifolds.MapData.Diffeomorph H.manifold.smoothStructure.val S.smoothStructure.val,
      (∀ q, (d.toEquiv q).val = toHyperboloid a q.val) ∧
      (∀ p, (d.toEquiv.symm p).val = fromHyperboloid a p.val) ∧
    ∃ L : (q : HalfSpace m) → TangentSpace H.manifold q →ₗ[ℝ] TangentSpace S (d.toEquiv q),
      (∀ q, SmoothManifolds.DifferentialData.IsDifferential H.manifold S d.toEquiv q (L q)) ∧
      IsMetricPreserving H.metric g d.toEquiv L

end Specs.Geo0701.C0204
