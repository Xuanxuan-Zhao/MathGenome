import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KConeMetric

set_option autoImplicit false

open Filter
open scoped Topology

namespace Geo05.TangentSpec

open ConeSpec DirectionSpec GermSpec

universe u

/-- The cone admits a complete metric realizing its prescribed distance. -/
def completeMetricType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ},
    SegmentSpec.Geodesic X → ∀ (hCBB : ComparisonSpec.locallyCBB k X) (p : X),
    ∃ (h : AngleMetricExists k p) (m : MetricSpace (TangentCone hCBB h)),
      @CompleteSpace _ m.toUniformSpace ∧
        ∀ x y, @dist _ m.toDist x y = coneDist x y

/-- The cone cosine law, including pairs at radius zero. -/
def distFromPairSqType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ} {p : X}
    (hCBB : ComparisonSpec.locallyCBB k X) (h : AngleMetricExists k p)
    (r s : Set.Ici (0 : ℝ)) (ξ η : SpaceOfDirections h),
    coneDist (fromPair hCBB h r ξ) (fromPair hCBB h s η) ^ 2 =
      r.val ^ 2 + s.val ^ 2 - 2 * r.val * s.val * Real.cos (dist ξ η)

/-- Without germs the only point of the tangent cone is its vertex. -/
def eqVertexOfNoGermsType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ} {p : X}
    (hCBB : ComparisonSpec.locallyCBB k X) (h : AngleMetricExists k p),
    IsEmpty (GeodesicGerm p) → ∀ x : TangentCone hCBB h, x = .vertex

/-- At any nonnegative radii the cone distance is the right rescaling limit
of the distance between the two unit-speed representatives. -/
def tendstoRescaledDistanceType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ} {p : X}
    (hCBB : ComparisonSpec.locallyCBB k X) (h : AngleMetricExists k p)
    (a b : GermRepresentative p) (r s : Set.Ici (0 : ℝ)),
    Tendsto (fun t : ℝ => t⁻¹ * dist (a.point (t * r.val)) (b.point (t * s.val)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (coneDist (fromPair hCBB h r (toDirection h a.toGerm))
        (fromPair hCBB h s (toDirection h b.toGerm))))

end Geo05.TangentSpec
