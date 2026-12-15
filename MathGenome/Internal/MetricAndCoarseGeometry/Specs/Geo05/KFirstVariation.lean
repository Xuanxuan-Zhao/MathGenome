import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLowerAngles

open Filter Set
open scoped Topology

namespace Geo05.FirstVariationSpec

open GermSpec HingeMonoSpec

universe u

/-- The distance quotient converges to minus the cosine of the angle limit
obtained by holding the second endpoint fixed. -/
def FirstVariationConclusion {X : Type u} [MetricSpace X] {p : X}
    (a b : GermRepresentative p) : Prop :=
  ∃ η : ℝ,
    Tendsto (fun s => hingeComparisonAngle 0 a b (s, b.length))
      (𝓝[>] (0 : ℝ)) (𝓝 η) ∧
    Tendsto (fun s => (dist b.endpoint (a.point s) - dist b.endpoint p) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (-Real.cos η)) ∧
    -Real.cos η ≤ -Real.cos (germAngle 0 a.toGerm b.toGerm)

/-- Local first variation uses an initial portion of the varying leg and
the entire segment to the fixed endpoint in the common comparison domain. -/
def firstVariationOnType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {U : Set X},
    ComparisonSpec.cbbOn 0 U →
    ∀ (a b : GermRepresentative p) {s : ℝ},
      staysThrough U a s → staysThrough U b b.length → FirstVariationConclusion a b

/-- Global first variation for any two nonconstant unit-speed segments
with a common initial point. -/
def firstVariationOfCBBType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X},
    ComparisonSpec.cbb 0 X →
    ∀ (a b : GermRepresentative p), FirstVariationConclusion a b

end Geo05.FirstVariationSpec
