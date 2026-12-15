import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLowerAngles

open Set
open scoped Topology

namespace Geo05.AngleSumSpec

open GermSpec

universe u

/-- The three cyclic pairwise germ angles satisfy the four-point bound at the basepoint. -/
def angleSumType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ} {U : Set X},
    U ∈ 𝓝 p → ComparisonSpec.cbbOn k U →
    ∀ g h j : GeodesicGerm p,
      germAngle k g h + germAngle k h j + germAngle k j g ≤ 2 * Real.pi

/-- Additivity at two positive arclengths on the two legs witnesses a minimizing
segment through the basepoint. The angle of the two germs is then straight. -/
def angleEqPiOfDistAddType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ}
    (a b : GermRepresentative p) {r s : ℝ},
    r ∈ Ioc 0 a.length → s ∈ Ioc 0 b.length →
    dist (a.point r) (b.point s) = r + s →
    germAngle k a.toGerm b.toGerm = Real.pi

/-- The two representatives agree initially with the negative and positive
portions of one minimizing geodesic parametrized through the basepoint. -/
def angleEqPiOfOppositeType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ}
    (a b : GermRepresentative p) {r s : ℝ}
    (hr : r ∈ Ioc 0 a.length) (hs : s ∈ Ioc 0 b.length)
    (σ : Icc (-r) s → X), Isometry σ →
    (∀ t (ht : t ∈ Icc 0 r),
      a.point t = σ ⟨-t, neg_le_neg ht.2, (neg_nonpos.mpr ht.1).trans hs.1.le⟩) →
    (∀ t (ht : t ∈ Icc 0 s),
      b.point t = σ ⟨t, (neg_nonpos.mpr hr.1.le).trans ht.1, ht.2⟩) →
    germAngle k a.toGerm b.toGerm = Real.pi

end Geo05.AngleSumSpec
