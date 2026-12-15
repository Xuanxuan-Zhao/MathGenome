import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KAngleSum

set_option autoImplicit false

open Set
open scoped Topology

namespace Geo05.SupplementSpec

open GermSpec

universe u

/-- Distance additivity on the two initial legs witnesses a minimizing
geodesic through the basepoint. -/
def supplementaryOfDistAddType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ} {U : Set X},
    U ∈ 𝓝 p → ComparisonSpec.cbbOn k U →
    ∀ (a b : GermRepresentative p) {r s : ℝ},
      r ∈ Ioc 0 a.length → s ∈ Ioc 0 b.length →
      dist (a.point r) (b.point s) = r + s →
      germAngle k a.toGerm b.toGerm = Real.pi ∧
        ∀ g : GeodesicGerm p,
          germAngle k a.toGerm g + germAngle k b.toGerm g = Real.pi

/-- At a point with lower comparison, the two portions of an isometrically
parametrized segment through the point make supplementary angles with any
third germ. -/
def supplementaryOfOppositeType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ} {U : Set X},
    U ∈ 𝓝 p → ComparisonSpec.cbbOn k U →
    ∀ (a b : GermRepresentative p) {r s : ℝ}
      (hr : r ∈ Ioc 0 a.length) (hs : s ∈ Ioc 0 b.length)
      (σ : Icc (-r) s → X), Isometry σ →
      (∀ t (ht : t ∈ Icc 0 r),
        a.point t = σ ⟨-t, neg_le_neg ht.2, (neg_nonpos.mpr ht.1).trans hs.1.le⟩) →
      (∀ t (ht : t ∈ Icc 0 s),
        b.point t = σ ⟨t, (neg_nonpos.mpr hr.1.le).trans ht.1, ht.2⟩) →
      germAngle k a.toGerm b.toGerm = Real.pi ∧
        ∀ g : GeodesicGerm p,
          germAngle k a.toGerm g + germAngle k b.toGerm g = Real.pi

/-- Local lower comparison supplies the identity at every basepoint. -/
def supplementaryOfLocallyCBBType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ},
    ComparisonSpec.locallyCBB k X →
    ∀ (p : X) (a b : GermRepresentative p) {r s : ℝ}
      (hr : r ∈ Ioc 0 a.length) (hs : s ∈ Ioc 0 b.length)
      (σ : Icc (-r) s → X), Isometry σ →
      (∀ t (ht : t ∈ Icc 0 r),
        a.point t = σ ⟨-t, neg_le_neg ht.2, (neg_nonpos.mpr ht.1).trans hs.1.le⟩) →
      (∀ t (ht : t ∈ Icc 0 s),
        b.point t = σ ⟨t, (neg_nonpos.mpr hr.1.le).trans ht.1, ht.2⟩) →
      germAngle k a.toGerm b.toGerm = Real.pi ∧
        ∀ g : GeodesicGerm p,
          germAngle k a.toGerm g + germAngle k b.toGerm g = Real.pi

end Geo05.SupplementSpec
