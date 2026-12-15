import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KHingeMono

open Set
open scoped Topology

namespace Geo05.LowerAngleSpec

open GermSpec HingeMonoSpec Specs.Geo05.KModels

universe u

/-- Shortening either or both positive legs of an admissible hinge in the
comparison domain can only increase the comparison angle. -/
def shortenOnType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ} {U : Set X},
    ComparisonSpec.cbbOn k U →
    ∀ (a b : GermRepresentative p) {s t s' t' : ℝ},
      staysThrough U a s → staysThrough U b t →
      angleDefinedValue k s t (dist (a.point s) (b.point t)) →
      0 < s' → s' ≤ s → 0 < t' → t' ≤ t →
      angleDefinedValue k s' t' (dist (a.point s') (b.point t')) ∧
      hingeComparisonAngle k a b (s, t) ≤ hingeComparisonAngle k a b (s', t')

/-- The angle is the joint limit and dominates every admissible comparison
angle on the two legs within the comparison domain. -/
def jointLimitOnType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ} {U : Set X},
    ComparisonSpec.cbbOn k U →
    ∀ (a b : GermRepresentative p) {s t : ℝ},
      staysThrough U a s → staysThrough U b t →
      angleDefinedValue k s t (dist (a.point s) (b.point t)) →
      let θ := germAngle k a.toGerm b.toGerm
      HasHingeAngle k a b θ ∧ θ ∈ Icc 0 Real.pi ∧
      θ = sSup (hingeComparisonAngle k a b '' (Ioc 0 s ×ˢ Ioc 0 t)) ∧
      hingeComparisonAngle k a b (s, t) ≤ θ

/-- Only positive initial portions of the representatives need to stay in the
comparison domain. In particular their full lengths need no perimeter bound. -/
def jointLimitWithinType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ} {U : Set X},
    ComparisonSpec.cbbOn k U →
    ∀ (a b : GermRepresentative p),
      (∃ s, staysThrough U a s) → (∃ t, staysThrough U b t) →
      let θ := germAngle k a.toGerm b.toGerm
      HasHingeAngle k a b θ ∧ HasGermAngle k a.toGerm b.toGerm θ ∧ θ ∈ Icc 0 Real.pi

/-- Global comparison gives the joint limit for every pair of
representatives, and it bounds each of their admissible hinge angles. -/
def jointLimitOfCBBType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ},
    ComparisonSpec.cbb k X →
    ∀ (a b : GermRepresentative p),
      let θ := germAngle k a.toGerm b.toGerm
      HasHingeAngle k a b θ ∧ θ ∈ Icc 0 Real.pi ∧
      ∀ {s t : ℝ}, s ∈ Ioc 0 a.length → t ∈ Ioc 0 b.length →
        angleDefinedValue k s t (dist (a.point s) (b.point t)) →
        hingeComparisonAngle k a b (s, t) ≤ θ

/-- A single lower comparison neighborhood of the basepoint gives the joint
limit for all geodesic germs there. -/
def jointLimitOfCBBOnNhdsType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ} {U : Set X},
    U ∈ 𝓝 p → ComparisonSpec.cbbOn k U →
    ∀ g h : GeodesicGerm p,
      let θ := germAngle k g h
      HasGermAngle k g h θ ∧ θ ∈ Icc 0 Real.pi

/-- Local lower comparison suffices at every basepoint. -/
def jointLimitOfLocallyCBBType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ},
    ComparisonSpec.locallyCBB k X →
    ∀ (p : X) (g h : GeodesicGerm p),
      let θ := germAngle k g h
      HasGermAngle k g h θ ∧ θ ∈ Icc 0 Real.pi

end Geo05.LowerAngleSpec
