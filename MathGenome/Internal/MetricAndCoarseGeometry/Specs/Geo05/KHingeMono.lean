import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KGerms
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSideLower

/-! Shortening hinges and taking angle limits in a lower comparison subset. -/

open Filter Set
open scoped Topology

namespace Geo05.HingeMonoSpec

open GermSpec Specs.Geo05.KModels

universe u

variable {X : Type u} [MetricSpace X] {p : X}

/-- The positive arclength is in the domain and the initial segment stays in the subset. -/
def staysThrough (U : Set X) (a : GermRepresentative p) (s : ℝ) : Prop :=
  s ∈ Ioc 0 a.length ∧ ∀ r ∈ Icc 0 s, a.point r ∈ U

def staysThroughType :=
  ∀ {X : Type u} [MetricSpace X] {p : X}, Set X → GermRepresentative p → ℝ → Prop

def shortenType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ} {U : Set X},
    SideLowerSpec.lowerSideComparisonOn k U →
    ∀ (a b : GermRepresentative p) {s t s' t' : ℝ},
      staysThrough U a s → staysThrough U b t →
      angleDefinedValue k s t (dist (a.point s) (b.point t)) →
      0 < s' → s' ≤ s → 0 < t' → t' ≤ t →
      angleDefinedValue k s' t' (dist (a.point s') (b.point t')) ∧
      hingeComparisonAngle k a b (s, t) ≤ hingeComparisonAngle k a b (s', t')

/-- An admissible pair can be used as the upper corner of the rectangle
whose angle supremum equals the joint limit. -/
def jointLimitOnType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ} {U : Set X},
    SideLowerSpec.lowerSideComparisonOn k U →
    ∀ (a b : GermRepresentative p) {s t : ℝ},
      staysThrough U a s → staysThrough U b t →
      angleDefinedValue k s t (dist (a.point s) (b.point t)) →
      let θ := germAngle k a.toGerm b.toGerm
      HasHingeAngle k a b θ ∧ θ ∈ Icc 0 Real.pi ∧
      θ = sSup (hingeComparisonAngle k a b '' (Ioc 0 s ×ˢ Ioc 0 t)) ∧
      hingeComparisonAngle k a b (s, t) ≤ θ

def jointLimitType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ} {U : Set X},
    SideLowerSpec.lowerSideComparisonOn k U →
    ∀ (a b : GermRepresentative p),
      (∃ s, staysThrough U a s) → (∃ t, staysThrough U b t) →
      HasHingeAngle k a b (germAngle k a.toGerm b.toGerm) ∧
      HasGermAngle k a.toGerm b.toGerm (germAngle k a.toGerm b.toGerm)

def oneLegLimitsType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ} {U : Set X},
    SideLowerSpec.lowerSideComparisonOn k U →
    ∀ (a b : GermRepresentative p) {s t : ℝ},
      staysThrough U a s → staysThrough U b t →
      angleDefinedValue k s t (dist (a.point s) (b.point t)) →
      let f := fun r => hingeComparisonAngle k a b (r, t)
      let g := fun r => hingeComparisonAngle k a b (s, r)
      let θ := germAngle k a.toGerm b.toGerm
      (Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (sSup (f '' Ioc 0 s))) ∧ sSup (f '' Ioc 0 s) ≤ θ) ∧
      (Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (sSup (g '' Ioc 0 t))) ∧ sSup (g '' Ioc 0 t) ≤ θ)

end Geo05.HingeMonoSpec
