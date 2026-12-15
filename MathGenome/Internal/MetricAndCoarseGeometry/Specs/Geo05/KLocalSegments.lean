import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval

/-! Constant-speed local geodesics in the endpoint construction of C04.05. -/

open unitInterval

namespace Geo05.LocalSegmentSpec

universe u

variable {X : Type u} [MetricSpace X]

/-- The same nonnegative speed works near every parameter. The balls are in
the unit interval, so at either endpoint they give relative neighborhoods. -/
def IsLocalGeodesicWithSpeed (c : C(I, X)) (v : ℝ) : Prop :=
  0 ≤ v ∧
    ∀ t : I, ∃ ε > 0, ∀ s r : I, dist s t < ε → dist r t < ε →
      dist (c s) (c r) = v * |(s : ℝ) - (r : ℝ)|

def IsLocalGeodesic (c : C(I, X)) : Prop :=
  ∃ v : ℝ, IsLocalGeodesicWithSpeed c v

/-- Based local geodesics inherit the uniform metric of continuous maps. -/
abbrev LocalGeodesic (o : X) :=
  {c : C(I, X) // c 0 = o ∧ IsLocalGeodesic c}

noncomputable abbrev LocalGeodesic.metric (o : X) : MetricSpace (LocalGeodesic o) :=
  inferInstance

def LocalGeodesic.constant (o : X) : LocalGeodesic o :=
  ⟨ContinuousMap.const I o, rfl, ⟨0, le_rfl, fun _ =>
    ⟨1, zero_lt_one, by intros; simp⟩⟩⟩

def LocalGeodesic.endpoint {o : X} (c : LocalGeodesic o) : X :=
  c.val 1

def IsLocalGeodesicWithSpeedType :=
  ∀ {X : Type u} [MetricSpace X], C(I, X) → ℝ → Prop

def IsLocalGeodesicType :=
  ∀ {X : Type u} [MetricSpace X], C(I, X) → Prop

def LocalGeodesicType :=
  ∀ {X : Type u} [MetricSpace X], X → Type u

def LocalGeodesic_metricType :=
  ∀ {X : Type u} [MetricSpace X], (o : X) → MetricSpace (LocalGeodesic o)

def LocalGeodesic_constantType :=
  ∀ {X : Type u} [MetricSpace X], (o : X) → LocalGeodesic o

def LocalGeodesic_endpointType :=
  ∀ {X : Type u} [MetricSpace X] {o : X}, LocalGeodesic o → X

def localGeodesic_dist_le_iff : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} (c d : LocalGeodesic o) (a : ℝ),
    dist c d ≤ a ↔ ∀ t : I, dist (c.val t) (d.val t) ≤ a

end Geo05.LocalSegmentSpec
