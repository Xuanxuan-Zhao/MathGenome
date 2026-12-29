import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval

/-! AN-20, §2.2. The metric definitions precede any choice of a law on paths. -/
noncomputable section
open scoped unitInterval
universe u
namespace A056.Transport

/-- The constant-speed identity, including the zero-speed case. -/
def IsGeo {X : Type u} [MetricSpace X] (γ : C(I, X)) : Prop :=
  ∀ s t : I, dist (γ s) (γ t) = |(s : ℝ) - (t : ℝ)| * dist (γ 0) (γ 1)

/-- Geodesics with the induced uniform metric on continuous paths. -/
abbrev Geo (X : Type u) [MetricSpace X] := {γ : C(I, X) // IsGeo γ}

/-- Evaluation at time t. -/
def Geo.eval {X : Type u} [MetricSpace X] (t : I) (γ : Geo X) : X := γ.val t

/-- Ordered departure and arrival points. -/
def Geo.endpoints {X : Type u} [MetricSpace X] (γ : Geo X) : X × X :=
  (Geo.eval 0 γ, Geo.eval 1 γ)

def IsGeodesicSpace (X : Type u) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : Geo X, Geo.endpoints γ = (x, y)

end A056.Transport

namespace Specs.A056.OTPaths
open _root_.A056.Transport

def predicateType := ∀ {X : Type u} [MetricSpace X], C(I, X) → Prop
def geoType := ∀ (X : Type u) [MetricSpace X], Type u
def evalType := ∀ {X : Type u} [MetricSpace X], I → Geo X → X
def endpointsType := ∀ {X : Type u} [MetricSpace X], Geo X → X × X
def spaceType := ∀ (X : Type u) [MetricSpace X], Prop

def constantPath : Prop :=
  ∀ {X : Type u} [MetricSpace X] (x : X), IsGeo (ContinuousMap.const I x)

def uniformDistance : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ η : Geo X),
    dist γ η = ⨆ t : I, dist (Geo.eval t γ) (Geo.eval t η)

end Specs.A056.OTPaths

