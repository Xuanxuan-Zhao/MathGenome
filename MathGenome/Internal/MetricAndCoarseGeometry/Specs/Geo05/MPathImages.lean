import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPaths
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Geodesic paths and dynamical plans under isometric embeddings. -/

open MeasureTheory unitInterval
open Geo05.Specs.MPaths

namespace Geo05.Specs.MPathImages

universe u v

section Paths

variable {X : Type u} {Z : Type v} [MetricSpace X] [MetricSpace Z]

set_option linter.checkUnivs false in
def mapPathType :=
  ∀ {X : Type u} {Z : Type v} [MetricSpace X] [MetricSpace Z] {i : X → Z},
    Isometry i → geodesicPathValue X → geodesicPathValue Z

def mapPathValue {i : X → Z} (hi : Isometry i)
    (γ : geodesicPathValue X) : geodesicPathValue Z :=
  ⟨(⟨i, hi.continuous⟩ : C(X, Z)).comp γ.val, fun s t => by
    change dist (i (γ.val s)) (i (γ.val t)) =
      dist s t * dist (i (γ.val 0)) (i (γ.val 1))
    rw [hi.dist_eq, hi.dist_eq, γ.property]⟩

def mapPathIsometry : Prop :=
  ∀ {X : Type u} {Z : Type v} [MetricSpace X] [MetricSpace Z] {i : X → Z}
    (hi : Isometry i), Isometry (mapPathValue hi)

def evalMapPath : Prop :=
  ∀ {X : Type u} {Z : Type v} [MetricSpace X] [MetricSpace Z] {i : X → Z}
    (hi : Isometry i) (t : I) (γ : geodesicPathValue X),
    evalValue t (mapPathValue hi γ) = i (evalValue t γ)

def endpointsMapPath : Prop :=
  ∀ {X : Type u} {Z : Type v} [MetricSpace X] [MetricSpace Z] {i : X → Z}
    (hi : Isometry i) (γ : geodesicPathValue X),
    endpointsValue (mapPathValue hi γ) = Prod.map i i (endpointsValue γ)

set_option linter.checkUnivs false in
def imageDistanceType :=
  ∀ {X : Type u} {Z : Type v} [MetricSpace Z], (X → Z) → geodesicPathValue Z → ℝ

noncomputable def imageDistanceValue (i : X → Z) (γ : geodesicPathValue Z) : ℝ :=
  ⨆ t : I, Metric.infDist (evalValue t γ) (Set.range i)

def imageDistanceContinuous : Prop :=
  ∀ {X : Type u} {Z : Type v} [MetricSpace Z] (i : X → Z),
    Continuous (imageDistanceValue i)

def rangeMapPath : Prop :=
  ∀ {X : Type u} {Z : Type v} [MetricSpace X] [MetricSpace Z]
    [CompactSpace X] [Nonempty X] {i : X → Z} (hi : Isometry i),
    Set.range (mapPathValue hi) = {γ | imageDistanceValue i γ = 0}

end Paths

section Laws

def timeMarginalMap : Prop :=
  ∀ {X : Type u} {Z : Type v} [MetricSpace X] [MetricSpace Z]
    [MeasurableSpace X] [MeasurableSpace Z] [BorelSpace X] [BorelSpace Z]
    {i : X → Z} (hi : Isometry i) (t : I) (plan : dynamicalPlanValue X),
    timeMarginalValue t (plan.map (mapPathValue hi)) = (timeMarginalValue t plan).map i

def endpointLawMap : Prop :=
  ∀ {X : Type u} {Z : Type v} [MetricSpace X] [MetricSpace Z]
    [MeasurableSpace X] [MeasurableSpace Z] [BorelSpace X] [BorelSpace Z]
    {i : X → Z} (hi : Isometry i) (plan : dynamicalPlanValue X),
    endpointLawValue (plan.map (mapPathValue hi)) = (endpointLawValue plan).map (Prod.map i i)

def planPullback : Prop :=
  ∀ {X : Type u} {Z : Type v} [MetricSpace X] [MetricSpace Z]
    [CompactSpace X] [Nonempty X] {i : X → Z} (hi : Isometry i) (plan : dynamicalPlanValue Z),
    plan.toMeasure {γ | imageDistanceValue i γ = 0}ᶜ = 0 ↔
      ∃! π : dynamicalPlanValue X, π.map (mapPathValue hi) = plan

def optimalityMap : Prop :=
  ∀ {X : Type u} {Z : Type v} [MetricSpace X] [MetricSpace Z]
    [MeasurableSpace X] [MeasurableSpace Z] [BorelSpace X] [BorelSpace Z]
    [CompactSpace X] [CompactSpace Z]
    {i : X → Z} (hi : Isometry i) (μ₀ μ₁ : ProbabilityMeasure X) (plan : dynamicalPlanValue X),
    isOptimalDynamicalPlanValue (μ₀.map i) (μ₁.map i) (plan.map (mapPathValue hi)) ↔
      isOptimalDynamicalPlanValue μ₀ μ₁ plan

end Laws

end Geo05.Specs.MPathImages
