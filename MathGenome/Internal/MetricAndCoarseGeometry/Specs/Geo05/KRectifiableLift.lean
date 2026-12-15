import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Curves
import Mathlib.Topology.MetricSpace.Isometry

/-! The rectifiable path lifting argument in C04.05. -/

open Set

namespace Specs.Geo05.KRectifiableLift

universe u v

def BallLocalIsometryType :=
  ∀ {L : Type u} {X : Type v} [MetricSpace L] [MetricSpace X], (L → X) → Prop

/-- Around each point the map restricts to an isometric bijection between
open metric balls of the same positive radius. -/
def ballLocalIsometryValue : BallLocalIsometryType.{u, v} :=
  fun e => ∀ x, ∃ r > 0, Isometry ((Metric.ball x r).domRestrict e) ∧
    SurjOn e (Metric.ball x r) (Metric.ball (e x) r)

/-- On any interval where a continuous lift exists, its endpoint distance
is bounded by the length of the base restriction. -/
def LiftDistance : Prop :=
  ∀ {L : Type u} {X : Type v} [MetricSpace L] [MetricSpace X]
    {e : L → X}, ballLocalIsometryValue e →
    ∀ {γ : ℝ → X} {η : ℝ → L} {a b : ℝ},
      Curves.isCurveValue η a b → EqOn (e ∘ η) γ (Icc a b) →
      edist (η a) (η b) ≤ Curves.lengthValue γ a b

/-- Every continuous rectifiable path lifts through any given point above
its initial point. Two lifts with this initial point agree on the domain. -/
def RectifiableLift : Prop :=
  ∀ {L : Type u} {X : Type v} [MetricSpace L] [MetricSpace X] [CompleteSpace L]
    {e : L → X}, ballLocalIsometryValue e →
    ∀ {γ : ℝ → X} {a b : ℝ}, Curves.isCurveValue γ a b →
      Curves.rectifiableValue γ a b → ∀ x : L, e x = γ a →
      ∃ η : ℝ → L, ContinuousOn η (Icc a b) ∧ η a = x ∧
        EqOn (e ∘ η) γ (Icc a b) ∧
        ∀ ζ : ℝ → L, ContinuousOn ζ (Icc a b) → ζ a = x →
          EqOn (e ∘ ζ) γ (Icc a b) → EqOn ζ η (Icc a b)

end Specs.Geo05.KRectifiableLift
