import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Curves

/-! The arclength part of C01.01 for continuous rectifiable curves. -/

open Set
open Specs.Geo05.Curves (isCurveValue rectifiableValue arcLengthParamValue lengthValue)

namespace Specs.Geo05.ArcLength

universe u

/-- The accumulated length is a continuous nondecreasing surjection onto the length interval. -/
def Parameter : Prop :=
  ∀ {X : Type u} [MetricSpace X] {γ : ℝ → X} {a b : ℝ},
    isCurveValue γ a b → rectifiableValue γ a b →
    let s := arcLengthParamValue γ a
    ContinuousOn s (Icc a b) ∧ MonotoneOn s (Icc a b) ∧
      s '' Icc a b = Icc 0 (s b)

/-- The original curve factors through its accumulated length. The factor is
1-Lipschitz and has length `t-r` on every subinterval `[r,t]` of its domain. -/
def Reparametrization : Prop :=
  ∀ {X : Type u} [MetricSpace X] {γ : ℝ → X} {a b : ℝ},
    isCurveValue γ a b → rectifiableValue γ a b →
    let s := arcLengthParamValue γ a
    ∃ η : ℝ → X,
      EqOn γ (η ∘ s) (Icc a b) ∧
      LipschitzOnWith 1 η (Icc 0 (s b)) ∧
      ∀ {r t : ℝ}, 0 ≤ r → r ≤ t → t ≤ s b →
        lengthValue η r t = ENNReal.ofReal (t - r)

end Specs.Geo05.ArcLength
