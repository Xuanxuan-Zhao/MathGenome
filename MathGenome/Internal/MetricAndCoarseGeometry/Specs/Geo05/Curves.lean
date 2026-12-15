import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! Independent specifications for the curve data in C01.01. -/

open scoped ENNReal
open Set

namespace Specs.Geo05.Curves

universe u

def IsCurveType := ∀ {X : Type u} [MetricSpace X], (ℝ → X) → ℝ → ℝ → Prop

def isCurveValue : IsCurveType.{u} :=
  fun γ a b => a ≤ b ∧ ContinuousOn γ (Icc a b)

def LengthType := ∀ {X : Type u} [MetricSpace X], (ℝ → X) → ℝ → ℝ → ℝ≥0∞

noncomputable def lengthValue : LengthType.{u} :=
  fun γ a b => eVariationOn γ (Icc a b)

def RectifiableType := ∀ {X : Type u} [MetricSpace X], (ℝ → X) → ℝ → ℝ → Prop

def rectifiableValue : RectifiableType.{u} :=
  fun γ a b => eVariationOn γ (Icc a b) < ⊤

def ArcLengthParamType := ∀ {X : Type u} [MetricSpace X], (ℝ → X) → ℝ → ℝ → ℝ

noncomputable def arcLengthParamValue : ArcLengthParamType.{u} :=
  fun γ a t => (eVariationOn γ (Icc a t)).toReal

def IsCurveRestrict : Prop :=
  ∀ {X : Type u} [MetricSpace X] {γ : ℝ → X} {a b u v : ℝ},
    isCurveValue γ a b → a ≤ u → u ≤ v → v ≤ b → isCurveValue γ u v

def LengthCongr : Prop :=
  ∀ {X : Type u} [MetricSpace X] {γ η : ℝ → X} {a b : ℝ},
    EqOn γ η (Icc a b) → lengthValue γ a b = lengthValue η a b

def LengthSelf : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ : ℝ → X) (a : ℝ), lengthValue γ a a = 0

def ArcLengthParamOfReal : Prop :=
  ∀ {X : Type u} [MetricSpace X] {γ : ℝ → X} {a b t : ℝ},
    rectifiableValue γ a b → t ∈ Icc a b →
    ENNReal.ofReal (arcLengthParamValue γ a t) = lengthValue γ a t

end Specs.Geo05.Curves
