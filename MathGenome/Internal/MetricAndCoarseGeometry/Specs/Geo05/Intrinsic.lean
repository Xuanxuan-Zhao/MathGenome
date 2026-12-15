import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Curves

/-! Definitions for the intrinsic distance and midpoint criteria of C01.02. -/

open scoped ENNReal

namespace Specs.Geo05.Intrinsic

universe u

def IntrinsicDistType := ∀ {X : Type u} [MetricSpace X], X → X → ℝ≥0∞

noncomputable def intrinsicDistValue : IntrinsicDistType.{u} :=
  fun x y => sInf {l | ∃ (a b : ℝ) (γ : ℝ → _),
    Curves.isCurveValue γ a b ∧ γ a = x ∧ γ b = y ∧ Curves.lengthValue γ a b = l}

def LengthSpaceType := ∀ (X : Type u) [MetricSpace X], Prop

def lengthSpaceValue : LengthSpaceType.{u} :=
  fun X _ => ∀ x y : X, intrinsicDistValue x y = edist x y

def FiniteDistanceComponentType := ∀ {X : Type u} [MetricSpace X], X → Set X

def finiteDistanceComponentValue : FiniteDistanceComponentType.{u} :=
  fun o => {x | intrinsicDistValue o x < ⊤}

def IsMidpointType := ∀ {X : Type u} [MetricSpace X], X → X → X → ℝ → Prop

def isMidpointValue : IsMidpointType.{u} :=
  fun x y m ε => 0 ≤ ε ∧ dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε

def HasApproximateMidpointsType := ∀ (X : Type u) [MetricSpace X], Prop

def hasApproximateMidpointsValue : HasApproximateMidpointsType.{u} :=
  fun X _ => ∀ (x y : X) (ε : ℝ), 0 < ε → ∃ m : X, isMidpointValue x y m ε

def HasExactMidpointsType := ∀ (X : Type u) [MetricSpace X], Prop

def hasExactMidpointsValue : HasExactMidpointsType.{u} :=
  fun X _ => ∀ x y : X, ∃ m : X, isMidpointValue x y m 0

end Specs.Geo05.Intrinsic
