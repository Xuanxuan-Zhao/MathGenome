import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MHorizontal
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

noncomputable section
open scoped Classical

open Function MeasureTheory Set
open scoped ContDiff ENNReal

namespace Specs.YeChenExp.MHorizontalLift

open Base (Jac planeArea)
open MHorizontal (HorizontalChart)

def depth_ne_zero_type : Prop :=
  ∀ {c : Exp.Parameter} {x : ℂ} (a : HorizontalChart c x), a.B ≠ 0

def recover_source_type : Prop :=
  ∀ {c : Exp.Parameter} {N : ℝ} {x y : ℂ}
    (a : HorizontalChart c x) (b : HorizontalChart c y),
    1 < N → ENNReal.ofReal (Real.log N) < a.S → ENNReal.ofReal (Real.log N) < b.S →
    a.k = b.k → a.h = b.h → a.P (-(N : ℂ)) = b.P (-(N : ℂ)) → x = y

/-- A fixed stretch on a completed-Lebesgue-measurable set. The chosen
charts themselves need no measurability or continuity in the mark. -/
structure StretchData (c : Exp.Parameter) (N : ℝ) where
  one_lt : 1 < N
  A : Set ℂ
  measurable_A : NullMeasurableSet A planeArea
  chart : ∀ x : A, HorizontalChart c x
  radius : ∀ x : A, ENNReal.ofReal (Real.log N) < (chart x).S
  countable_labels : (range fun x : A => ((chart x).k, (chart x).h)).Countable
  measurable_fiber : ∀ l : ℕ × ℝ,
    NullMeasurableSet {x : ℂ | ∃ hx : x ∈ A, ((chart ⟨x, hx⟩).k, (chart ⟨x, hx⟩).h) = l}
      planeArea

abbrev StretchData_type := Exp.Parameter → ℝ → Type
abbrev StretchData_value : StretchData_type := StretchData

abbrev endpoint_type := ∀ {c : Exp.Parameter} {N : ℝ}, StretchData c N → ℂ → ℂ

def endpoint : endpoint_type := fun {c N} d x =>
  if hx : x ∈ d.A then (d.chart ⟨x, hx⟩).P (-(N : ℂ)) else 0

abbrev stretchJacobian_type := ∀ {c : Exp.Parameter} {N : ℝ}, StretchData c N → ℂ → ℝ

def stretchJacobian : stretchJacobian_type := fun {c N} d x =>
  if hx : x ∈ d.A then
    N * ‖deriv (d.chart ⟨x, hx⟩).P (-(N : ℂ)) / deriv (d.chart ⟨x, hx⟩).P (-1)‖ ^ 2
  else 0

def measurable_partition_type : Prop :=
  ∀ {c : Exp.Parameter} {N : ℝ} (d : StretchData c N),
    ∃ (s U : ℕ → Set ℂ) (F : ℕ → ℂ → ℂ),
      d.A = ⋃ i, s i ∧ Pairwise (Disjoint on s) ∧
      ∀ i, NullMeasurableSet (s i) planeArea ∧ IsOpen (U i) ∧ s i ⊆ U i ∧
        ContDiffOn ℝ ∞ (F i) (U i) ∧ InjOn (F i) (U i) ∧
        EqOn (endpoint d) (F i) (s i) ∧
        EqOn (stretchJacobian d) (Jac (F i)) (s i)

def area_bound_type : Prop :=
  ∀ {c : Exp.Parameter} {N : ℝ} (d : StretchData c N) (D : Set ℂ) (K : ℕ),
    MeasurableSet D →
    (∀ y ∈ D, ({x ∈ d.A | endpoint d x = y} : Set ℂ).encard ≤ K) →
    (∫⁻ x in d.A, ENNReal.ofReal (stretchJacobian d x) *
        D.indicator (fun _ => (1 : ℝ≥0∞)) (endpoint d x) ∂planeArea) ≤
      (K : ℝ≥0∞) * planeArea D

end Specs.YeChenExp.MHorizontalLift
