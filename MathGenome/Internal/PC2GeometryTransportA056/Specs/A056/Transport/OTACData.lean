import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace A056.Transport

universe u
variable {Z : Type u} [MetricSpace Z]

/-- Curves are represented by extensions to real time. Only increments
inside the closed interval are tested. Controls are Lebesgue Lᵖ representatives. -/
def IsACControl (p : ℝ≥0∞) (f : ℝ → Z) (a b : ℝ) (g : ℝ → ℝ) : Prop :=
  MemLp g p (volume.restrict (Ioo a b)) ∧
  (∀ᵐ r ∂volume.restrict (Ioo a b), 0 ≤ g r) ∧
  ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
    dist (f s) (f t) ≤ ∫ r in s..t, g r

/-- Absolute continuity on a compact interval via an integrable control. -/
def AC (f : ℝ → Z) (a b : ℝ) : Prop :=
  ∃ g, IsACControl 1 f a b g

/-- Absolute continuity with a square-integrable control. -/
def AC2 (f : ℝ → Z) (a b : ℝ) : Prop :=
  ∃ g, IsACControl 2 f a b g

/-- Local absolute continuity on a time domain, for example (0,∞). -/
def LocallyAC (f : ℝ → Z) (D : Set ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → Icc a b ⊆ D → AC f a b

/-- Two-sided metric derivative at an interior time of the given domain. -/
def HasMetricSpeed (f : ℝ → Z) (D : Set ℝ) (t v : ℝ) : Prop :=
  t ∈ interior D ∧
    Tendsto (fun h : ℝ => dist (f (t + h)) (f t) / |h|) (𝓝[≠] 0) (𝓝 v)

/-- Zero at boundary points and whenever there is no finite limit. -/
noncomputable def metricSpeed (f : ℝ → Z) (D : Set ℝ) (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ v, HasMetricSpeed f D t v then h.choose else 0

namespace Expected

def controlType := ∀ {Z : Type u} [MetricSpace Z], ℝ≥0∞ → (ℝ → Z) → ℝ → ℝ → (ℝ → ℝ) → Prop
def acType := ∀ {Z : Type u} [MetricSpace Z], (ℝ → Z) → ℝ → ℝ → Prop
def localType := ∀ {Z : Type u} [MetricSpace Z], (ℝ → Z) → Set ℝ → Prop
def hasSpeedType := ∀ {Z : Type u} [MetricSpace Z], (ℝ → Z) → Set ℝ → ℝ → ℝ → Prop
def speedType := ∀ {Z : Type u} [MetricSpace Z], (ℝ → Z) → Set ℝ → ℝ → ℝ

end Expected
end A056.Transport

