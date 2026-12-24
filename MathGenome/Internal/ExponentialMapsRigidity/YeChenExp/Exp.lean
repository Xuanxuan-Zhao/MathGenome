import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section

open Filter Function
open scoped ENNReal

namespace YeChenExp

/-- The parameter space of the exponential family. -/
abbrev Parameter := {c : ℂ // c ≠ 0}

/-- The exponential map on the dynamical plane. -/
def f (c z : ℂ) : ℂ := c * Complex.exp z

/-- The orbit of the omitted value, starting at time zero. -/
def a (c : ℂ) (j : ℕ) : ℂ := (f c)^[j] 0

/-- The derivative at zero of the time-`j` iterate. -/
def D (c : ℂ) (j : ℕ) : ℂ := deriv ((f c)^[j]) 0

/-- The smallest orbit modulus at positive times through `n`, with infinity at zero. -/
def b (c : ℂ) (n : ℕ) : ℝ≥0∞ :=
  (Finset.Icc 1 n).inf fun j => ENNReal.ofReal ‖a c j‖

/-- Recurrence of the omitted value. -/
def Recurs (c : ℂ) : Prop := Tendsto (b c) atTop (nhds 0)

/-- A periodic point with a specified positive return time. -/
def PeriodicPoint (c : ℂ) (p : ℕ) (z : ℂ) : Prop :=
  0 < p ∧ (f c)^[p] z = z

def multiplier (c : ℂ) (p : ℕ) (z : ℂ) : ℂ := deriv ((f c)^[p]) z

def Repelling (c : ℂ) (p : ℕ) (z : ℂ) : Prop :=
  PeriodicPoint c p z ∧ 1 < ‖multiplier c p z‖

def Attracting (c : ℂ) (p : ℕ) (z : ℂ) : Prop :=
  PeriodicPoint c p z ∧ ‖multiplier c p z‖ < 1

def Hyperbolic (c : Parameter) : Prop :=
  ∃ (p : ℕ) (z : ℂ), Attracting c p z

/-- The finite orbit of a periodic point with return time `p`. -/
def cycle (c : ℂ) (p : ℕ) (z : ℂ) : Set ℂ :=
  Set.range fun j : Fin p => (f c)^[j.val] z

/-- The orbit of `x` tends in distance to the cycle through `z`. -/
def AttractedToCycle (c : ℂ) (p : ℕ) (z x : ℂ) : Prop :=
  PeriodicPoint c p z ∧
    Tendsto (fun n : ℕ => Metric.infDist ((f c)^[n] x) (cycle c p z)) atTop (nhds 0)

end YeChenExp
