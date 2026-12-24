import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section

open scoped ENNReal
open Filter Function

namespace Specs.YeChenExp.Exp

abbrev Parameter_type := Type

/-- The parameter space of the exponential family, with its subtype topology. -/
abbrev Parameter : Parameter_type := {c : ℂ // c ≠ 0}

abbrev f_type := ℂ → ℂ → ℂ

/-- The exponential map on the dynamical plane. -/
def f : f_type := fun c z => c * Complex.exp z

abbrev a_type := ℂ → ℕ → ℂ

/-- The orbit of zero, with time zero included. -/
def a : a_type := fun c j => (f c)^[j] 0

abbrev D_type := ℂ → ℕ → ℂ

/-- The derivative at zero of the indicated plane iterate. -/
def D : D_type := fun c j => deriv ((f c)^[j]) 0

abbrev b_type := ℂ → ℕ → ℝ≥0∞

/-- The infimum of the moduli at times 1 through n. The empty infimum is infinity. -/
def b : b_type := fun c n =>
  (Finset.Icc 1 n).inf fun j => ENNReal.ofReal ‖a c j‖

abbrev Recurs_type := ℂ → Prop

/-- Recurrence of zero for the exponential orbit. -/
def Recurs : Recurs_type := fun c => Tendsto (b c) atTop (nhds 0)

abbrev PeriodicPoint_type := ℂ → ℕ → ℂ → Prop

/-- The time p is positive and fixes z, and need not be the least period. -/
def PeriodicPoint : PeriodicPoint_type := fun c p z =>
  0 < p ∧ (f c)^[p] z = z

abbrev multiplier_type := ℂ → ℕ → ℂ → ℂ

def multiplier : multiplier_type := fun c p z => deriv ((f c)^[p]) z

abbrev Repelling_type := ℂ → ℕ → ℂ → Prop

def Repelling : Repelling_type := fun c p z =>
  PeriodicPoint c p z ∧ 1 < ‖multiplier c p z‖

abbrev Attracting_type := ℂ → ℕ → ℂ → Prop

def Attracting : Attracting_type := fun c p z =>
  PeriodicPoint c p z ∧ ‖multiplier c p z‖ < 1

abbrev Hyperbolic_type := Parameter → Prop

def Hyperbolic : Hyperbolic_type := fun c =>
  ∃ (p : ℕ) (z : ℂ), Attracting c p z

abbrev cycle_type := ℂ → ℕ → ℂ → Set ℂ

/-- For a periodic point z of period p, the finite set of points on its orbit. -/
def cycle : cycle_type := fun c p z =>
  Set.range fun j : Fin p => (f c)^[j.val] z

abbrev AttractedToCycle_type := ℂ → ℕ → ℂ → ℂ → Prop

/-- The orbit of x tends in distance to the cycle through the periodic point z. -/
def AttractedToCycle : AttractedToCycle_type := fun c p z x =>
  PeriodicPoint c p z ∧
    Tendsto (fun n : ℕ => Metric.infDist ((f c)^[n] x) (cycle c p z)) atTop (nhds 0)

end Specs.YeChenExp.Exp
