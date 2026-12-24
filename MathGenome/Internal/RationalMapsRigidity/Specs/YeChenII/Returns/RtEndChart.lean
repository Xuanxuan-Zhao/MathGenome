import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open Set Filter
open scoped Topology

noncomputable section

namespace YeChenII.RtEndChartSpec

/-- Height directed toward the chosen end. The Boolean is true for the upper
end and false for the lower end. -/
def height (upper : Bool) (z : ℂ) : ℝ := if upper then z.im else -z.im

/-- A horizontally invariant strip in directed height. With no second cap
the directed height is unbounded above. -/
def strip (upper : Bool) (a : ℝ) (b : Option ℝ) : Set ℂ :=
  {z | a < height upper z ∧ ∀ t ∈ b, height upper z < t}

def scale (upper : Bool) : ℂ :=
  if upper then 2 * (Real.pi : ℂ) * Complex.I else -(2 * (Real.pi : ℂ) * Complex.I)

/-- Exponential coordinate on the cylinder with positive horizontal period one. -/
def chart (upper : Bool) (z : ℂ) : ℂ := Complex.exp (scale upper * z)

def radius (a : ℝ) : ℝ := Real.exp (-(2 * Real.pi) * a)

/-- The target annulus, or the punctured disk when the second cap is absent. -/
def chartDomain (a : ℝ) (b : Option ℝ) : Set ℂ :=
  {w | (b.map radius).getD 0 < ‖w‖ ∧ ‖w‖ < radius a}

def UnitPeriodicOn (U : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ z ∈ U, f (z + 1) = f z

def stripExponential_type : Prop :=
  ∀ (upper : Bool) (a : ℝ) (b : Option ℝ),
    MapsTo (chart upper) (strip upper a b) (chartDomain a b) ∧
    SurjOn (chart upper) (strip upper a b) (chartDomain a b) ∧
    IsOpenMap (fun z : strip upper a b => chart upper z) ∧
    (∀ z, HasStrictDerivAt (chart upper) (chart upper z * scale upper) z ∧
      chart upper z * scale upper ≠ 0) ∧
    ∀ z w, chart upper z = chart upper w ↔ ∃ j : ℤ, w = z + (j : ℂ)

def periodicStripDescent_type : Prop :=
  ∀ (upper : Bool) (a : ℝ) (b : Option ℝ) (f : ℂ → ℂ),
    DifferentiableOn ℂ f (strip upper a b) →
    UnitPeriodicOn (strip upper a b) f →
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (chartDomain a b) ∧
      EqOn (g ∘ chart upper) f (strip upper a b) ∧
      ∀ g' : ℂ → ℂ, EqOn (g' ∘ chart upper) f (strip upper a b) →
        EqOn g' g (chartDomain a b)

def periodicEndRemovable_type : Prop :=
  ∀ (upper : Bool) (a : ℝ) (f : ℂ → ℂ),
    DifferentiableOn ℂ f (strip upper a none) →
    UnitPeriodicOn (strip upper a none) f →
    (∃ M : ℝ, ∀ z ∈ strip upper a none, ‖f z‖ ≤ M) →
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 (radius a)) ∧
      EqOn (g ∘ chart upper) f (strip upper a none) ∧
      Tendsto f (comap (height upper) atTop) (𝓝 (g 0)) ∧
      ∀ n : ℕ, 0 < n →
        Tendsto (iteratedDeriv n f) (comap (height upper) atTop) (𝓝 0)

end YeChenII.RtEndChartSpec
