import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp
import Mathlib.Analysis.Analytic.Order
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

noncomputable section

open Function Set Metric

namespace Specs.YeChenExp.PeriodicRoots

open Exp

abbrev periodicEquation_type := ℂ → ℕ → ℂ → ℂ

def periodicEquation : periodicEquation_type := fun c n z => (f c)^[n] z - z

abbrev periodicRootMoment_type := (ℂ → ℂ → ℂ) → ℕ → ℂ → ℝ → ℂ → ℂ

def periodicRootMoment : periodicRootMoment_type := fun w n a r c =>
  (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    circleIntegral (fun z => w c z * (deriv (periodicEquation c n) z / periodicEquation c n z)) a r

/-- The roots in the open disk, each repeated according to its analytic order. -/
def CountsRoots (c : ℂ) (n : ℕ) (a : ℂ) (r : ℝ) (s : Multiset ℂ) : Prop :=
  ∀ z : ℂ, (z ∈ ball a r → s.count z =
    analyticOrderNatAt (periodicEquation c n) z) ∧ (z ∉ ball a r → s.count z = 0)

def periodicRootMoments_type : Prop :=
  ∀ (c₀ a : ℂ) (r : ℝ) (n : ℕ), c₀ ≠ 0 → 0 < r → 0 < n →
    (∀ z ∈ sphere a r, periodicEquation c₀ n z ≠ 0) →
    ∃ (ε : ℝ) (s : ℂ → Multiset ℂ), 0 < ε ∧ ball c₀ ε ⊆ ({0} : Set ℂ)ᶜ ∧
      (∀ c ∈ ball c₀ ε, (∀ z ∈ sphere a r, periodicEquation c n z ≠ 0) ∧
        CountsRoots c n a r (s c) ∧ (s c).card = (s c₀).card) ∧
      (∀ w : ℂ → ℂ → ℂ, Differentiable ℂ (fun p : ℂ × ℂ => w p.1 p.2) →
        DifferentiableOn ℂ (periodicRootMoment w n a r) (ball c₀ ε) ∧
        ∀ c ∈ ball c₀ ε, periodicRootMoment w n a r c = ((s c).map (w c)).sum) ∧
      (∀ k : ℕ,
        DifferentiableOn ℂ (fun c => ((s c).map (multiplier c n)).esymm k) (ball c₀ ε) ∧
        DifferentiableOn ℂ (periodicRootMoment (fun c z => multiplier c n z ^ k) n a r)
          (ball c₀ ε) ∧
        ∀ c ∈ ball c₀ ε,
          periodicRootMoment (fun c z => multiplier c n z ^ k) n a r c =
            (((s c).map (multiplier c n)).map (· ^ k)).sum)

/-- Continuation through a simple root. The branch is the first root moment
and is the unique enclosed root at every parameter of the neighborhood. -/
def simplePeriodicRoot_type : Prop :=
  ∀ (c₀ z₀ : ℂ) (n : ℕ), c₀ ≠ 0 → 0 < n →
    periodicEquation c₀ n z₀ = 0 → multiplier c₀ n z₀ ≠ 1 →
    ∃ (ε r : ℝ), 0 < ε ∧ 0 < r ∧ ball c₀ ε ⊆ ({0} : Set ℂ)ᶜ ∧
      let g := periodicRootMoment (fun _ z => z) n z₀ r
      g c₀ = z₀ ∧ DifferentiableOn ℂ g (ball c₀ ε) ∧
      ∀ c ∈ ball c₀ ε, (∀ z ∈ sphere z₀ r, periodicEquation c n z ≠ 0) ∧
        g c ∈ ball z₀ r ∧ periodicEquation c n (g c) = 0 ∧ multiplier c n (g c) ≠ 1 ∧
        ∀ z ∈ ball z₀ r, periodicEquation c n z = 0 → z = g c

end Specs.YeChenExp.PeriodicRoots
