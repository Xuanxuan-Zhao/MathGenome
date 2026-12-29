import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace FourVolumes.EQ02
open Polynomial
open scoped ComplexConjugate

def SolvesLegendre (m : ℕ) (p : ℂ[X]) : Prop :=
  ∀ z : ℂ, (1 - z ^ 2) * deriv (deriv (fun w : ℂ => p.eval w)) z -
    2 * z * deriv (fun w : ℂ => p.eval w) z +
    (m : ℂ) * (m + 1) * p.eval z = 0

def legendreStatement : Prop :=
  (∀ m : ℕ, ∃ P : ℂ[X], P ≠ 0 ∧ P.natDegree = m ∧ SolvesLegendre m P ∧
    ∀ p : ℂ[X], SolvesLegendre m p → ∃ c : ℂ, p = C c * P) ∧
  (∀ (m k : ℕ) (p q : ℂ[X]), m ≠ k → SolvesLegendre m p → SolvesLegendre k q →
    (∫ x : ℝ in (-1)..1, p.eval (x : ℂ) * q.eval (x : ℂ)) = 0 ∧
    (∫ x : ℝ in (-1)..1, p.eval (x : ℂ) * conj (q.eval (x : ℂ))) = 0)

end FourVolumes.EQ02
