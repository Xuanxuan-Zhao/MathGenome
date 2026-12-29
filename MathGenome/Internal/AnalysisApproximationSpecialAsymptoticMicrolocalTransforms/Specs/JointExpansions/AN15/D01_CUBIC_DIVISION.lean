import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic

noncomputable section
namespace Specs.JointExpansions.AN15.Division
open Metric Complex
open scoped Real

abbrev domain (R η : ℝ) := ball (0 : ℂ) R ×ˢ ball (0 : ℂ) η

def mean (r : ℝ) (f : ℂ → ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * ∮ w in C(0, r), f w

def divides (R η : ℝ) (a : ℂ × ℂ → ℂ) (A B : ℂ → ℂ) (H : ℂ × ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ A (ball 0 η) ∧ AnalyticOnNhd ℂ B (ball 0 η) ∧
  AnalyticOnNhd ℂ H (domain R η) ∧
  ∀ t z : ℂ, ‖t‖ < R → ‖z‖ < η →
    a (t,z) = A z + B z * t + (t^2 - z) * H (t,z)

def bounds {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (U : Set E) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ U → ∀ n : ℕ, ∃ C : ℝ, ∀ x ∈ K,
    ‖f x‖ ≤ C ∧ ‖iteratedFDeriv ℂ n f x‖ ≤ C

def step (R η : ℝ) (a : ℂ × ℂ → ℂ) (A B : ℂ → ℂ) (H : ℂ × ℂ → ℂ) : Prop :=
  divides R η a A B H ∧
  (∀ A' B' H', divides R η a A' B' H' →
    Set.EqOn A A' (ball 0 η) ∧ Set.EqOn B B' (ball 0 η) ∧ Set.EqOn H H' (domain R η)) ∧
  (∀ z u : ℂ, ‖z‖ < η → z ≠ 0 → u^2 = z →
    A z = (a (u,z) + a (-u,z))/2 ∧ B z = (a (u,z) - a (-u,z))/(2*u)) ∧
  A 0 = a (0,0) ∧ B 0 = deriv (fun t => a (t,0)) 0 ∧
  (∀ (r : ℝ) (t z : ℂ), ‖t‖ < r → r < R → ‖z‖ < η → ‖z‖ < r^2 →
    A z = mean r (fun w => w * (a (w,z)/(w^2-z))) ∧
    B z = mean r (fun w => a (w,z)/(w^2-z)) ∧
    H (t,z) = mean r (fun w => (a (w,z)/(w^2-z))/(w-t))) ∧
  bounds a (domain R η) ∧ bounds A (ball 0 η) ∧ bounds B (ball 0 η) ∧ bounds H (domain R η)

def cubicDivisionType : Prop :=
  ∀ (R η : ℝ), 0 < R → 0 < η → η < R^2 → ∀ a : ℂ × ℂ → ℂ,
  AnalyticOnNhd ℂ a (domain R η) →
  ∃ (f : ℕ → ℂ × ℂ → ℂ) (A B : ℕ → ℂ → ℂ) (H : ℕ → ℂ × ℂ → ℂ),
    f 0 = a ∧ ∀ j : ℕ, AnalyticOnNhd ℂ (f j) (domain R η) ∧
      step R η (f j) (A j) (B j) (H j) ∧
      ∀ p : ℂ × ℂ, f (j+1) p = deriv (fun t => H j (t,p.2)) p.1

end Specs.JointExpansions.AN15.Division
