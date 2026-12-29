import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

noncomputable section
open MeasureTheory Set Real
namespace AN15.Gaussian

def weight (L t : ℝ) := exp (-L * t^2 / 2)
def mass (L β : ℝ) := ∫ t in Ioi β, weight L t
def erfc (z : ℝ) := 2 / √π * ∫ t in Ioi z, exp (-(t^2))

def ErfcIdentity : Prop := ∀ L β : ℝ, 1 ≤ L →
  mass L β = √(π / (2 * L)) * erfc (β * √(L / 2))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def supNorm (f : ℝ → E) := ⨆ x, ‖f x‖
def Regular (n : ℕ) (f : ℝ → E) : Prop :=
  ContDiff ℝ n f ∧ ∀ k ≤ n, BddAbove (range fun x => ‖iteratedDeriv k f x‖)

def divided (f : ℝ → E) (t : ℝ) := ∫ u in Ioc (0:ℝ) 1, deriv f (u*t)
def amplitude (f : ℝ → E) : ℕ → ℝ → E
  | 0 => f
  | j+1 => deriv (divided (amplitude f j))

def tail (L β : ℝ) (f : ℝ → E) := ∫ t in Ioi β, weight L t • f t

def Division : Prop := ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (n : ℕ) (f : ℝ → E), Regular (n+2) f →
    (∀ t, f t = f 0 + t • divided f t) ∧
    Regular (n+1) (divided f) ∧
    (∀ k ≤ n+1, ∀ t, iteratedDeriv k (divided f) t =
      ∫ u in Ioc (0:ℝ) 1, u^k • iteratedDeriv (k+1) f (u*t)) ∧
    Regular n (deriv (divided f)) ∧
    ∀ k ≤ n, supNorm (iteratedDeriv k (deriv (divided f))) ≤
      supNorm (iteratedDeriv (k+2) f) / (k+2 : ℝ)

def Expansion : Prop := ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (N : ℕ), 1 ≤ N → ∀ f : ℝ → E, Regular (2*N) f →
    (∀ j ≤ N, Regular (2*(N-j)) (amplitude f j)) ∧
    ∀ L β : ℝ, 1 ≤ L →
    IntegrableOn (fun t => weight L t • f t) (Ioi β) ∧
    tail L β f =
      mass L β • (∑ j ∈ Finset.range N, L⁻¹^j • amplitude f j 0) +
      weight L β • (∑ j ∈ Finset.range N, L⁻¹^(j+1) • divided (amplitude f j) β) +
      L⁻¹^N • tail L β (amplitude f N) ∧
    ‖L⁻¹^N • tail L β (amplitude f N)‖ ≤ supNorm (amplitude f N) * L⁻¹^N * mass L β
end AN15.Gaussian
