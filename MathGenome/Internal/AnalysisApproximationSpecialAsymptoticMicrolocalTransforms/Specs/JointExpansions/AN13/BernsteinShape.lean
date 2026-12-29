import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.Bernstein

noncomputable section
namespace JointExpansions.AN13
open Finset Set

def blend {E : Type} [AddCommMonoid E] [Module ℝ E] (n : ℕ) (a : ℕ → E) (x : ℝ) : E :=
  ∑ j ∈ range (n+1), (bernsteinPolynomial ℝ n j).eval x • a j

def bernstein {E : Type} [AddCommMonoid E] [Module ℝ E] (n : ℕ) (f : ℝ → E) : ℝ → E :=
  blend n (fun j => f ((j : ℝ) / n))

def diff (a : ℕ → ℝ) (j : ℕ) := a (j+1) - a j

namespace Expected

def first : Prop := ∀ (n : ℕ) (a : ℕ → ℝ) (x : ℝ),
  HasDerivAt (blend (n+1) a) (((n:ℝ)+1) * blend n (diff a) x) x

def second : Prop := ∀ (n : ℕ) (a : ℕ → ℝ) (x : ℝ),
  HasDerivAt (deriv (blend (n+2) a))
    ((((n:ℝ)+2) * ((n:ℝ)+1)) * blend n (diff (diff a)) x) x

def affine : Prop := ∀ (f : ℝ → ℝ) (x : ℝ),
  bernstein 1 f x = (1-x) * f 0 + x * f 1

def increasing : Prop := ∀ (n : ℕ), 1 ≤ n → ∀ f : ℝ → ℝ,
  ContinuousOn f (Icc 0 1) → MonotoneOn f (Icc 0 1) → MonotoneOn (bernstein n f) (Icc 0 1)

def decreasing : Prop := ∀ (n : ℕ), 1 ≤ n → ∀ f : ℝ → ℝ,
  ContinuousOn f (Icc 0 1) → AntitoneOn f (Icc 0 1) → AntitoneOn (bernstein n f) (Icc 0 1)

def convex : Prop := ∀ (n : ℕ), 1 ≤ n → ∀ f : ℝ → ℝ,
  ContinuousOn f (Icc 0 1) → ConvexOn ℝ (Icc 0 1) f → ConvexOn ℝ (Icc 0 1) (bernstein n f)

end Expected
end JointExpansions.AN13
