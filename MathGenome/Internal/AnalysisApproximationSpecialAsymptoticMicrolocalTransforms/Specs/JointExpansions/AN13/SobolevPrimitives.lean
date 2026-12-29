import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Function.L1Space.Integrable

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace JointExpansions.AN13.Sobolev

/-- Kernel of order r. Only positive orders are used. -/
def kernel (r : ℕ) (x t : ℝ) : ℝ :=
  if r = 1 then (if t < x then 1 else 0)
  else max (x - t) 0 ^ (r - 1) / (Nat.factorial (r - 1) : ℝ)

/-- The order is n + 1. Derivatives through order n use the closed interval. -/
def Regular (a b : ℝ) (n : ℕ) (f g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ n f (Icc a b) ∧
  AbsolutelyContinuousOnInterval (iteratedDerivWithin n f (Icc a b)) a b ∧
  ∀ᵐ t ∂volume.restrict (Icc a b),
    HasDerivAt (iteratedDerivWithin n f (Icc a b)) (g t) t

def expansionSpec : Prop :=
  ∀ {a b : ℝ} (_ : a < b) {n : ℕ} {p : ℝ≥0∞} (_ : 1 ≤ p) {f g : ℝ → ℝ},
    MemLp g p (volume.restrict (Icc a b)) → Regular a b n f g →
    ∀ x ∈ Icc a b, f x =
      (∑ j ∈ Finset.range (n + 1), (x - a)^j / (Nat.factorial j : ℝ) *
        iteratedDerivWithin j f (Icc a b) a) +
      ∫ t in Icc a b, kernel (n + 1) x t * g t

def realizationSpec : Prop :=
  ∀ {a b : ℝ} (_ : a < b) (n : ℕ) {p : ℝ≥0∞} (_ : 1 ≤ p) {g : ℝ → ℝ},
    MemLp g p (volume.restrict (Icc a b)) →
    ∃ f : ℝ → ℝ, Regular a b n f g ∧
      (∀ j ≤ n, iteratedDerivWithin j f (Icc a b) a = 0) ∧
      (ContinuousOn g (Icc a b) → ContDiffOn ℝ (n + 1 : ℕ) f (Icc a b) ∧
        EqOn (iteratedDerivWithin (n + 1) f (Icc a b)) g (Icc a b))

end JointExpansions.AN13.Sobolev
