import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Int.Interval

open scoped BigOperators
open Finset

namespace Specs.OrdinaryV89.FirstDifference

noncomputable section

/-- The exponential of a phase in radians. -/
def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

/-- The reciprocal of the first difference multiplier. -/
def reciprocal (g : ℝ → ℝ) (n : ℤ) : ℂ :=
  (phase (g (n + 1 : ℤ) - g n) - 1)⁻¹

def ReciprocalVariation : Prop :=
  ∀ (I : Set ℝ) (g d : ℝ → ℝ) (l C : ℝ) (p q : ℤ),
    Convex ℝ I →
    (∀ x ∈ I, HasDerivWithinAt g (d x) I x) →
    (MonotoneOn d I ∨ AntitoneOn d I) →
    0 < l → C * l < 1 →
    (∀ x ∈ I, l ≤ |d x| ∧ |d x| ≤ C * l) →
    (p : ℝ) ∈ I → (q : ℝ) ∈ I →
    (∀ n ∈ Ico p q, ‖reciprocal g n‖ ≤ 2 / l) ∧
    (∑ n ∈ Ico p (q - 1), ‖reciprocal g (n + 1) - reciprocal g n‖) ≤ 8 * |C| / l

open Classical in
def FirstDerivativeBound : Prop :=
  ∀ (I J : Set ℝ) (g d : ℝ → ℝ) (l C : ℝ),
    Convex ℝ I → Convex ℝ J → J ⊆ I →
    (∀ x ∈ I, HasDerivWithinAt g (d x) I x) →
    (MonotoneOn d I ∨ AntitoneOn d I) →
    0 < l → C * l < 1 →
    (∀ x ∈ I, l ≤ |d x| ∧ |d x| ≤ C * l) →
    {n : ℤ | (n : ℝ) ∈ J}.Finite →
    ‖∑ᶠ n : ℤ, if (n : ℝ) ∈ J then phase (g n) else 0‖ ≤ (5 + 8 * |C|) / l

def TranslateCauchy : Prop :=
  ∀ (z : ℤ → ℂ) (p q : ℤ) (M : ℝ) (H : ℕ),
    0 < H → (H : ℝ) ≤ M → (q : ℝ) - p ≤ M →
    (∀ n : ℤ, ‖z n‖ ≤ 1) →
    (∀ n ∉ Icc p q, z n = 0) →
    ‖∑ n ∈ Icc p q, z n‖ ^ 2 / M ^ 2 ≤
      6 * (1 / (H : ℝ) + 1 / (H : ℝ) *
        ∑ h ∈ Ioo (0 : ℤ) (H : ℤ),
          ‖∑ n ∈ Icc p q, z (n + h) * star (z n)‖ / M)

end

end Specs.OrdinaryV89.FirstDifference
