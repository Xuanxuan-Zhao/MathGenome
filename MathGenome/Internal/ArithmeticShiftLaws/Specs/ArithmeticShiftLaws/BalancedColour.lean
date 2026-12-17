import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ColourBlock
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exponential

open scoped BigOperators

namespace ArithmeticShiftLaws.BalancedColour.Specs

open ArithmeticShiftLaws.ColourBlock.Specs

/-- The retained primes up to the real cutoff (N^\alpha). -/
noncomputable def primePool (N : ℕ) (α : ℝ) (D : Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊(N : ℝ) ^ α⌋₊ + 1)).filter fun p => p.Prime ∧ p ∉ D

/-- The square of the residual clipped at one. -/
noncomputable def clippedSquare {P : Finset ℕ} {d : ℕ}
    (a : P → Fin d → ℝ) (u : Fin d → ℝ) (c : ℝ) (p : P) : ℝ :=
  min 1 (|∑ j : Fin d, u j * a p j - c * Real.log (p.val : ℝ)| ^ 2)

/-- The three discrepancy bounds for a single colouring. -/
def IsBalanced {P : Finset ℕ} {d k : ℕ} (a : P → Fin d → ℝ)
    (colour : P → Fin k) (C : ℝ) (K : ℝ → ℝ) : Prop :=
  (∀ (i : Fin k) (x : ℝ), 1 ≤ x →
    |discrepancy colour i (initialWeight x)| ≤ C) ∧
  (∀ (i : Fin k) (u : Fin d → ℝ) (c : ℝ),
    |discrepancy colour i (clippedSquare a u c)| ≤ C) ∧
  (∀ (T : ℝ) (i : Fin k) (v : ℝ), |v| ≤ T →
    |discrepancy colour i (cosineWeight v)| ≤ K T)

/-- The split and both uniform bounds in the balanced colouring lemma. -/
def BalancedColouring : Prop :=
  ∀ (d k : ℕ), 0 < d → 0 < k →
    ∃ (C : ℝ) (K : ℝ → ℝ), 0 < C ∧ (∀ T, 0 < K T) ∧
      ∀ (N : ℕ) (α R : ℝ), 0 < α → α < 1 / 4 →
      ∀ (D : Finset ℕ), (∀ p ∈ D, p.Prime ∧ p ≤ N) →
      (∑ p ∈ D, (1 : ℝ) / p) ≤ R →
      ∀ a : primePool N α D → Fin d → ℝ,
        ∃ colour : primePool N α D → Fin k, IsBalanced a colour C K

abbrev ColourDistanceType :=
  ∀ {P : Finset ℕ} {k : ℕ}, (P → Fin k) → Fin k → (P → ℝ) → ℝ → ℝ → ℝ

/-- The distance in one colour for arbitrary real prime labels. -/
noncomputable def colourDistance {P : Finset ℕ} {k : ℕ} (colour : P → Fin k)
    (i : Fin k) (y : P → ℝ) (t v : ℝ) : ℝ :=
  Real.sqrt (∑ p ∈ Finset.univ.filter (fun p : P => colour p = i),
    ‖Complex.exp (((t * y p - v * Real.log (p.val : ℝ) : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 /
      (p.val : ℝ))

end ArithmeticShiftLaws.BalancedColour.Specs
