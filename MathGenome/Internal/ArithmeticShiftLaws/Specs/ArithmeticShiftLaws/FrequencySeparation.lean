import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BalancedColour
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeEstimates
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace ArithmeticShiftLaws.FrequencySeparation.Specs

open LocalUniformity (primesUpTo)
open BalancedColour.Specs

noncomputable def sigma (x : ℝ) : ℝ := 1 + 1 / Real.log x

noncomputable def zetaPoint (x v : ℝ) : ℂ := (sigma x : ℂ) + (v : ℂ) * Complex.I

noncomputable def cosineSum (x v : ℝ) : ℝ :=
  ∑ p ∈ primesUpTo x, (1 - Real.cos (v * Real.log (p : ℝ))) / (p : ℝ)

def ZetaPoleBound : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∃ B : ℝ, 0 < B ∧
    ∀ x v : ℝ, 3 ≤ x → |v| ≤ T →
      ‖riemannZeta (zetaPoint x v) - 1 / (zetaPoint x v - 1)‖ ≤ B

def PrimeTail : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 3 ≤ x →
    (∑' p : {p : Nat.Primes // x < (p.val : ℝ)}, (p.val.val : ℝ) ^ (-sigma x)) ≤ B

def ZetaLowerBound : Prop :=
  ∀ H : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ x v : ℝ, 3 ≤ x → cosineSum x v ≤ H →
    c * Real.log x ≤ ‖riemannZeta (zetaPoint x v)‖

def ColourTransfer : Prop :=
  ∀ {d k N : ℕ} {α R T C A : ℝ} {K : ℝ → ℝ} {D : Finset ℕ},
    0 < α → α < 1 / 4 → 3 ≤ (N : ℝ) ^ α →
    (∀ p ∈ D, p.Prime ∧ p ≤ N) → (∑ p ∈ D, (1 : ℝ) / p) ≤ R →
    ∀ {a : primePool N α D → Fin d → ℝ} {colour : primePool N α D → Fin k},
    IsBalanced a colour A K →
    ∀ (i : Fin k) (v : ℝ), |v| ≤ T →
    colourDistance colour i (fun _ => 0) 0 v ^ 2 ≤ C →
    cosineSum ((N : ℝ) ^ α) v ≤ (k : ℝ) * (C / 2 + K T) + 2 * R

def FrequencySeparation : Prop :=
  ∀ (d k : ℕ) (α R T C : ℝ), 0 < d → 0 < k → 0 < α → α < 1 / 4 →
    ∀ C₀ : ℝ, ∀ K : ℝ → ℝ, ∃ M : ℝ, 0 < M ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
      ∀ (D : Finset ℕ), (∀ p ∈ D, p.Prime ∧ p ≤ N) →
      (∑ p ∈ D, (1 : ℝ) / p) ≤ R →
      ∀ (a : primePool N α D → Fin d → ℝ) (colour : primePool N α D → Fin k),
      IsBalanced a colour C₀ K →
      ∀ (i : Fin k) (v : ℝ), |v| ≤ T →
      colourDistance colour i (fun _ => 0) 0 v ^ 2 ≤ C →
      |v| ≤ M / Real.log (N : ℝ)

end ArithmeticShiftLaws.FrequencySeparation.Specs
