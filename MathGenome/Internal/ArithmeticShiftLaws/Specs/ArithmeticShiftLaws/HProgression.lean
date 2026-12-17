import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace ArithmeticShiftLaws.HProgression.Spec

open Finset
open scoped ArithmeticFunction

def ProgressionSumType := ∀ {Q : ℕ}, ZMod Q → ℝ → ℝ

def ProgressionConstantType := ℕ → ℝ

/-- The von Mangoldt sum over positive integers in the class `b` up to the real cutoff. -/
noncomputable def progressionPsi {Q : ℕ} (b : ZMod Q) (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass b n

/-- The coefficient of the main term in the fixed-progression theorem. -/
noncomputable def progressionConstant (Q : ℕ) : ℝ :=
  (1 : ℝ) / (Nat.totient Q : ℝ)

/-- The part of the progression sum coming from prime powers with exponent at least two. -/
noncomputable def higherPrimePowers {Q : ℕ} (b : ZMod Q) (x : ℝ) : ℝ := by
  classical
  exact ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n ↦ ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = n),
    ArithmeticFunction.vonMangoldt.residueClass b n

def ProgressionPsiEqSum : Prop :=
  ∀ {Q : ℕ} (b : ZMod Q) (x : ℝ),
    progressionPsi b x = ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ZMod Q) = b), Λ n

def ProgressionPsiMonotone : Prop :=
  ∀ {Q : ℕ} (b : ZMod Q), Monotone (progressionPsi b)

def ProgressionPsiBounds : Prop :=
  ∀ {Q : ℕ} (b : ZMod Q) {x : ℝ}, 1 ≤ x →
    0 ≤ progressionPsi b x ∧ progressionPsi b x ≤ (Real.log 4 + 4) * x

def PrimeSumBound : Prop :=
  ∀ {x : ℝ}, 1 ≤ x →
    (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, Real.log p) ≤ Real.log 4 * x

def ProgressionPsiSplit : Prop :=
  ∀ {Q : ℕ} (b : ZMod Q) (x : ℝ),
    progressionPsi b x =
      (∑ p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod Q) = b), Real.log p) +
        higherPrimePowers b x

def HigherPrimePowersBounds : Prop :=
  ∀ {Q : ℕ} (b : ZMod Q) {x : ℝ}, 1 ≤ x →
    0 ≤ higherPrimePowers b x ∧
      higherPrimePowers b x ≤ 2 * Real.sqrt x * (1 + Real.log x) ^ 2

end ArithmeticShiftLaws.HProgression.Spec
