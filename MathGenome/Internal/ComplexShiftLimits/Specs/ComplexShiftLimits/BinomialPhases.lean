import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TopCoordinates
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Complex.Circle

open scoped BigOperators

namespace ComplexShiftLimits.BinomialPhasesSpec
open TopCoordinatesSpec
open Polynomial

def signedBinomialFactorialStatement : Prop :=
  ∀ (h : ℤ) (j : ℕ),
    (j.factorial : ℤ) * signedBinomial h j = (descPochhammer ℤ j).eval h

def signedBinomialAddStatement : Prop :=
  ∀ (h s : ℤ) (j : ℕ), signedBinomial (h + s) j =
    ∑ ij ∈ Finset.antidiagonal j, signedBinomial h ij.1 * signedBinomial s ij.2

def signedBinomialSuccStatement : Prop :=
  ∀ (h : ℤ) (j : ℕ),
    signedBinomial (h + 1) (j + 1) = signedBinomial h (j + 1) + signedBinomial h j

def binomialPhaseCoordinatesStatement : Prop :=
  ∀ (k : ℕ) (A : Fin (k + 1) → Circle),
    IsPhasePolynomial k (binomialPhase A) ∧
    ∀ j : Fin (k + 1), iteratedPhaseDifference j.val (binomialPhase A) 0 = A j

def phasePolynomialExpansionStatement : Prop :=
  ∀ (k : ℕ) (P : ShiftSpec.Path Circle), IsPhasePolynomial k P ↔
    ∃! A : Fin (k + 1) → Circle, P = binomialPhase A

def phasePolynomialFiberIffStatement : Prop :=
  ∀ (k : ℕ) (t : Circle) (P : ShiftSpec.Path Circle),
    P ∈ phasePolynomialFiber k t ↔ IsPhasePolynomial k P ∧ leadingDifference k P = t

def binomialPhaseShiftStatement : Prop :=
  ∀ (k : ℕ) (A : Fin (k + 1) → Circle), ShiftSpec.shift (binomialPhase A) =
    binomialPhase (fun j =>
      if hj : j.val < k then A j * A ⟨j.val + 1, Nat.succ_lt_succ hj⟩ else A j)

def phasePolynomialProgressionStatement : Prop :=
  ∀ (k : ℕ) (P : ShiftSpec.Path Circle) (a s : ℤ), IsPhasePolynomial k P →
    IsPhasePolynomial k (fun n => P (a + n * s)) ∧
    leadingDifference k (fun n => P (a + n * s)) = leadingDifference k P ^ (s ^ k)

def phasePolynomialStepDifferenceStatement : Prop :=
  ∀ (k : ℕ) (P : ShiftSpec.Path Circle) (s h : ℤ), IsPhasePolynomial k P →
    (phaseDifference s)^[k] P h = leadingDifference k P ^ (s ^ k)

def phasePolynomialProgressionConstantStatement : Prop :=
  ∀ (k : ℕ) (P : ShiftSpec.Path Circle) (a s : ℤ) (c : Circle),
    IsPhasePolynomial k P → (∀ j : Fin (k + 1), P (a + (j.val : ℤ) * s) = c) →
    ∀ n : ℤ, P (a + n * s) = c

def realPolynomialBinomialExpansionStatement : Prop :=
  ∀ (k : ℕ) (p : ℝ[X]), p.natDegree ≤ k →
    ∀ h : ℤ, p.eval (h : ℝ) =
      ∑ j : Fin (k + 1), ((fwdDiff (1 : ℝ))^[j.val] p.eval 0) * (signedBinomial h j.val : ℝ)

def realPolynomialPhaseStatement : Prop :=
  ∀ (k : ℕ) (p : ℝ[X]), p.natDegree ≤ k →
    (fun h : ℤ => Circle.exp (p.eval (h : ℝ))) =
      binomialPhase (fun j : Fin (k + 1) => Circle.exp ((fwdDiff (1 : ℝ))^[j.val] p.eval 0)) ∧
    IsPhasePolynomial k (fun h : ℤ => Circle.exp (p.eval (h : ℝ))) ∧
    leadingDifference k (fun h : ℤ => Circle.exp (p.eval (h : ℝ))) =
      Circle.exp ((k.factorial : ℝ) * p.coeff k)

def phasePolynomialRealAngleStatement : Prop :=
  ∀ (k : ℕ) (P : ShiftSpec.Path Circle), IsPhasePolynomial k P →
    ∃ p : ℝ[X], p.natDegree ≤ k ∧ P = fun h : ℤ => Circle.exp (p.eval (h : ℝ))

end ComplexShiftLimits.BinomialPhasesSpec
