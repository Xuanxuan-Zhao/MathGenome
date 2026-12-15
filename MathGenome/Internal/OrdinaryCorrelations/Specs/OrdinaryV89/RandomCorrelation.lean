import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApSampling
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace OrdinaryV89.RandomCorrelationSpec

open MeasureTheory ProbabilityTheory
open Specs.OrdinaryV89.ApSampling
open scoped ENNReal

noncomputable def signValue (b : Bool) : ℝ := if b then -1 else 1

/-- Prime signs extended by the prime factorization of each positive integer. -/
noncomputable def extendSigns (bits : ℕ → Bool) (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, signValue (bits p) ^ n.factorization p

noncomputable def randomSign (n : ℕ) (x : ℝ) : ℝ :=
  extendSigns (fun p => binaryDigit p x) n

def shiftProduct {k : ℕ} (h : Fin (k + 1) → ℕ) (n : ℕ) : ℕ :=
  ∏ i, (n + h i)

noncomputable def correlationMean {k : ℕ} (h : Fin (k + 1) → ℕ) (N : ℕ) (x : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N, randomSign (shiftProduct h n) x) / N

noncomputable def squarePairs {k : ℕ} (h : Fin (k + 1) → ℕ) (N : ℕ) : Finset (ℕ × ℕ) :=
  open Classical in
  ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
    (fun mn => IsSquare (shiftProduct h mn.1 * shiftProduct h mn.2))

def shiftDifferences {k : ℕ} (h : Fin (k + 1) → ℕ) : ℕ :=
  ∏ i : Fin k, (Int.natAbs ((h i.succ : ℤ) - h 0))

def Extension : Prop :=
  ∀ bits : ℕ → Bool,
    CompletelyMultiplicative (fun n => (extendSigns bits n : ℂ)) ∧
    (∀ p : ℕ, p.Prime → extendSigns bits p = signValue (bits p)) ∧
    (∀ n : ℕ, 0 < n → extendSigns bits n = 1 ∨ extendSigns bits n = -1)

def FinitePrimeLaw : Prop :=
  ∀ (s : Finset PrimeIndex) (w : s → Bool),
    unitLaw {x | ∀ p : s, binaryDigit p.val.val x = w p} =
      (1 / 2 : ℝ≥0∞) ^ s.card

def SquarefreeDivisor : Prop :=
  ∀ {k : ℕ} (h : Fin (k + 1) → ℕ) (m n : ℕ),
    0 < m → 0 < n → IsSquare (shiftProduct h m * shiftProduct h n) →
    ∃ d r : ℕ, 0 < d ∧ 0 < r ∧ Squarefree d ∧
      r ^ 2 * d = m + h 0 ∧ d ∣ shiftProduct h n * shiftDifferences h

def SecondMomentIdentity : Prop :=
  ∀ {k : ℕ} (h : Fin (k + 1) → ℕ) (N : ℕ), 0 < N →
    (∫ x, |correlationMean h N x| ^ 2 ∂unitLaw) = (squarePairs h N).card / (N : ℝ)^2

def SecondMomentBound : Prop :=
  ∀ {k : ℕ} (h : Fin (k + 1) → ℕ), Function.Injective h →
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      (∫ x, |correlationMean h N x| ^ 2 ∂unitLaw) ≤ C * (N : ℝ)^(- (3 / 8 : ℝ))

end OrdinaryV89.RandomCorrelationSpec

namespace OrdinaryV89.RandomCorrelationSpec

def signValueType := Bool → ℝ
def extendSignsType := (ℕ → Bool) → ℕ → ℝ
def randomSignType := ℕ → ℝ → ℝ
def shiftProductType := ∀ {k : ℕ}, (Fin (k + 1) → ℕ) → ℕ → ℕ
def correlationMeanType := ∀ {k : ℕ}, (Fin (k + 1) → ℕ) → ℕ → ℝ → ℝ

end OrdinaryV89.RandomCorrelationSpec
