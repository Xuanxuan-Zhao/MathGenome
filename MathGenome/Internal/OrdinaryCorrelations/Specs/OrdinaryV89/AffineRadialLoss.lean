import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FormsDefs
import Mathlib.Topology.Algebra.InfiniteSum.Real

open scoped BigOperators Topology
open Filter

namespace OrdinaryV89

noncomputable section

/-- The prime terms of the radial deficit series, extended by zero. -/
def radialPrimeLoss (b : ArithmeticSequence) (p : ℕ) : ℝ :=
  if p.Prime then (1 - ‖b p‖) / (p : ℝ) else 0

/-- The product of the local upper bounds at primes dividing exactly once. -/
def radialMajorant (b : ArithmeticSequence) (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ S, (1 - (1 - ‖b p‖) * (if p ∣ n ∧ ¬ p ^ 2 ∣ n then 1 else 0))

/-- The mean of the majorant over a complete period for a finite prime set. -/
def radialMean (b : ArithmeticSequence) (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, (1 - (1 - ‖b p‖) * (1 / (p : ℝ) - 1 / (p : ℝ) ^ 2))

/-- Ordinary real average over the positive naturals up to the integer cutoff. -/
def radialPrefixAverage (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ LocalUniformity.initialSegment N, f n) / (N : ℝ)

namespace AffineRadialLossSpec

def primeLossType := ArithmeticSequence → ℕ → ℝ
def majorantType := ArithmeticSequence → Finset ℕ → ℕ → ℝ
def meanType := ArithmeticSequence → Finset ℕ → ℝ
def prefixAverageType := (ℕ → ℝ) → ℕ → ℝ

def majorantStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (∀ n : ℕ, 0 < n → ‖b n‖ ≤ radialMajorant b S n) ∧
      Function.Periodic (radialMajorant b S) (∏ p ∈ S, p ^ 2)

def periodicMeanStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      let M := ∏ p ∈ S, p ^ 2
      radialPrefixAverage (radialMajorant b S) M = radialMean b S ∧
      Tendsto (radialPrefixAverage (radialMajorant b S)) atTop (𝓝 (radialMean b S))

def meanVanishesStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → ¬ Summable (radialPrimeLoss b) →
    Tendsto (fun B : ℕ => radialMean b ((Finset.range B).filter Nat.Prime)) atTop (𝓝 0)

def absoluteMeanStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b →
    ¬ Summable (radialPrimeLoss b) →
    Tendsto (radialPrefixAverage (fun n => ‖b n‖)) atTop (𝓝 0)

def affineAbsoluteMeanStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b →
    ¬ Summable (radialPrimeLoss b) → ∀ L : AffineForm,
    Tendsto (radialPrefixAverage (fun n => ‖zeroExtend b (L.eval n)‖)) atTop (𝓝 0)

end AffineRadialLossSpec

end
end OrdinaryV89
