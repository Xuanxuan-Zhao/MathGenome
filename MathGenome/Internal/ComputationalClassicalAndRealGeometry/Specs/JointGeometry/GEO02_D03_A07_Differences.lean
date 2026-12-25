import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A07_Recurrence
import Mathlib.RingTheory.Binomial
import Mathlib.Algebra.Polynomial.AlgebraMap

open scoped BigOperators
open Polynomial

namespace Specs.JointGeometry

/-- Equation (2), over the rational polynomial ring. -/
def ConeBinomialIdentity (N e : ℕ) (a b : ℕ → ℕ) : Prop :=
  (∑ i ∈ Finset.Icc 1 (N - 1),
    (Ring.choose (X - C (a i : ℚ) + C (i : ℚ) - 1) i +
      Ring.choose (X - C (b i : ℚ) + C (i : ℚ) - 1) i -
      2 * Ring.choose (X - C (e : ℚ) + C (i : ℚ) - 1) i : ℚ[X])) = 0

/-- Hypotheses on the cone endpoints, indexed from 1 through N. -/
def ConeEndpointHypotheses (N e : ℕ) (a b : ℕ → ℕ) : Prop :=
  3 ≤ N ∧ 2 ≤ e ∧
    AntitoneOn a (Set.Icc 1 N) ∧ AntitoneOn b (Set.Icc 1 N) ∧
    a N = e ∧ b N = 0 ∧ ConeBinomialIdentity N e a b

/-- Equation (3) for the sum of the two endpoints. Its terms are signed. -/
def ConeEndpointSignedRecurrence : Prop :=
  ∀ (N e : ℕ) (a b : ℕ → ℕ), ConeEndpointHypotheses N e a b →
    ∀ j : ℕ, 1 ≤ j → j ≤ N - 1 →
      ((a j : ℚ) + (b j : ℚ)) = 2 * (e : ℚ) +
        ∑ i ∈ Finset.Icc (j + 1) (N - 1), (-1 : ℚ) ^ (i - j + 1) *
          (((a i).choose (i - j + 1) : ℚ) + (b i).choose (i - j + 1) -
            2 * (e.choose (i - j + 1) : ℚ))

def ConeEndpointLast : Prop :=
  ∀ (N e : ℕ) (a b : ℕ → ℕ), ConeEndpointHypotheses N e a b →
    a (N - 1) + b (N - 1) = 2 * e

/-- Position zero of the bound is A₋₁, so position N−1−j is A_(N−2−j). -/
def ConeEndpointDegreeBound : Prop :=
  ∀ (N e : ℕ) (a b : ℕ → ℕ), ConeEndpointHypotheses N e a b →
    ∀ j : ℕ, 1 ≤ j → j ≤ N - 1 →
      a j + b j ≤ homogeneousDegreeBound e (N - 1 - j)

end Specs.JointGeometry
