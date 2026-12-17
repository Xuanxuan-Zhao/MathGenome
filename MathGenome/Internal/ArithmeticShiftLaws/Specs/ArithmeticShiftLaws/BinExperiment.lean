import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeParts
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs

open scoped ENNReal

namespace ArithmeticShiftLaws.BinExperimentSpec

open CoreSpec

noncomputable section
open Classical

/-- Mass of an integer in the experiment for a single colour. -/
def colourMass (Q : Finset ℕ) (m : ℕ) : ℝ≥0∞ :=
  if 0 < m ∧ SupportedOnPrimes m Q then
    (∏ p ∈ Q, (1 - (p : ℝ≥0∞)⁻¹)) / m
  else 0

def colourLawStatement : Prop :=
  ∀ Q : Finset ℕ, IsPrimeSet Q → ∃ law : PMF ℕ, ∀ m, law m = colourMass Q m

/-- Joint probabilities of arbitrary coordinate events factor into geometric probabilities. -/
def colourExponentsStatement : Prop :=
  ∀ (Q : Finset ℕ), IsPrimeSet Q → ∀ (E : Q → Set ℕ),
    (∑' m : ℕ, if ∀ p : Q, primeExponent p m ∈ E p then colourMass Q m else 0) =
      ∏ p : Q, ∑' j : ℕ, if j ∈ E p then
        (1 - (p.val : ℝ≥0∞)⁻¹) * ((p.val : ℝ≥0∞)⁻¹) ^ j else 0

def colourExponentTailStatement : Prop :=
  ∀ (Q : Finset ℕ), IsPrimeSet Q → ∀ p ∈ Q, ∀ j : ℕ,
    (∑' m : ℕ, if j ≤ primeExponent p m then colourMass Q m else 0) =
      ((p : ℝ≥0∞)⁻¹) ^ j

/-- The numerator in the conditional law of M/p given p ∣ M. -/
def colourDivideStatement : Prop :=
  ∀ Q : Finset ℕ, IsPrimeSet Q → ∀ p ∈ Q, ∀ k : ℕ,
    (∑' m : ℕ, if p ∣ m ∧ m / p = k then colourMass Q m else 0) =
      (p : ℝ≥0∞)⁻¹ * colourMass Q k

/-- The conditioning event has positive mass, and the quotient has the original law. -/
def colourDivideGivenDvdStatement : Prop :=
  ∀ Q : Finset ℕ, IsPrimeSet Q → ∀ p ∈ Q,
    let prob := ∑' m : ℕ, if p ∣ m then colourMass Q m else 0
    prob = (p : ℝ≥0∞)⁻¹ ∧ 0 < prob ∧
      ∀ k : ℕ, (∑' m : ℕ, if p ∣ m ∧ m / p = k then colourMass Q m else 0) /
        prob = colourMass Q k

def IsBinWindow (w : ℝ → ℝ) : Prop :=
  ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) w ∧ (∀ x, 0 ≤ w x) ∧ Function.support w ⊆ Set.Icc (-1) 1 ∧
    ∀ x : ℝ, HasSum (fun b : ℤ => w (x - b)) 1

def exists_binWindowStatement : Prop := ∃ w, IsBinWindow w

def binWeight (w : ℝ → ℝ) (m : ℕ) (b : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (w (Real.log m - b))

def binMass (Q : Finset ℕ) (w : ℝ → ℝ) (b : ℤ) : ℝ≥0∞ :=
  ∑' m, colourMass Q m * binWeight w m b

/-- Conditional mass with a point mass at 1 chosen on unused bins. -/
def binConditional (Q : Finset ℕ) (w : ℝ → ℝ) (b : ℤ) (m : ℕ) : ℝ≥0∞ :=
  if binMass Q w b = 0 then (if m = 1 then 1 else 0)
  else colourMass Q m * binWeight w m b / binMass Q w b

/-- Joint mass on (M, B, M′). Both integer samples are drawn from the same bin law. -/
def binJoint (Q : Finset ℕ) (w : ℝ → ℝ) (m : ℕ) (b : ℤ) (m' : ℕ) : ℝ≥0∞ :=
  binMass Q w b * (binConditional Q w b m * binConditional Q w b m')

def binLawStatement : Prop :=
  ∀ (Q : Finset ℕ) (w : ℝ → ℝ), IsPrimeSet Q → IsBinWindow w →
    (∀ m, (∑' b, binWeight w m b) = 1) ∧
    (∀ b, (∑' m, binConditional Q w b m) = 1) ∧
    (∀ m b, (∑' m', binJoint Q w m b m') = colourMass Q m * binWeight w m b) ∧
    (∃ law : PMF (ℕ × ℤ × ℕ), ∀ m b m', law (m, b, m') = binJoint Q w m b m')

def bin_log_distanceStatement : Prop :=
  ∀ (Q : Finset ℕ) (w : ℝ → ℝ), IsPrimeSet Q → IsBinWindow w →
    ∀ (m : ℕ) (b : ℤ) (m' : ℕ), binJoint Q w m b m' ≠ 0 →
      0 < m ∧ 0 < m' ∧ |Real.log (m : ℝ) - Real.log (m' : ℝ)| ≤ 2

/-- Additive sum of the vector labels, with multiplicities, over all colours. -/
def primeContribution (P : Finset ℕ) {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (m : ℕ) : EuclideanSpace ℝ (Fin d) :=
  ∑ p ∈ P, primeExponent p m • a p

abbrev colourMassType := type_of% @colourMass
abbrev IsBinWindowType := type_of% @IsBinWindow
abbrev binWeightType := type_of% @binWeight
abbrev binMassType := type_of% @binMass
abbrev binConditionalType := type_of% @binConditional
abbrev binJointType := type_of% @binJoint
abbrev primeContributionType := type_of% @primeContribution

end
end ArithmeticShiftLaws.BinExperimentSpec
