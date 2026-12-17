import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Progressions

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace ComplexShiftLimits.AtomCriterionSpec

open NoiseSpec PairSupportSpec
open ShiftLimits.ListsSpec (LengthSequence)

noncomputable section

def hasLargeAtom (ρ : ProbabilityMeasure Circle) : Prop :=
  ∃ z : Circle, ENNReal.ofReal (1 - Real.log 2) ≤ (ρ : Measure Circle) {z}

def halfPartProbabilityStatement : Prop :=
  (poissonDirichletOne : Measure LengthSequence)
    {t | ∃ i : ℕ, (1 / 2 : ℝ) < t i} = ENNReal.ofReal (Real.log 2)

def atomSufficiencyStatement : Prop :=
  ∀ ρ : ProbabilityMeasure Circle, hasLargeAtom ρ → ρ ∈ circleNoise

def atomCriterionStatement : Prop :=
  ∀ (F : Set Circle) (ρ : ProbabilityMeasure Circle),
    IsClosed F → NoProgression F 2 →
    (∀ᵐ z ∂(ρ : Measure Circle), z ∈ F) →
    (ρ ∈ circleNoise ↔ hasLargeAtom ρ)

def atMostThreeStatement : Prop :=
  ∀ (S : Finset Circle) (ρ : ProbabilityMeasure Circle), S.card ≤ 3 →
    (∀ᵐ z ∂(ρ : Measure Circle), z ∈ (S : Set Circle)) → ρ ∈ circleNoise

def root31 : Circle := Circle.exp (2 * Real.pi / 31)

def fourExponents : Finset ℕ := {0, 1, 3, 7}

def fourPointMeasure : Measure Circle :=
  (1 / 4 : ℝ≥0∞) • ∑ n ∈ fourExponents, Measure.dirac (root31 ^ n)

def fourPointLaw : ProbabilityMeasure Circle :=
  ⟨fourPointMeasure, ⟨by
    classical
    rw [fourPointMeasure, Measure.smul_apply, smul_eq_mul,
      Measure.finsetSum_apply _ _ univ]
    simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [show fourExponents.card = 4 by decide]
    simpa using (ENNReal.inv_mul_cancel (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by simp))⟩⟩

def fourPointExclusionStatement : Prop := fourPointLaw ∉ circleNoise

end
end ComplexShiftLimits.AtomCriterionSpec
