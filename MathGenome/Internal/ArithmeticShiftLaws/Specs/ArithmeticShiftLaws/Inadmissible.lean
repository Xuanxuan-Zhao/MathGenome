import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CharacterData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.APhaseEstimates
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ArithmeticShiftLaws.InadmissibleSpec

open CharacterDataSpec

noncomputable section

abbrev JointPoint (I J : Type*) :=
  ResidueSpecs.profiniteIntValue × ℝ × (ℤ → (I → Circle) × (J → Circle))

def jointRow {I J : Type*} (f : I → CoreSpec.CompletePhase) (t : J → ℝ)
    (n : ℤ) : (I → Circle) × (J → Circle) :=
  (fun i => (f i).circleExtend n, fun l => BackgroundSpec.frequencyPhase (t l) n)

def background {I J : Type*} (x : JointPoint I J) : BackgroundSpec.Point J :=
  (x.1, x.2.1, fun h => (x.2.2 h).2)

def moment {I J : Type*} {k : ℕ} (h : Fin k → ℤ) (a : Fin k → CharacterExponent I)
    (x : JointPoint I J) : ℂ :=
  ∏ i, ((characterMonomial (x.2.2 (h i)).1 (a i) : Circle) : ℂ)

set_option synthInstance.maxSize 256 in
/-- A mixed character containing an inadmissible exponent has zero conditional
mean over the entire simultaneously retained residue, position and frequency field. -/
def inadmissibleConditionalMomentStatement : Prop :=
  ∀ {I J : Type*} [Countable I] [Countable J] (N : ℕ → ℕ+)
    (f : ℕ → I → CoreSpec.CompletePhase) (t : ℕ → J → ℝ)
    (μ : ProbabilityMeasure (JointPoint I J)),
    APhaseEstimatesSpec.PhaseInverseEstimate →
    StabilizedComparisonTests N f →
    BackgroundSpec.HasPolynomialFrequencyGrowth N t →
    ShiftLawSpec.IsPrefixLimitAlong N
      (fun j => ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw
        (jointRow (f j) (t j)) (N j)) μ →
    ∀ (k : ℕ) (h : Fin k → ℤ) (a : Fin k → CharacterExponent I),
      Function.Injective h → (∃ i, a i ∉ admissibleExponents N f) →
      let P : Measure (JointPoint I J) := μ
      let B := ComplexShiftLimits.EntropySpec.completedField P
        (MeasurableSpace.comap (@background I J) inferInstance)
      P.completion[moment (J := J) h a | B] =ᵐ[P.completion] 0

end
end ArithmeticShiftLaws.InadmissibleSpec
