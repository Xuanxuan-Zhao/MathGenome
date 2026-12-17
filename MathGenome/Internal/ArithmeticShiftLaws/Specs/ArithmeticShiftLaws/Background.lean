import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ShiftLaw
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Entropy

open MeasureTheory

namespace ArithmeticShiftLaws.BackgroundSpec

noncomputable section

abbrev Point (I : Type*) := ResidueSpecs.profiniteIntValue × ℝ × (ℤ → I → Circle)
abbrev Site (I : Type*) := ResidueSpecs.profiniteIntValue × ℝ × (I → Circle)
abbrev Law (I : Type*) := ProbabilityMeasure (Point I)

/-- The power with angle measured in radians, extended by one at nonpositive sites. -/
def frequencyPhase (t : ℝ) (n : ℤ) : Circle :=
  if 0 < n then Circle.exp (t * Real.log (n : ℝ)) else 1

/-- Each frequency has its own fixed polynomial bound along the chosen cutoffs. -/
def HasPolynomialFrequencyGrowth {I : Type*} (N : ℕ → ℕ+) (t : ℕ → I → ℝ) : Prop :=
  ∀ i, ∃ C : ℝ, 1 ≤ C ∧ ∀ j, |t j i| ≤ C * (((N j : ℕ) : ℝ) ^ C)

/-- The residue, position and every phase coordinate use the same prefix draw. -/
def backgroundEmpiricalLaw {I : Type*} (N : ℕ+) (t : I → ℝ) : Law I :=
  ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw (fun n i => frequencyPhase (t i) n) N

/-- The cutoffs already lie on the subsequence witnessing this joint limit. -/
def IsBackgroundLimitAlong {I : Type*} [Countable I] (N : ℕ → ℕ+)
    (t : ℕ → I → ℝ) (μ : Law I) : Prop :=
  HasPolynomialFrequencyGrowth N t ∧
    ShiftLawSpec.IsPrefixLimitAlong N (fun j => backgroundEmpiricalLaw (N j) (t j)) μ

/-- An allowed background has a single diverging sequence of cutoff and frequency data. -/
def IsAllowedBackground {I : Type*} [Countable I] (μ : Law I) : Prop :=
  ∃ (N : ℕ → ℕ+) (t : ℕ → I → ℝ), IsBackgroundLimitAlong N t μ

/-- At site h the residue is translated, the position is fixed and the phases are read at h. -/
def expandBackground {I : Type*} (x : Point I) : ShiftLawSpec.Path (Site I) :=
  fun h => (ResidueSpecs.translateValue h x.1, x.2.1, x.2.2 h)

def backgroundShift {I : Type*} (x : Point I) : Point I :=
  (ResidueSpecs.translateValue 1 x.1, x.2.1, ShiftLimits.ProcessSpec.shift x.2.2)

def expandedBackgroundLaw {I : Type*} (μ : Law I) : ShiftLawSpec.ProcessLaw (Site I) :=
  μ.map expandBackground

/-- The whole background path field, completed with respect to the ambient law. -/
@[instance_reducible]
def backgroundField {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Ω → ShiftLawSpec.Path (Site I)) : MeasurableSpace Ω :=
  ComplexShiftLimits.EntropySpec.completedField P (MeasurableSpace.comap A inferInstance)

abbrev pointType := type_of% @Point
abbrev siteType := type_of% @Site
abbrev lawType := type_of% @Law
abbrev frequencyPhaseType := type_of% @frequencyPhase
abbrev hasPolynomialFrequencyGrowthType := type_of% @HasPolynomialFrequencyGrowth
abbrev backgroundEmpiricalLawType := type_of% @backgroundEmpiricalLaw
abbrev isBackgroundLimitAlongType := type_of% @IsBackgroundLimitAlong
abbrev isAllowedBackgroundType := type_of% @IsAllowedBackground
abbrev expandBackgroundType := type_of% @expandBackground
abbrev backgroundShiftType := type_of% @backgroundShift
abbrev expandedBackgroundLawType := type_of% @expandedBackgroundLaw
abbrev backgroundFieldType := type_of% @backgroundField

def measurableExpandBackgroundStatement : Prop :=
  ∀ {I : Type*}, Measurable (@expandBackground I)

def continuousExpandBackgroundStatement : Prop :=
  ∀ {I : Type*}, Continuous (@expandBackground I)

def expandBackgroundShiftStatement : Prop :=
  ∀ {I : Type*} (x : Point I),
    expandBackground (backgroundShift x) = ShiftLimits.ProcessSpec.shift (expandBackground x)

/-- The expanded observations generate the same information as the original tuple. -/
def backgroundFieldExpandStatement : Prop :=
  ∀ {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → Point I),
    backgroundField P (expandBackground ∘ Y) =
      ComplexShiftLimits.EntropySpec.completedField P (MeasurableSpace.comap Y inferInstance)

end

end ArithmeticShiftLaws.BackgroundSpec
