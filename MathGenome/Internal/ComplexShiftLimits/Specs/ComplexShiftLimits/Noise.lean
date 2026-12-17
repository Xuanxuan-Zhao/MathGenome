import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.Lists
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.Lifting
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Moments
import Mathlib.Algebra.BigOperators.Finprod

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ComplexShiftLimits.NoiseSpec

noncomputable section

abbrev PartSize := Set.Ioc (0 : ℝ) 1
abbrev Torus (l : ℕ) := Fin l → Circle

abbrev poissonDirichletOne := ShiftLimits.ListsSpec.poissonDirichletOne

/-- Finite interval steps, with separate values allowed at the finitely many
breakpoints, and with identity marks sufficiently close to zero. -/
def IsIntervalStepMark {E : Type*} [One E] (K : PartSize → E) : Prop :=
  (∃ cuts : Finset ℝ, ∀ x y : PartSize,
    (∀ t ∈ cuts, ((x : ℝ) < t ↔ (y : ℝ) < t) ∧ (t < (x : ℝ) ↔ t < (y : ℝ))) →
      K x = K y) ∧
  ∃ δ > (0 : ℝ), ∀ x : PartSize, (x : ℝ) ≤ δ → K x = 1

/-- Extend by one so that zero entries of the length list contribute no factor. -/
def extendMark {E : Type*} [One E] (K : PartSize → E) (x : ℝ) : E :=
  if hx : x ∈ Set.Ioc (0 : ℝ) 1 then K ⟨x, hx⟩ else 1

/-- Multiply the marks on the parts of one partition. Each occurrence of a
length contributes its own factor. -/
def stepProduct {E : Type*} [CommMonoid E] (K : PartSize → E)
    (a : ShiftLimits.ListsSpec.LengthSequence) : E :=
  ∏ᶠ i : ℕ, extendMark K (a i)

def stepNoiseLaw {E : Type*} [CommMonoid E] [MeasurableSpace E]
    (K : PartSize → E) : ProbabilityMeasure E :=
  poissonDirichletOne.map (stepProduct K)

/-- Weak closure of the laws of interval step products. -/
def noiseClass {E : Type*} [CommMonoid E] [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] : Set (ProbabilityMeasure E) :=
  closure {ρ | ∃ K : PartSize → E, IsIntervalStepMark K ∧ stepNoiseLaw K = ρ}

def circleNoise : Set (ProbabilityMeasure Circle) := noiseClass

/-- All coordinates use the same length list in the step product. -/
def torusNoise (l : ℕ) : Set (ProbabilityMeasure (Torus l)) := noiseClass

abbrev fourierMoment := ShiftLimits.MomentsSpec.fourierMoment

def torusCharacter {l : ℕ} (v : Fin l → ℤ) (z : Torus l) : Circle :=
  ∏ i : Fin l, z i ^ v i

def torusFourierMoment {l : ℕ} (ρ : ProbabilityMeasure (Torus l)) (v : Fin l → ℤ) : ℂ :=
  ∫ z, (torusCharacter v z : ℂ) ∂(ρ : Measure (Torus l))

abbrev rotateLaw := ShiftLimits.ProcessSpec.rotateLaw

def rotateTorusLaw {l : ℕ} (v : Torus l) (ρ : ProbabilityMeasure (Torus l)) :
    ProbabilityMeasure (Torus l) :=
  ρ.map (fun z => v * z)

def stabilizer (ρ : ProbabilityMeasure Circle) : Set Circle :=
  {v | rotateLaw v ρ = ρ}

def torusStabilizer {l : ℕ} (ρ : ProbabilityMeasure (Torus l)) : Set (Torus l) :=
  {v | rotateTorusLaw v ρ = ρ}

abbrev rootKernel := ShiftLimits.LiftingSpec.rootKernel
abbrev rootProcessKernel := ShiftLimits.LiftingSpec.rootProcessKernel
abbrev liftLaw := ShiftLimits.LiftingSpec.liftLaw

/-- First draw the powered word, then independently select roots at its sites. -/
def liftProcessLaw (r : ℕ+) (ν : ShiftSpec.ProcessLaw Circle) :
    ShiftSpec.ProcessLaw Circle :=
  ⟨rootProcessKernel r ∘ₘ (ν : Measure (ShiftSpec.Path Circle)), inferInstance⟩

def finiteStepSupportStatement : Prop :=
  ∀ {E : Type*} [One E] {K : PartSize → E}, IsIntervalStepMark K →
    ∀ a : ShiftLimits.ListsSpec.LengthSequence,
      (Function.mulSupport fun i : ℕ => extendMark K (a i)).Finite

def measurableExtendMarkStatement : Prop :=
  ∀ {E : Type*} [One E] [MeasurableSpace E] {K : PartSize → E},
    IsIntervalStepMark K → Measurable (extendMark K)

def measurableStepProductStatement : Prop :=
  ∀ {E : Type*} [CommMonoid E] [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    [MeasurableMul₂ E] {K : PartSize → E},
    IsIntervalStepMark K → Measurable (stepProduct K)

def torusNoiseZeroStatement : Prop :=
  torusNoise 0 = {⟨Measure.dirac (1 : Torus 0), inferInstance⟩}

abbrev PartSizeType := type_of% @PartSize
abbrev TorusType := type_of% @Torus
abbrev poissonDirichletOneType := type_of% @poissonDirichletOne
abbrev IsIntervalStepMarkType := type_of% @IsIntervalStepMark
abbrev extendMarkType := type_of% @extendMark
abbrev stepProductType := type_of% @stepProduct
abbrev stepNoiseLawType := type_of% @stepNoiseLaw
abbrev noiseClassType := type_of% @noiseClass
abbrev circleNoiseType := type_of% @circleNoise
abbrev torusNoiseType := type_of% @torusNoise
abbrev fourierMomentType := type_of% @fourierMoment
abbrev torusCharacterType := type_of% @torusCharacter
abbrev torusFourierMomentType := type_of% @torusFourierMoment
abbrev rotateLawType := type_of% @rotateLaw
abbrev rotateTorusLawType := type_of% @rotateTorusLaw
abbrev stabilizerType := type_of% @stabilizer
abbrev torusStabilizerType := type_of% @torusStabilizer
abbrev rootKernelType := type_of% @rootKernel
abbrev rootProcessKernelType := type_of% @rootProcessKernel
abbrev liftLawType := type_of% @liftLaw
abbrev liftProcessLawType := type_of% @liftProcessLaw

end

end ComplexShiftLimits.NoiseSpec
