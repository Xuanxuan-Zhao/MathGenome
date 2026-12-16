import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRecords

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ShiftLimits.ProcessSpec

noncomputable section

/-- Two-sided paths. The measurable-space instance for paths is the product instance. -/
abbrev Path (E : Type*) := ℤ → E

abbrev ProcessLaw (E : Type*) [MeasurableSpace E] := ProbabilityMeasure (Path E)

def shift {E : Type*} (x : Path E) : Path E := fun i => x (i + 1)

def Stationary {E : Type*} [MeasurableSpace E] (μ : ProcessLaw E) : Prop :=
  μ.map shift = μ

/-- Words start at site zero, including the empty word if `m = 0`. -/
def word {E : Type*} (m : ℕ) (x : Path E) : Fin m → E :=
  fun i => x (i : ℕ)

def wordLaw {E : Type*} [MeasurableSpace E] (m : ℕ) (μ : ProcessLaw E) :
    ProbabilityMeasure (Fin m → E) :=
  μ.map (word m)

def finiteProjection {E : Type*} (H : Finset ℤ) (x : Path E) : H → E :=
  fun h => x h

def finiteMarginal {E : Type*} [MeasurableSpace E] (H : Finset ℤ) (μ : ProcessLaw E) :
    ProbabilityMeasure (H → E) :=
  μ.map (finiteProjection H)

def marginal {E : Type*} [MeasurableSpace E] (i : ℤ) (μ : ProcessLaw E) :
    ProbabilityMeasure E :=
  μ.map (fun x => x i)

/-- Each site of the joint path records all the coordinates at that site. -/
abbrev JointPath {ι : Type*} (E : ι → Type*) := Path (∀ a, E a)

abbrev JointLaw {ι : Type*} (E : ι → Type*) [∀ a, MeasurableSpace (E a)] :=
  ProcessLaw (∀ a, E a)

def jointPath {ι : Type*} {E : ι → Type*} (x : ∀ a, Path (E a)) : JointPath E :=
  fun i a => x a i

def componentPath {ι : Type*} {E : ι → Type*} (a : ι) (x : JointPath E) : Path (E a) :=
  fun i => x i a

def processMarginal {ι : Type*} {E : ι → Type*} [∀ a, MeasurableSpace (E a)]
    (a : ι) (μ : JointLaw E) : ProcessLaw (E a) :=
  μ.map (componentPath a)

def IsStationaryJoining {ι : Type*} {E : ι → Type*} [∀ a, MeasurableSpace (E a)]
    (μ : JointLaw E) (laws : ∀ a, ProcessLaw (E a)) : Prop :=
  Stationary μ ∧ ∀ a, processMarginal a μ = laws a

/-- Binary joint paths use the ordinary product alphabet. -/
def pairPaths {E F : Type*} (x : Path E) (y : Path F) : Path (E × F) :=
  fun i => (x i, y i)

def firstProcessMarginal {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : ProcessLaw (E × F)) : ProcessLaw E :=
  μ.map (fun x i => (x i).1)

def secondProcessMarginal {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : ProcessLaw (E × F)) : ProcessLaw F :=
  μ.map (fun x i => (x i).2)

def IsStationaryJoining₂ {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : ProcessLaw (E × F)) (ν : ProcessLaw E) (ρ : ProcessLaw F) : Prop :=
  Stationary μ ∧ firstProcessMarginal μ = ν ∧ secondProcessMarginal μ = ρ

def iid {E : Type*} [MeasurableSpace E] (ν : ProbabilityMeasure E) : ProcessLaw E :=
  ⟨Measure.infinitePi (fun _ : ℤ => (ν : Measure E)), inferInstance⟩

/-- The exponential with angle measured in turns. -/
def circleExp (t : ℝ) : Circle := Circle.exp (2 * Real.pi * t)

def rotateLaw (v : Circle) (μ : ProbabilityMeasure Circle) : ProbabilityMeasure Circle :=
  μ.map (fun z => v * z)

def circleHaar : ProbabilityMeasure Circle :=
  ⟨OrdinaryV89.AffineRecords.circleLaw, ⟨Measure.haarMeasure_self⟩⟩

/-- The sampling law of `U_N`, with the cutoff required to be positive. -/
def uniformPrefix (N : ℕ+) : ProbabilityMeasure ℕ :=
  ⟨uniformOn (Set.Icc 1 (N : ℕ)),
    isProbabilityMeasure_uniformOn (Set.finite_Icc _ _)
      (Set.nonempty_Icc.mpr N.property)⟩

def shiftedRow {E : Type*} (a : Path E) (n : ℕ) : Path E :=
  fun h => a ((n : ℤ) + h)

def empiricalLaw {E : Type*} [MeasurableSpace E] (a : Path E) (N : ℕ+) : ProcessLaw E :=
  (uniformPrefix N).map (shiftedRow a)

def empiricalWordLaw {E : Type*} [MeasurableSpace E] (a : Path E) (N : ℕ+) (m : ℕ) :
    ProbabilityMeasure (Fin m → E) :=
  wordLaw m (empiricalLaw a N)

/-- Extend a function on the positive integers by the identity at nonpositive sites. -/
def circleRow (a : ℕ+ → Circle) : Path Circle :=
  fun h => if hh : 0 < h then a ⟨h.toNat, by omega⟩ else 1

/-- The probability measure topology is the topology of bounded continuous tests. -/
def WeakConverges {Ω τ : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] (L : Filter τ) (μs : τ → ProbabilityMeasure Ω)
    (μ : ProbabilityMeasure Ω) : Prop :=
  Tendsto μs L (𝓝 μ)

/-- Rows and cutoffs are both indexed by the sequence parameter. Cutoffs need only tend
to infinity. The row at a given parameter may depend on more than the cutoff. -/
def IsShiftLimitAlong {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace (Path E)] (rows : ℕ → Path E) (N : ℕ → ℕ+) (μ : ProcessLaw E) : Prop :=
  Tendsto (fun j => (N j : ℕ)) atTop atTop ∧
    WeakConverges atTop (fun j => empiricalLaw (rows j) (N j)) μ

def IsOrdinaryShiftLimit {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace (Path E)] (a : Path E) (μ : ProcessLaw E) : Prop :=
  ∃ N : ℕ → ℕ+, IsShiftLimitAlong (fun _ => a) N μ

/-- Bounded continuous test formulation of the weak convergence interface. -/
def weakConvergesIffStatement : Prop :=
  ∀ {Ω τ : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    (L : Filter τ) (μs : τ → ProbabilityMeasure Ω) (μ : ProbabilityMeasure Ω),
    WeakConverges L μs μ ↔ ∀ f : BoundedContinuousFunction Ω ℝ,
      Tendsto (fun j => ∫ x, f x ∂(μs j : Measure Ω)) L (𝓝 (∫ x, f x ∂(μ : Measure Ω)))

set_option linter.checkUnivs false

abbrev PathType := type_of% @Path
abbrev ProcessLawType := type_of% @ProcessLaw
abbrev shiftType := type_of% @shift
abbrev StationaryType := type_of% @Stationary
abbrev wordType := type_of% @word
abbrev wordLawType := type_of% @wordLaw
abbrev finiteProjectionType := type_of% @finiteProjection
abbrev finiteMarginalType := type_of% @finiteMarginal
abbrev marginalType := type_of% @marginal
abbrev JointPathType := type_of% @JointPath
abbrev JointLawType := type_of% @JointLaw
abbrev jointPathType := type_of% @jointPath
abbrev componentPathType := type_of% @componentPath
abbrev processMarginalType := type_of% @processMarginal
abbrev IsStationaryJoiningType := type_of% @IsStationaryJoining
abbrev pairPathsType := type_of% @pairPaths
abbrev firstProcessMarginalType := type_of% @firstProcessMarginal
abbrev secondProcessMarginalType := type_of% @secondProcessMarginal
abbrev IsStationaryJoining₂Type := type_of% @IsStationaryJoining₂
abbrev iidType := type_of% @iid
abbrev circleExpType := type_of% @circleExp
abbrev rotateLawType := type_of% @rotateLaw
abbrev circleHaarType := type_of% @circleHaar
abbrev uniformPrefixType := type_of% @uniformPrefix
abbrev shiftedRowType := type_of% @shiftedRow
abbrev empiricalLawType := type_of% @empiricalLaw
abbrev empiricalWordLawType := type_of% @empiricalWordLaw
abbrev circleRowType := type_of% @circleRow
abbrev WeakConvergesType := type_of% @WeakConverges
abbrev IsShiftLimitAlongType := type_of% @IsShiftLimitAlong
abbrev IsOrdinaryShiftLimitType := type_of% @IsOrdinaryShiftLimit

end

end ShiftLimits.ProcessSpec
