import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Process
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.ShiftSpec

noncomputable section

abbrev Positive := ℕ+
abbrev Phase := ShiftLimits.Phase
abbrev ofPrimeValues := ShiftLimits.Phase.ofPrimeValues
abbrev twist := ShiftLimits.Phase.twist
abbrev delta := ShiftLimits.Phase.delta

/-- Multiplicativity on coprime positive arguments, including the zero function. -/
def IsMultiplicative {E : Type*} [Mul E] (f : Positive → E) : Prop :=
  ∀ m n : Positive, Nat.Coprime (m : ℕ) (n : ℕ) → f (m * n) = f m * f n

/-- Complete multiplicativity on positive arguments. -/
def IsCompletelyMultiplicative {E : Type*} [Mul E] (f : Positive → E) : Prop :=
  ∀ m n : Positive, f (m * n) = f m * f n

abbrev Path := ShiftLimits.ProcessSpec.Path
abbrev ProcessLaw := ShiftLimits.ProcessSpec.ProcessLaw
abbrev shift := @ShiftLimits.ProcessSpec.shift
abbrev uniformPrefix := ShiftLimits.ProcessSpec.uniformPrefix
abbrev empiricalLaw := @ShiftLimits.ProcessSpec.empiricalLaw
abbrev JointPath := @ShiftLimits.ProcessSpec.JointPath
abbrev JointLaw := @ShiftLimits.ProcessSpec.JointLaw
abbrev componentPath := @ShiftLimits.ProcessSpec.componentPath
abbrev processMarginal := @ShiftLimits.ProcessSpec.processMarginal

/-- Canonical extension to signed arguments for ordinary shift laws. -/
def extend {E : Type*} [One E] (f : Positive → E) : Path E :=
  fun h => if hh : 0 < h then f ⟨h.toNat, by omega⟩ else 1

/-- One row for a tuple of arithmetic functions. Specialize the index to
`Fin s` for an `s`-tuple. -/
def jointRow {ι : Type*} {E : ι → Type*} [∀ a, One (E a)]
    (f : ∀ a, Positive → E a) : JointPath E :=
  ShiftLimits.ProcessSpec.jointPath (fun a => extend (f a))

/-- Weak convergence along the given cutoffs, with possibly varying rows. -/
abbrev IsShiftLimitAlong := @ShiftLimits.ProcessSpec.IsShiftLimitAlong

/-- Weak convergence along the given cutoffs for one fixed arithmetic function.
Taking the alphabet to be a finite product handles one fixed tuple. -/
def IsOrdinaryShiftLimitAlong {E : Type*} [One E] [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace (Path E)] (f : Positive → E) (N : ℕ → Positive)
    (μ : ProcessLaw E) : Prop :=
  IsShiftLimitAlong (fun _ => extend f) N μ

/-- Weak convergence through all positive cutoffs for one fixed row. -/
def IsFullShiftLimit {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace (Path E)] (a : Path E) (μ : ProcessLaw E) : Prop :=
  Tendsto (empiricalLaw a) atTop (𝓝 μ)

/-- The cluster points along sequences of positive cutoffs tending to infinity. -/
def cutoffClusterSet {E : Type*} [TopologicalSpace E]
    (x : Positive → E) : Set E :=
  {y | ∃ N : ℕ → Positive, Tendsto (fun j => (N j : ℕ)) atTop atTop ∧
    Tendsto (fun j => x (N j)) atTop (𝓝 y)}

/-- The set of ordinary shift limits of a fixed row. -/
def shiftLimitSet {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace (Path E)] (a : Path E) : Set (ProcessLaw E) :=
  cutoffClusterSet (empiricalLaw a)

/-- Joint law of the starting residue, rescaled starting position and observed path. -/
abbrev MarkedLaw (E : Type*) [MeasurableSpace E] :=
  ProbabilityMeasure (OrdinaryV89.ProfiniteInt × ℝ × Path E)

/-- A single draw from the prefix supplies all sites and coordinates, the
diagonally embedded integer and the rescaled position. -/
def markedEmpiricalLaw {E : Type*} [MeasurableSpace E] (a : Path E)
    (N : Positive) : MarkedLaw E :=
  (uniformPrefix N).map fun n : ℕ =>
    ((n : OrdinaryV89.ProfiniteInt), (n : ℝ) / ((N : ℕ) : ℝ),
      ShiftLimits.ProcessSpec.shiftedRow a n)

/-- Weak convergence when the actual residues and rescaled position are retained. -/
def IsMarkedShiftLimitAlong {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace (OrdinaryV89.ProfiniteInt × ℝ × Path E)]
    (rows : ℕ → Path E) (N : ℕ → Positive) (μ : MarkedLaw E) : Prop :=
  Tendsto (fun j => (N j : ℕ)) atTop atTop ∧
    Tendsto (fun j => markedEmpiricalLaw (rows j) (N j)) atTop (𝓝 μ)

def phaseExtensionStatement : Prop :=
  ∀ v : Phase, extend (fun n : Positive => v (n : ℕ)) = v.circleExtend

def jointExtensionStatement : Prop :=
  ∀ {ι : Type*} {E : ι → Type*} [∀ a, One (E a)] (f : ∀ a, Positive → E a),
    jointRow f = extend (fun n a => f a n)

def jointMarginalStatement : Prop :=
  ∀ {ι : Type*} {E : ι → Type*} [∀ a, One (E a)] [∀ a, MeasurableSpace (E a)]
    (f : ∀ a, Positive → E a) (N : Positive) (a : ι),
    processMarginal a (empiricalLaw (jointRow f) N) = empiricalLaw (extend (f a)) N

def markedMarginalStatement : Prop :=
  ∀ {E : Type*} [MeasurableSpace E] (a : Path E) (N : Positive),
    (markedEmpiricalLaw a N).map (fun x => x.2.2) = empiricalLaw a N

abbrev PositiveType := type_of% @Positive
abbrev PhaseType := type_of% @Phase
abbrev ofPrimeValuesType := type_of% @ofPrimeValues
abbrev twistType := type_of% @twist
abbrev deltaType := type_of% @delta
abbrev IsMultiplicativeType := type_of% @IsMultiplicative
abbrev IsCompletelyMultiplicativeType := type_of% @IsCompletelyMultiplicative
abbrev PathType := type_of% @Path
abbrev ProcessLawType := type_of% @ProcessLaw
abbrev shiftType := type_of% @shift
abbrev uniformPrefixType := type_of% @uniformPrefix
abbrev empiricalLawType := type_of% @empiricalLaw
abbrev JointPathType := type_of% @JointPath
abbrev JointLawType := type_of% @JointLaw
abbrev componentPathType := type_of% @componentPath
abbrev processMarginalType := type_of% @processMarginal
abbrev extendType := type_of% @extend
abbrev jointRowType := type_of% @jointRow
abbrev IsShiftLimitAlongType := type_of% @IsShiftLimitAlong
abbrev IsOrdinaryShiftLimitAlongType := type_of% @IsOrdinaryShiftLimitAlong
abbrev IsFullShiftLimitType := type_of% @IsFullShiftLimit
abbrev cutoffClusterSetType := type_of% @cutoffClusterSet
abbrev shiftLimitSetType := type_of% @shiftLimitSet
abbrev MarkedLawType := type_of% @MarkedLaw
abbrev markedEmpiricalLawType := type_of% @markedEmpiricalLaw
abbrev IsMarkedShiftLimitAlongType := type_of% @IsMarkedShiftLimitAlong

end
end ComplexShiftLimits.ShiftSpec
