import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Core
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Residues
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift

open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.ShiftLawSpec

noncomputable section

abbrev Path := ShiftLimits.ProcessSpec.Path
abbrev ProcessLaw := ShiftLimits.ProcessSpec.ProcessLaw
abbrev Stationary := @ShiftLimits.ProcessSpec.Stationary
abbrev MarkedLaw := ComplexShiftLimits.ShiftSpec.MarkedLaw

/-- Weak convergence along the given positive cutoffs, with a row at each index. -/
def IsPrefixLimitAlong {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] (N : ℕ → ℕ+) (laws : ℕ → ProbabilityMeasure E)
    (μ : ProbabilityMeasure E) : Prop :=
  Tendsto (fun i => (N i : ℕ)) atTop atTop ∧ Tendsto laws atTop (𝓝 μ)

/-- A subsequential limit of the laws on the chosen cutoff sequence. -/
def IsPrefixLimit {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] (N : ℕ → ℕ+) (laws : ℕ → ProbabilityMeasure E)
    (μ : ProbabilityMeasure E) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsPrefixLimitAlong (N ∘ φ) (laws ∘ φ) μ

/-- The law of the two-sided shifts of a positive-integer row with a fixed default. -/
def ordinaryEmpiricalLaw {E : Type*} [MeasurableSpace E]
    (default : E) (row : ℕ → E) (N : ℕ+) : ProcessLaw E :=
  ShiftLimits.ProcessSpec.empiricalLaw (CoreSpec.signedExtension default row) N

def IsOrdinaryShiftLimitAlong {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace (Path E)] (default : E) (rows : ℕ → ℕ → E)
    (N : ℕ → ℕ+) (μ : ProcessLaw E) : Prop :=
  IsPrefixLimitAlong N (fun i => ordinaryEmpiricalLaw default (rows i) (N i)) μ

def IsOrdinaryShiftLimit {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace (Path E)] (default : E) (rows : ℕ → ℕ → E)
    (N : ℕ → ℕ+) (μ : ProcessLaw E) : Prop :=
  IsPrefixLimit N (fun i => ordinaryEmpiricalLaw default (rows i) (N i)) μ

/-- A single prefix draw supplies every component, including for a countable product. -/
def jointEmpiricalLaw {ι : Type*} {E : ι → Type*} [∀ k, MeasurableSpace (E k)]
    (default : ∀ k, E k) (rows : ∀ k, ℕ → E k) (N : ℕ+) :
    ProcessLaw (∀ k, E k) :=
  ordinaryEmpiricalLaw default (fun n k => rows k n) N

def IsJointShiftLimit {ι : Type*} {E : ι → Type*}
    [∀ k, MeasurableSpace (E k)] [∀ k, TopologicalSpace (E k)]
    [OpensMeasurableSpace (Path (∀ k, E k))]
    (default : ∀ k, E k) (rows : ℕ → ∀ k, ℕ → E k)
    (N : ℕ → ℕ+) (μ : ProcessLaw (∀ k, E k)) : Prop :=
  IsPrefixLimit N (fun i => jointEmpiricalLaw default (rows i) (N i)) μ

/-- The centre residue and rescaled centre are recorded with the whole path. -/
def markedEmpiricalLaw {E : Type*} [MeasurableSpace E]
    (default : E) (row : ℕ → E) (N : ℕ+) : MarkedLaw E :=
  ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw (CoreSpec.signedExtension default row) N

def IsMarkedShiftLimit {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace (ResidueSpecs.profiniteIntValue × ℝ × Path E)]
    (default : E) (rows : ℕ → ℕ → E) (N : ℕ → ℕ+) (μ : MarkedLaw E) : Prop :=
  IsPrefixLimit N (fun i => markedEmpiricalLaw default (rows i) (N i)) μ

/-- Each site records the residue and position of the same integer used to read the row. -/
def expandedMarkedEmpiricalLaw {E : Type*} [MeasurableSpace E]
    (default : E) (row : ℕ → E) (N : ℕ+) :
    ProcessLaw (ResidueSpecs.profiniteIntValue × ℝ × E) :=
  ShiftLimits.ProcessSpec.empiricalLaw
    (fun z : ℤ => (ResidueSpecs.diagonalValue z, (z : ℝ) / (N : ℕ),
      CoreSpec.signedExtension default row z)) N

def IsExpandedMarkedShiftLimit {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace (Path (ResidueSpecs.profiniteIntValue × ℝ × E))]
    (default : E) (rows : ℕ → ℕ → E) (N : ℕ → ℕ+)
    (μ : ProcessLaw (ResidueSpecs.profiniteIntValue × ℝ × E)) : Prop :=
  IsPrefixLimit N (fun i => expandedMarkedEmpiricalLaw default (rows i) (N i)) μ

/-- On positive arguments, retain the divided reading only if the original divisor divides. -/
def divisibilityLift {E : Type*} [Zero E] (d : ℕ+) (row : ℕ → E) (n : ℕ) : E :=
  if (d : ℕ) ∣ n then row (n / (d : ℕ)) else 0

/-- A positive slope and its offset in the half-open interval from zero to the slope. -/
abbrev AffineForm := Σ a : ℕ+, Fin (a : ℕ)

def affineArgument (ab : AffineForm) (z : ℤ) : ℤ :=
  ((ab.1 : ℕ) : ℤ) * z + ((ab.2 : ℕ) : ℤ)

def rationalPosition (j : ℤ) (ab : AffineForm) : ℚ :=
  (j : ℚ) + ((ab.2 : ℕ) : ℚ) / ((ab.1 : ℕ) : ℚ)

/-- The coordinates at rational position q retain their original affine forms. -/
abbrev AffineSite (q : ℚ) := {s : ℤ × AffineForm // rationalPosition s.1 s.2 = q}

def affineReading {E : Type*} [Zero E] (default : E) (row : ℕ → E)
    (ab : AffineForm) (d : ℕ+) (z : ℤ) : E :=
  CoreSpec.signedExtension default (divisibilityLift d row) (affineArgument ab z)

def affineEmpiricalLaw {E : Type*} [Zero E] [MeasurableSpace E]
    (default : E) (row : ℕ → E) (N : ℕ+) : ProcessLaw (AffineForm → ℕ+ → E) :=
  ShiftLimits.ProcessSpec.empiricalLaw
    (fun z ab d => affineReading default row ab d z) N

/-- Reindex the same readings by rational position, preserving every divisor at that site. -/
def groupAffinePath {E : Type*} (x : Path (AffineForm → ℕ+ → E))
    (q : ℚ) (s : AffineSite q) (d : ℕ+) : E :=
  x s.val.1 s.val.2 d

def groupedAffineEmpiricalLaw {E : Type*} [Zero E] [MeasurableSpace E]
    (default : E) (row : ℕ → E) (N : ℕ+) : ProbabilityMeasure (∀ q : ℚ, AffineSite q → ℕ+ → E) :=
  (affineEmpiricalLaw default row N).map groupAffinePath

def IsAffineShiftLimit {E : Type*} [Zero E] [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace (Path (AffineForm → ℕ+ → E))]
    (default : E) (rows : ℕ → ℕ → E) (N : ℕ → ℕ+)
    (μ : ProcessLaw (AffineForm → ℕ+ → E)) : Prop :=
  IsPrefixLimit N (fun i => affineEmpiricalLaw default (rows i) (N i)) μ

def IsGroupedAffineShiftLimit {E : Type*} [Zero E] [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace (∀ q : ℚ, AffineSite q → ℕ+ → E)]
    (default : E) (rows : ℕ → ℕ → E) (N : ℕ → ℕ+)
    (μ : ProbabilityMeasure (∀ q : ℚ, AffineSite q → ℕ+ → E)) : Prop :=
  IsPrefixLimit N (fun i => groupedAffineEmpiricalLaw default (rows i) (N i)) μ

def measurableGroupAffinePathStatement.{u} : Prop :=
  ∀ {E : Type u} [MeasurableSpace E],
    Measurable (groupAffinePath (E := E))

def continuousGroupAffinePathStatement.{u} : Prop :=
  ∀ {E : Type u} [TopologicalSpace E],
    Continuous (groupAffinePath (E := E))

set_option linter.checkUnivs false

abbrev PathType := type_of% @Path
abbrev ProcessLawType := type_of% @ProcessLaw
abbrev StationaryType := type_of% @Stationary
abbrev MarkedLawType := type_of% @MarkedLaw
abbrev IsPrefixLimitAlongType := type_of% @IsPrefixLimitAlong
abbrev IsPrefixLimitType := type_of% @IsPrefixLimit
abbrev ordinaryEmpiricalLawType := type_of% @ordinaryEmpiricalLaw
abbrev IsOrdinaryShiftLimitAlongType := type_of% @IsOrdinaryShiftLimitAlong
abbrev IsOrdinaryShiftLimitType := type_of% @IsOrdinaryShiftLimit
abbrev jointEmpiricalLawType := type_of% @jointEmpiricalLaw
abbrev IsJointShiftLimitType := type_of% @IsJointShiftLimit
abbrev markedEmpiricalLawType := type_of% @markedEmpiricalLaw
abbrev IsMarkedShiftLimitType := type_of% @IsMarkedShiftLimit
abbrev expandedMarkedEmpiricalLawType := type_of% @expandedMarkedEmpiricalLaw
abbrev IsExpandedMarkedShiftLimitType := type_of% @IsExpandedMarkedShiftLimit
abbrev divisibilityLiftType := type_of% @divisibilityLift
abbrev AffineFormType := type_of% @AffineForm
abbrev affineArgumentType := type_of% @affineArgument
abbrev rationalPositionType := type_of% @rationalPosition
abbrev AffineSiteType := type_of% @AffineSite
abbrev affineReadingType := type_of% @affineReading
abbrev affineEmpiricalLawType := type_of% @affineEmpiricalLaw
abbrev groupAffinePathType := type_of% @groupAffinePath
abbrev groupedAffineEmpiricalLawType := type_of% @groupedAffineEmpiricalLaw
abbrev IsAffineShiftLimitType := type_of% @IsAffineShiftLimit

abbrev IsGroupedAffineShiftLimitType := type_of% @IsGroupedAffineShiftLimit

end

end ArithmeticShiftLaws.ShiftLawSpec
