import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Structure
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.ArcRate
import Mathlib.Probability.Distributions.Bernoulli

open MeasureTheory ProbabilityTheory

namespace ShiftLimits.DuplicatedSignsSpec

open ProcessSpec StructureSpec

noncomputable section

/-- The fair bit, used both for the signs and for the offset. -/
def fairBit : ProbabilityMeasure Bool :=
  ⟨bernoulliMeasure false true ⟨1 / 2, by constructor <;> norm_num⟩, inferInstance⟩

abbrev Sample := Bool × Path Bool

/-- Independent pairing offset and a two-sided iid sequence of signs. -/
def sampleLaw : ProbabilityMeasure Sample :=
  ⟨(fairBit : Measure Bool).prod (iid fairBit : Measure (Path Bool)), inferInstance⟩

/-- Offset false gives pairs (2k,2k+1), and offset true gives (2k−1,2k). -/
def pairIndex (o : Bool) (i : ℤ) : ℤ :=
  (i + if o then 1 else 0) / 2

def sign (b : Bool) : Circle := if b then -1 else 1

def samplePath (p : Sample) : Path Circle :=
  fun i => sign (p.2 (pairIndex p.1 i))

def law : ProcessLaw Circle := sampleLaw.map samplePath

def stationaryStatement : Prop := Stationary law

/-- A measurable readout of the original offset uses only sites strictly before i. -/
def pastReadsOffsetStatement : Prop :=
  ∀ i : ℤ, ∃ f : ({j : ℤ // j < i} → Circle) → Bool, Measurable f ∧
    ∀ᵐ p ∂(sampleLaw : Measure Sample),
      f (observedPath {j | j < i} samplePath p) = p.1

/-- The erased sign is a measurable function of the other sites. -/
def erasureStatement : Prop :=
  ∀ i : ℤ, ∃ f : ({j : ℤ // j ≠ i} → Circle) → Circle, Measurable f ∧
    ∀ᵐ x ∂(law : Measure (Path Circle)),
      f (observedPath {j | j ≠ i} id x) = x i

/-- Given either offset, a site beginning its pair is a fair sign
independent of the entire strict past for that offset. -/
def firstSignFreshStatement : Prop :=
  ∀ (o : Bool) (i : ℤ), pairIndex o (i - 1) ≠ pairIndex o i →
    IndepFun (fun x : Path Bool => x (pairIndex o i))
      (fun (x : Path Bool) (j : {j : ℤ // j < i}) => samplePath (o, x) j)
      (iid fairBit : Measure (Path Bool))

/-- No measurable rule using the strict past recovers the letter almost surely. -/
def pastInsufficientStatement : Prop :=
  ∀ (i : ℤ) (f : ({j : ℤ // j < i} → Circle) → Circle), Measurable f →
    ¬ (∀ᵐ x ∂(law : Measure (Path Circle)),
      f (observedPath {j | j < i} id x) = x i)

def arcRateStatement : Prop :=
  ∀ α : ℝ, ArcSpec.IsArcLength α →
    ArcSpec.arcEntropyRate α law = 2 * α - (2 * α) ^ 2 / 2

abbrev fairBitType := type_of% fairBit
abbrev sampleLawType := type_of% sampleLaw
abbrev pairIndexType := type_of% pairIndex
abbrev signType := type_of% sign
abbrev samplePathType := type_of% samplePath
abbrev lawType := type_of% law

end

end ShiftLimits.DuplicatedSignsSpec
