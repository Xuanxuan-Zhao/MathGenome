import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayData
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.VaryingRecords
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineActions

open Filter MeasureTheory
open scoped BoundedContinuousFunction ComplexConjugate ENNReal Topology

namespace ComplexShiftLimits.Companion.ArrayRecordsSpec

open OrdinaryV89 (ArithmeticSequence OneBounded zeroExtend prefixIndices)
open OrdinaryV89.AffineRecords
open OrdinaryV89.AffineMarginalsSpec (project marginalLaw)
open OrdinaryV89.AffineWeakSpec (cutoff)

noncomputable section

variable {k : ℕ}

/-- Only the fixed multipliers are represented by completely multiplicative factors. -/
def multiplierFactors (hk : 2 ≤ k) (α : Fin k → ShiftSpec.Phase) : Factors k :=
  ShiftLimits.VaryingRecordsSpec.factorsOfPhases hk α

/-- Record one integer and its independent phase variables for a one-bounded row. -/
def sample (α : Fin k → ShiftSpec.Phase) (v : Fin k → ArithmeticSequence)
    (hv : ∀ j, OneBounded (v j)) (N : ℝ) (n : ℕ) (ζ : Phases k) : Record k :=
  (compactify (Real.toNNReal ((n : ℝ) / (4 * N))), (n : OrdinaryV89.ProfiniteInt), ζ,
    fun j a b =>
      ⟨(ζ j : ℂ) * conj (α j (a : ℕ) : ℂ) *
          zeroExtend (v j) ((a : ℕ) * (n : ℤ) + b), by
        change ‖(ζ j : ℂ) * conj (α j (a : ℕ) : ℂ) *
          zeroExtend (v j) ((a : ℕ) * (n : ℤ) + b)‖ ≤ 1
        rw [norm_mul, norm_mul, Circle.norm_coe, Complex.norm_conj, Circle.norm_coe,
          one_mul, one_mul]
        unfold zeroExtend LocalUniformity.zeroExtend
        split_ifs with h
        · exact hv j _ (by omega)
        · simp⟩)

/-- Uniform sampling on the positive integer prefix up to `4 * t * N`, with
independent Haar phases. The measure is a probability when the prefix is nonempty. -/
def finiteLaw (α : Fin k → ShiftSpec.Phase) (v : Fin k → ArithmeticSequence)
    (hv : ∀ j, OneBounded (v j)) (N t : ℝ) : Measure (Record k) :=
  Measure.map (fun p : ℕ × Phases k => sample α v hv N p.1 p.2)
    ((ProbabilityTheory.uniformOn (↑(prefixIndices (4 * t * N)) : Set ℕ)).prod (phaseLaw k))

/-- The row and the cutoff carry the same array index. -/
def rowLaw (α : Fin k → ShiftSpec.Phase) (v : ℕ → Fin k → ArithmeticSequence)
    (hv : ∀ l j, OneBounded (v l j)) (N : ℕ → ℕ) (l : ℕ) (t : ℝ) :
    Measure (Record k) :=
  finiteLaw α (v l) (hv l) (N l : ℝ) t

def ConvergesAt (α : Fin k → ShiftSpec.Phase) (v : ℕ → Fin k → ArithmeticSequence)
    (hv : ∀ l j, OneBounded (v l j)) (N : ℕ → ℕ) (t : ℝ) (μ : Measure (Record k)) : Prop :=
  ∀ f : Record k →ᵇ ℝ,
    Tendsto (fun l => ∫ y, f y ∂rowLaw α v hv N l t) atTop (𝓝 (∫ y, f y ∂μ))

/-- Simultaneous weak limits and restriction consistency on a single array
and cutoff sequence. A subsequence reindexes both sequences by the same map. -/
structure PrefixLimits (α : Fin k → ShiftSpec.Phase) (v : ℕ → Fin k → ArithmeticSequence)
    (hv : ∀ l j, OneBounded (v l j)) (N : ℕ → ℕ)
    (M : ℝ → ProbabilityMeasure (Record k)) : Prop where
  converges : ∀ t : ℝ, 0 < t → ConvergesAt α v hv N t (M t : Measure (Record k))
  marginal : ∀ t : ℝ, 0 < t →
    (M t : Measure (Record k)).map project = marginalLaw k t
  positive_time : ∀ t : ℝ, 0 < t →
    ∀ᵐ y ∂(M t : Measure (Record k)), y ∈ positiveTime
  null_frontier : ∀ t : ℝ, 0 < t → ∀ s : ℝ,
    (M t : Measure (Record k)) (frontier (cutoff s)) = 0
  restrict_eq : ∀ s t : ℝ, 0 < s → s ≤ t →
    (M t : Measure (Record k)).restrict (cutoff s) =
      ENNReal.ofReal (s / t) • (M s : Measure (Record k))
  restricted_convergence : ∀ s t : ℝ, 0 < s → s ≤ t → ∀ f : Record k →ᵇ ℝ,
    Tendsto (fun l => ∫ y in cutoff s, f y ∂rowLaw α v hv N l t) atTop
      (𝓝 (∫ y in cutoff s, f y ∂(M t : Measure (Record k))))

abbrev shiftBy := @OrdinaryV89.AffineRecords.shiftBy
abbrev shift := @OrdinaryV89.AffineRecords.shift

def dilate (hk : 2 ≤ k) (α : Fin k → ShiftSpec.Phase) (c : ℕ+) : Record k → Record k :=
  OrdinaryV89.AffineRecords.dilate (multiplierFactors hk α) c

/-- The inverse candidate on the divisibility class of `c`.
Its ambient extension supports testing against conditioned measures. -/
def reverseDilation (hk : 2 ≤ k) (α : Fin k → ShiftSpec.Phase) (c : ℕ+) :
    Record k → Record k :=
  OrdinaryV89.AffineRecords.reverseDilation (multiplierFactors hk α) c

def measurableSampleStatement : Prop :=
  ∀ {k : ℕ} (α : Fin k → ShiftSpec.Phase) (v : Fin k → ArithmeticSequence)
    (hv : ∀ j, OneBounded (v j)) (N : ℝ),
    Measurable (fun p : ℕ × Phases k => sample α v hv N p.1 p.2)

def finiteLawProbabilityStatement : Prop :=
  ∀ {k : ℕ} (α : Fin k → ShiftSpec.Phase) (v : Fin k → ArithmeticSequence)
    (hv : ∀ j, OneBounded (v j)) (N t : ℝ), 1 ≤ 4 * t * N →
    IsProbabilityMeasure (finiteLaw α v hv N t)

abbrev multiplierFactorsType := type_of% @multiplierFactors
abbrev sampleType := type_of% @sample
abbrev finiteLawType := type_of% @finiteLaw
abbrev rowLawType := type_of% @rowLaw
abbrev convergesAtType := type_of% @ConvergesAt
abbrev prefixLimitsType := type_of% @PrefixLimits
def prefixLimitsValue : prefixLimitsType := @PrefixLimits
abbrev shiftByType := type_of% @shiftBy
abbrev shiftType := type_of% @shift
abbrev dilateType := type_of% @dilate
abbrev reverseDilationType := type_of% @reverseDilation

end

end ComplexShiftLimits.Companion.ArrayRecordsSpec
