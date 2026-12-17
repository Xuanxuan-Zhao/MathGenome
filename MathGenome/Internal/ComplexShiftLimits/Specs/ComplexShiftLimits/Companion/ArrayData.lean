import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CubeWindows
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRecords

open Filter
open OrdinaryV89 (ArithmeticSequence)
open scoped BigOperators Topology

namespace ComplexShiftLimits.Companion.ArrayDataSpec

noncomputable section

/-- A disk-valued word on the positive representatives of residues modulo `d`. -/
def PeriodicWeight (d : ℕ+) : Type :=
  Set.Icc (1 : ℕ) (d : ℕ) → OrdinaryV89.K

/-- Evaluate the word at a signed integer, using `d` for the zero class. -/
def weightAt {d : ℕ+} (ψ : PeriodicWeight d) (n : ℤ) : ℂ :=
  letI : NeZero (d : ℕ) := ⟨d.property.ne'⟩
  let r : ZMod (d : ℕ) := n
  ψ ⟨OrdinaryV89.AffineRecords.positiveRepresentative d r, by
    have hr := ZMod.val_lt r
    change 1 ≤ OrdinaryV89.AffineRecords.positiveRepresentative d r ∧
      OrdinaryV89.AffineRecords.positiveRepresentative d r ≤ (d : ℕ)
    unfold OrdinaryV89.AffineRecords.positiveRepresentative
    split <;> omega⟩

/-- The correlation at the original cutoff, with signed shifts and zero extension. -/
def weightedCorrelation {k : ℕ} {d : ℕ+} (N : ℕ) (ψ : PeriodicWeight d)
    (h : Fin k → ℤ) (v : Fin k → ArithmeticSequence) : ℂ :=
  (∑ n ∈ Finset.Icc 1 N,
    weightAt ψ (n : ℤ) * ∏ j, OrdinaryV89.zeroExtend (v j) ((n : ℤ) + h j)) / (N : ℂ)

/-- Mean error for a fixed dilation over the positive integers up to `A * N`. -/
def dilationError (N : ℕ) (v : ArithmeticSequence) (α : ShiftSpec.Phase)
    (c : ℕ+) (A : ℝ) : ℝ :=
  (∑ n ∈ OrdinaryV89.prefixIndices (A * (N : ℝ)),
    ‖v ((c : ℕ) * n) - (α (c : ℕ) : ℂ) * v n‖) / (N : ℝ)

/-- The cutoff sequence and the dilation hypothesis for all sites of the array. -/
def ArrayHypothesis {k : ℕ} (N : ℕ → ℕ) (v : ℕ → Fin k → ArithmeticSequence)
    (α : Fin k → ShiftSpec.Phase) : Prop :=
  (∀ l, 0 < N l) ∧ Tendsto N atTop atTop ∧
    (∀ l j, OrdinaryV89.OneBounded (v l j)) ∧
    ∀ (j : Fin k) (c : ℕ+) (A : ℝ), 0 < A →
      Tendsto (fun l => dilationError (N l) (v l j) (α j) c A) atTop (𝓝 0)

/-- The array and site hypotheses of the transfer theorem. -/
def TransferHypotheses {k : ℕ} (N : ℕ → ℕ) (h : Fin k → ℤ)
    (v : ℕ → Fin k → ArithmeticSequence) (α : Fin k → ShiftSpec.Phase) : Prop :=
  2 ≤ k ∧ Function.Injective h ∧ ArrayHypothesis N v α

/-- The distinguished first site in a row with at least two sites. -/
def firstSite {k : ℕ} (hk : 2 ≤ k) : Fin k :=
  ⟨0, by omega⟩

/-- The order-`s`, length-`m` window statistic over the prefix of length `4 * B * N`. -/
def windowAverage (s m B N : ℕ) (b : ArithmeticSequence) : ℝ :=
  (∑ u ∈ Finset.Icc 1 (4 * B * N), CubeWindowsSpec.aValue s m b u) /
    ((4 * B * N : ℕ) : ℝ)

/-- The window statistic for the distinguished site, at order equal to the number of sites. -/
def firstWindowAverage {k : ℕ} (hk : 2 ≤ k) (m B N : ℕ)
    (v : Fin k → ArithmeticSequence) : ℝ :=
  windowAverage k m B N (v (firstSite hk))

def weightAtPeriodicStatement : Prop :=
  ∀ {d : ℕ+} (ψ : PeriodicWeight d), Function.Periodic (weightAt ψ) ((d : ℕ) : ℤ)

def weightAtZeroStatement : Prop :=
  ∀ {d : ℕ+} (ψ : PeriodicWeight d),
    weightAt ψ 0 = (ψ ⟨(d : ℕ), d.property, le_rfl⟩ : ℂ)

abbrev periodicWeightType := type_of% @PeriodicWeight
abbrev weightAtType := type_of% @weightAt
abbrev weightedCorrelationType := type_of% @weightedCorrelation
abbrev dilationErrorType := type_of% @dilationError
abbrev arrayHypothesisType := type_of% @ArrayHypothesis
abbrev transferHypothesesType := type_of% @TransferHypotheses
abbrev firstSiteType := type_of% @firstSite
abbrev windowAverageType := type_of% @windowAverage
abbrev firstWindowAverageType := type_of% @firstWindowAverage

end

end ComplexShiftLimits.Companion.ArrayDataSpec
