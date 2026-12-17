import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Core
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ACubeData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayData

open Filter
open OrdinaryV89 (ArithmeticSequence)
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.AArrayDataSpec

noncomputable section

/-- One letter in the closed unit disk for each positive representative of the period. -/
def PeriodicWeight (d : ℕ+) : Type :=
  Set.Icc (1 : ℕ) (d : ℕ) → OrdinaryV89.K

/-- Signed lookup using the positive representative, including `d` for the zero class. -/
def weightAt {d : ℕ+} (ψ : PeriodicWeight d) (n : ℤ) : ℂ :=
  ComplexShiftLimits.Companion.ArrayDataSpec.weightAt ψ n

/-- Ordinary prefix mean with one common index and zero at nonpositive shifted inputs. -/
def weightedCorrelation {k : ℕ} {d : ℕ+} (N : ℕ) (ψ : PeriodicWeight d)
    (h : Fin k → ℤ) (v : Fin k → ArithmeticSequence) : ℂ :=
  CoreSpec.prefixAverage N fun n =>
    weightAt ψ (n : ℤ) * ∏ j, CoreSpec.signedExtension 0 (v j) ((n : ℤ) + h j)

/-- Sum over the positive integers through the real cutoff `A * N`, normalized by `N`. -/
def dilationError (N : ℕ) (v : ArithmeticSequence) (α : CoreSpec.CompletePhase)
    (c : ℕ+) (A : ℝ) : ℝ :=
  (∑ n ∈ OrdinaryV89.prefixIndices (A * (N : ℝ)),
    ‖v ((c : ℕ) * n) - (α (c : ℕ) : ℂ) * v n‖) / (N : ℝ)

/-- Each phase is fixed across rows. The dilation and cutoff multiplier are fixed in each limit. -/
def ArrayHypothesis {k : ℕ} (N : ℕ → ℕ) (v : ℕ → Fin k → ArithmeticSequence)
    (α : Fin k → CoreSpec.CompletePhase) : Prop :=
  (∀ l, 0 < N l) ∧ Tendsto N atTop atTop ∧
    (∀ l j (n : ℕ), 0 < n → ‖v l j n‖ ≤ 1) ∧
    ∀ (j : Fin k) (c : ℕ+) (A : ℝ), 0 < A →
      Tendsto (fun l => dilationError (N l) (v l j) (α j) c A) atTop (𝓝 0)

def TransferHypotheses {k : ℕ} (N : ℕ → ℕ) (h : Fin k → ℤ)
    (v : ℕ → Fin k → ArithmeticSequence) (α : Fin k → CoreSpec.CompletePhase) : Prop :=
  2 ≤ k ∧ Function.Injective h ∧ ArrayHypothesis N v α

def firstSite {k : ℕ} (hk : 2 ≤ k) : Fin k :=
  ⟨0, by omega⟩

/-- Average of the order-`s` length-`m` norms at starts `1,…,4BN`. -/
def windowAverage (s m B N : ℕ) (b : ArithmeticSequence) : ℝ :=
  CoreSpec.prefixAverage (4 * B * N) fun u => ACubeDataSpec.aValue s m b (u : ℤ)

def firstWindowAverage {k : ℕ} (hk : 2 ≤ k) (m B N : ℕ)
    (v : Fin k → ArithmeticSequence) : ℝ :=
  windowAverage k m B N (v (firstSite hk))

abbrev periodicWeightType := type_of% @PeriodicWeight
abbrev weightAtType := type_of% @weightAt
abbrev weightedCorrelationType := type_of% @weightedCorrelation
abbrev dilationErrorType := type_of% @dilationError
abbrev arrayHypothesisType := type_of% @ArrayHypothesis
abbrev transferHypothesesType := type_of% @TransferHypotheses
abbrev firstSiteType := type_of% @firstSite
abbrev windowAverageType := type_of% @windowAverage
abbrev firstWindowAverageType := type_of% @firstWindowAverage

def weightAtPeriodicStatement : Prop :=
  ∀ {d : ℕ+} (ψ : PeriodicWeight d), Function.Periodic (weightAt ψ) ((d : ℕ) : ℤ)

def weightAtZeroStatement : Prop :=
  ∀ {d : ℕ+} (ψ : PeriodicWeight d),
    weightAt ψ 0 = (ψ ⟨(d : ℕ), d.property, le_rfl⟩ : ℂ)

def weightAtRepresentativeStatement : Prop :=
  ∀ {d : ℕ+} (ψ : PeriodicWeight d) (r : Set.Icc (1 : ℕ) (d : ℕ)),
    weightAt ψ (r.val : ℤ) = (ψ r : ℂ)

def normWeightAtLeOneStatement : Prop :=
  ∀ {d : ℕ+} (ψ : PeriodicWeight d) (n : ℤ), ‖weightAt ψ n‖ ≤ 1

def existsUniquePeriodicWeightStatement : Prop :=
  ∀ {d : ℕ+} (w : ℤ → ℂ), Function.Periodic w ((d : ℕ) : ℤ) →
    (∀ n, ‖w n‖ ≤ 1) → ∃! ψ : PeriodicWeight d, weightAt ψ = w

def memPrefixIndicesStatement : Prop :=
  ∀ (X : ℝ) (n : ℕ), n ∈ OrdinaryV89.prefixIndices X ↔ 0 < n ∧ (n : ℝ) ≤ X

end

end ArithmeticShiftLaws.AArrayDataSpec
