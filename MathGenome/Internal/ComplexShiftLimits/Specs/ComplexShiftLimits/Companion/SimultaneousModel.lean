import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.AnalyticData
import Mathlib.Order.LiminfLimsup

open Filter LocalUniformity
open scoped BigOperators Topology

namespace ComplexShiftLimits.Companion.SimultaneousModelSpec

open AnalyticDataSpec

noncomputable section

/-- The normalized mean of the remainder's length-`m` norms at the integer starts
in the dyadic interval. Its number of starts is `X`. -/
def integerMean (select : TieRule) (s m X : ℕ) (f : ShiftSpec.Phase) : ℝ :=
  (∑ u ∈ Finset.Ioc X (2 * X), CubeWindowsSpec.aValue s m
    (remainder f.toArithmeticSequence X (select f X)) u) / (X : ℝ)

/-- The supremum over phases precedes the upper limit in the scale. -/
def error (select : TieRule) (s m : ℕ) : ℝ :=
  limsup (fun X : ℕ => ⨆ f : ShiftSpec.Phase, integerMean select s m X f) atTop

abbrev errorType := TieRule → ℕ → ℕ → ℝ

def tieRuleExistsStatement : Prop := AnalyticDataSpec.tieRuleExistsStatement

/-- At each large scale the same selected pair defines a phase model on all positive
integers. The rough prime prescription uses the original character. -/
def selectedModelStatement : Prop :=
  ∀ (select : TieRule), IsTieRule select →
    ∀ (f : ShiftSpec.Phase) (X : ℝ), ModelSpec.LargeScale X →
      let a := select f X
      AdmissiblePair X a ∧
        ∃ g : ShiftSpec.Phase,
          (∀ n : ℕ, 0 < n → g.toArithmeticSequence n = model f.toArithmeticSequence X a n) ∧
          ∀ p : ℕ, p.Prime →
            g.toArithmeticSequence p =
              if (p : ℝ) ≤ roughCutoff X then f.toArithmeticSequence p
              else characterTwist a.xi.character a.tau p

def coefficientBoundStatement : Prop :=
  ∀ (select : TieRule), IsTieRule select → ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℝ, ∀ (X : ℝ) (f : ShiftSpec.Phase), X₀ ≤ X →
      ‖coefficient f.toArithmeticSequence X (select f X)‖ ≤ 1 + ε

def meanBoundStatement : Prop :=
  ∀ (select : TieRule), IsTieRule select → ∀ s : ℕ, 2 ≤ s → ∀ ε : ℝ, 0 < ε →
    ∃ X₀ H₀ : ℝ, ∀ (X H : ℝ) (f : ShiftSpec.Phase),
      X₀ ≤ X → H₀ ≤ H → 0 < H → H ≤ X →
      |meanLocalGowers s (remainder f.toArithmeticSequence X (select f X)) X H| < ε

def meanAlongSequencesStatement : Prop :=
  ∀ (select : TieRule), IsTieRule select → ∀ s : ℕ, 2 ≤ s →
    ∀ X H : ℕ → ℝ, Tendsto X atTop atTop → Tendsto H atTop atTop →
      (∀ᶠ j in atTop, H j ≤ X j) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ f : ShiftSpec.Phase,
        |meanLocalGowers s (remainder f.toArithmeticSequence (X j) (select f (X j)))
          (X j) (H j)| < ε

def roughBoundStatement : Prop :=
  ∀ (select : TieRule), IsTieRule select → ∀ δ : ℝ, 0 < δ →
    ∃ K X₀ : ℝ, 0 < K ∧ ∀ (X : ℝ) (f : ShiftSpec.Phase), X₀ ≤ X →
      δ ≤ ‖coefficient f.toArithmeticSequence X (select f X)‖ →
      roughDistance X f.toArithmeticSequence (select f X) ≤ K

/-- A uniform eventual assertion along every diverging lower cutoff yields independent
thresholds for the scale and length. It suffices to test nondecreasing cutoffs. -/
def staircaseStatement : Prop :=
  ∀ P : ℝ → ℝ → Prop,
    (∀ L : ℝ → ℝ, Monotone L → Tendsto L atTop atTop →
      ∀ᶠ X in atTop, ∀ H : ℝ, L X ≤ H → 0 < H → H ≤ X → P X H) →
    ∃ X₀ H₀ : ℝ, ∀ X H : ℝ, X₀ ≤ X → H₀ ≤ H → 0 < H → H ≤ X → P X H

def integerMeanEqStatement : Prop :=
  ∀ (select : TieRule) (s m X : ℕ) (f : ShiftSpec.Phase),
    integerMean select s m X f =
      meanLocalGowers s (remainder f.toArithmeticSequence X (select f X)) X m

def errorFiniteNonnegativeStatement : Prop :=
  ∀ (select : TieRule), IsTieRule select → ∀ s m : ℕ, 2 ≤ s → 0 < m →
    IsBoundedUnder (· ≤ ·) atTop (fun X : ℕ => ⨆ f : ShiftSpec.Phase, integerMean select s m X f) ∧
      0 ≤ error select s m

def errorTendstoZeroStatement : Prop :=
  ∀ (select : TieRule), IsTieRule select → ∀ s : ℕ, 2 ≤ s →
    Tendsto (error select s) atTop (𝓝 0)

end

end ComplexShiftLimits.Companion.SimultaneousModelSpec
