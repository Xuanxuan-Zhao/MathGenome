import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EData
import Mathlib.Order.LiminfLimsup

open Filter
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.E2ModelSpec

open EDataSpec

noncomputable section

/-- The fixed-length dyadic mean uses the same selector at every word length and order. -/
def integerMean (select : TieRule) (s m X : ℕ) (f : CompletePhase) : ℝ :=
  (∑ u ∈ Finset.Ioc X (2 * X), ACubeDataSpec.aValue s m
    (remainder f.toArithmeticSequence X (select f X)) (u : ℤ)) / (X : ℝ)

/-- The supremum over phases is taken at each integer scale before taking the limsup. -/
def error (select : TieRule) (s m : ℕ) : ℝ :=
  limsup (fun X : ℕ => ⨆ f : CompletePhase, integerMean select s m X f) atTop

abbrev integerMeanType := type_of% integerMean
abbrev errorType := type_of% error

def tieRuleExistsStatement : Prop := ∃ select : TieRule, IsTieRule select

def selectedModelStatement : Prop :=
  ∀ (select : TieRule), IsTieRule select →
    ∀ (f : CompletePhase) (X : ℝ), Real.exp 1 ≤ X →
      let a := select f X
      AdmissiblePair X a ∧ ∃ g : CompletePhase,
        (∀ n : ℕ, 0 < n → g.toArithmeticSequence n = model f.toArithmeticSequence X a n) ∧
        ∀ p : ℕ, p.Prime →
          g.toArithmeticSequence p =
            if (p : ℝ) ≤ roughCutoff X then f.toArithmeticSequence p
            else LocalUniformity.characterTwist a.xi.character a.tau p

def coefficientBoundStatement : Prop :=
  ∀ (select : TieRule), IsTieRule select → ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℝ, ∀ (X : ℝ) (f : CompletePhase), X₀ ≤ X →
      ‖coefficient f.toArithmeticSequence X (select f X)‖ ≤ 1 + ε

def meanBoundStatement : Prop :=
  ∀ (select : TieRule), IsTieRule select → ∀ s : ℕ, 2 ≤ s → ∀ ε : ℝ, 0 < ε →
    ∃ X₀ H₀ : ℝ, ∀ (X H : ℝ) (f : CompletePhase),
      X₀ ≤ X → H₀ ≤ H → 0 < H → H ≤ X →
      |meanLocalGowers s (remainder f.toArithmeticSequence X (select f X)) X H| < ε

def meanAlongSequencesStatement : Prop :=
  ∀ (select : TieRule), IsTieRule select → ∀ s : ℕ, 2 ≤ s →
    ∀ X H : ℕ → ℝ, Tendsto X atTop atTop → Tendsto H atTop atTop →
      (∀ᶠ j in atTop, H j ≤ X j) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ f : CompletePhase,
        |meanLocalGowers s (remainder f.toArithmeticSequence (X j) (select f (X j)))
          (X j) (H j)| < ε

def roughBoundStatement : Prop :=
  ∀ (select : TieRule), IsTieRule select → ∀ δ : ℝ, 0 < δ →
    ∃ K X₀ : ℝ, 0 < K ∧ ∀ (X : ℝ) (f : CompletePhase), X₀ ≤ X →
      δ ≤ ‖coefficient f.toArithmeticSequence X (select f X)‖ →
      roughDistance X f.toArithmeticSequence (select f X) ≤ K

/-- A uniform estimate for every monotone diverging lower cutoff gives independent thresholds. -/
def staircaseStatement : Prop :=
  ∀ P : ℝ → ℝ → Prop,
    (∀ L : ℝ → ℝ, Monotone L → Tendsto L atTop atTop →
      ∀ᶠ X in atTop, ∀ H : ℝ, L X ≤ H → 0 < H → H ≤ X → P X H) →
    ∃ X₀ H₀ : ℝ, ∀ X H : ℝ, X₀ ≤ X → H₀ ≤ H → 0 < H → H ≤ X → P X H

def integerMeanEqStatement : Prop :=
  ∀ (select : TieRule) (s m X : ℕ) (f : CompletePhase),
    integerMean select s m X f =
      meanLocalGowers s (remainder f.toArithmeticSequence X (select f X)) X m

def errorFiniteNonnegativeStatement : Prop :=
  ∀ (select : TieRule), IsTieRule select → ∀ s m : ℕ, 2 ≤ s → 0 < m →
    IsBoundedUnder (· ≤ ·) atTop (fun X : ℕ => ⨆ f : CompletePhase, integerMean select s m X f) ∧
      0 ≤ error select s m

def errorTendstoZeroStatement : Prop :=
  ∀ (select : TieRule), IsTieRule select → ∀ s : ℕ, 2 ≤ s →
    Tendsto (error select s) atTop (𝓝 0)

end

end ArithmeticShiftLaws.E2ModelSpec
