import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

open Filter
open scoped Topology

namespace ShiftLimits.ModelErrorSpec

noncomputable section

abbrev TieRule := Phase → ℝ → LocalUniformity.ModelPair

/-- The rule is fixed before the word length or the Gowers order is chosen. -/
def IsTieRule (select : TieRule) : Prop :=
  ∀ (f : Phase) (X : ℝ), LocalUniformity.ModelSpec.LargeScale X →
    LocalUniformity.ModelSpec.IsChoice f.toArithmeticSequence X (select f X)

def integerMean (select : TieRule) (s m X : ℕ) (f : Phase) : ℝ :=
  (∑ u ∈ Finset.Ioc X (2 * X), OrdinaryV89.A s m
    (LocalUniformity.ModelSpec.remainder f.toArithmeticSequence (X : ℝ) (select f X)) u) / X

/-- The supremum is taken at each integer scale, before the upper limit in scale. -/
def delta (select : TieRule) (s m : ℕ) : ℝ :=
  limsup (fun X : ℕ ↦ ⨆ f : Phase, integerMean select s m X f) atTop

def deltaType := TieRule → ℕ → ℕ → ℝ

def tieRuleExists : Prop := ∃ select : TieRule, IsTieRule select

/-- An eventual uniform bound ensures the real-valued upper limit is finite. -/
def finiteNonnegative : Prop :=
  ∀ (select : TieRule), IsTieRule select → ∀ (s m : ℕ), 2 ≤ s → 0 < m →
    IsBoundedUnder (· ≤ ·) atTop (fun X : ℕ ↦ ⨆ f : Phase, integerMean select s m X f) ∧
      0 ≤ delta select s m

def tendsToZero : Prop :=
  ∀ (select : TieRule), IsTieRule select → ∀ s : ℕ, 2 ≤ s →
    Tendsto (delta select s) atTop (𝓝 0)

end

end ShiftLimits.ModelErrorSpec
