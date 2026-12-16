import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.ArithmeticCriterion
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.ArcExamples
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Prediction.Erasure
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Prediction.SignHarmonics

open Filter MeasureTheory

namespace ShiftLimits.LiouvilleLiftSpec

open PowerDataSpec ProcessSpec ArcSpec ArcExamplesSpec StructureSpec
  ErasureSpec MomentsSpec SignHarmonicsSpec

noncomputable section

/-- The first power is excluded even after passing to any subsequence. -/
def noFirstPowerStatement : Prop :=
  ∀ N : ℕ → ℕ+, Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ¬ AdmissiblePower liouvillePhase N 1

/-- The second power is admissible on the original cutoffs, with the stated canonical data. -/
def leastPowerStatement : Prop :=
  ∀ N : ℕ → ℕ+, Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∃ d : PositivePowerData liouvillePhase N,
      d.power = 2 ∧ d.approximation.subsequence = id ∧
      d.approximation.character = ⟨1, 1, DirichletCharacter.isPrimitive_one_level_one⟩ ∧
      d.approximation.frequency = 0 ∧ d.persistent = 1 ∧
      ∀ j, powerResidual d j = 1 ∧ powerNoiseLaw (.positive d) j = fairSign ∧
        powerNoiseLaw (.positive d) j = antipodalLaw 1 (1 / 2) (by norm_num)

/-- Squares agree before passage to a limit, including for the extended paths. -/
def squaresStatement : Prop :=
  ∀ n : ℤ, liouvillePhase.circleExtend n ^ (2 : ℕ) = 1

/-- The rate and prediction identities on every ordinary Liouville shift limit. -/
def limitStatement : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ X : ProcessLaw Circle,
    IsOrdinaryShiftLimit liouvillePhase.circleExtend X →
    arcEntropyRate α X = 2 * α ∧
    (∀ i k : ℤ, i ≠ k → processMoment X {i, k} (fun h => if h = i then 1 else -1) = 0) ∧
    (∀ᵐ x ∂(X : Measure (Path Circle)), ∀ i : ℤ, x i ^ (2 : ℕ) = 1) ∧
    (∀ᵐ x ∂(X : Measure (Path Circle)), ∀ (i : ℤ) (past : Bool) (a : ℤ),
      siteConditionalExpectation (X : Measure (Path Circle))
        (observedSites past i) id i (fun z : Circle => (z : ℂ) ^ a) x =
          if Even a then 1 else 0) ∧
    ∃ Y : ProcessLaw Circle, IsNoiseRepresentation X Y fairSign ∧
      ∀ᵐ p ∂(productRealization Y fairSign : Measure Realization),
        ∀ (i : ℤ) (past : Bool) (a : ℤ),
          siteConditionalExpectation
            (productRealization Y fairSign : Measure Realization)
            (observedSites past i) multiplyPaths i (fun z : Circle => (z : ℂ) ^ a) p =
          if Even a then 1 else 0

/-- The deterministic path of ones is represented with unit mass noise. -/
def constantStatement : Prop :=
  ∀ α : ℝ, IsArcLength α →
    let X : ProcessLaw Circle := ⟨Measure.dirac (fun _ : ℤ => (1 : Circle)), inferInstance⟩
    IsNoiseRepresentation X X (circlePointLaw 1) ∧ arcEntropyRate α X = 0

end
end ShiftLimits.LiouvilleLiftSpec
