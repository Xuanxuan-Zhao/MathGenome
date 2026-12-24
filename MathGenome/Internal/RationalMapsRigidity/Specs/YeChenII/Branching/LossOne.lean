import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.Branchdefs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

open Set
open scoped ENNReal

noncomputable section

namespace YeChenII.LossOneSpec

open DiskSpec (S)
open BranchdefsSpec DegreeDefsSpec GreenSpec

/-- The increasing extension of (\log\cosh\) on the nonnegative half-line. -/
def logCoshExtended (b : ℝ≥0∞) : EReal :=
  if b = ⊤ then ⊤ else (Real.log (Real.cosh b.toReal) : EReal)

/-- The full loss estimate of Lemma 4.1, with infinite values at the poles. -/
def loss_one_type : Prop :=
  ∀ {V W : Set S} {p : S → S}, IsProperAnalyticBoundaryMap V W p →
    ∀ x ∈ V,
      let B := weightedRamification V p x
      let k := totalRamification V p
      let Q : ℝ≥0∞ :=
        (k : ℝ≥0∞) / 2 *
          ∑ᶠ a : criticalSet V p, (ramificationOrder p a : ℝ≥0∞) *
            sphereGreenExtended V x a ^ 2
      0 ≤ hyperbolicDerivativeLoss V W p x ∧
        hyperbolicDerivativeLoss V W p x ≤ logCoshExtended B ∧
        logCoshExtended B ≤ min (B : EReal) (Q : EReal)

end YeChenII.LossOneSpec
