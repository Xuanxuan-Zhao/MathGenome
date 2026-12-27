import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D05_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D05_06
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory MeasurableSpace
namespace JointAnalysis.Loeb.Expected
universe u

/-- Applies to every internal mass, in particular to the mass given by
hyperfinite summation of nonnegative weights with finite total. -/
def simpleLifts : Prop :=
  ∀ {U : Ultrafilter ℕ} {X : Type u} [Nonempty X] {H : InternalSet U X}
    (M : InternalMass U H), IsFree U →
    ∀ ν : @Measure (realize H) (generateFrom M.algebra),
    (∀ A ∈ M.algebra, ν A = M.cost A) →
    letI : MeasurableSpace (realize H) :=
      eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)
    ∀ f : realize H → ℝ, Integrable f ν.completion →
    ∀ n : ℕ, 1 ≤ n →
    ∃ (s : SimpleFunc (realize H) ℝ) (F : InternalFun U X ℝ) (C : ℝ),
      0 ≤ C ∧ Integrable s ν.completion ∧
      (∀ x, |s x| ≤ C) ∧
      (∫ x, ‖s x - f x‖ ∂ν.completion) < ((2 : ℝ) ^ (n + 3))⁻¹ ∧
      (∀ x ∈ realize H, |evalFun F x| ≤ standard U C) ∧
      (∀ᵐ x ∂ν.completion, st (evalFun F x.val) = s x)

end JointAnalysis.Loeb.Expected
