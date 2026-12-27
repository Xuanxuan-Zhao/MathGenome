import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.LoebMeasurability
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory MeasurableSpace
namespace JointAnalysis.Loeb.Expected
universe u

def boundedSum : Prop :=
  ∀ {U : Ultrafilter ℕ} {X : Type u} [Nonempty X]
    (H : InternalSet U X) (w F : InternalFun U X ℝ),
    Hyperfinite H → (∀ x ∈ realize H, 0 ≤ evalFun w x) →
    IsFiniteReal (hfSum H w) →
    ∀ C : ℝ, (∀ x ∈ realize H, |evalFun F x| ≤ standard U C) →
    ∀ (M : InternalMass U H), M.family = subFamily H →
    (∀ A ∈ realize M.family, evalFun M.map A = hfSum A w) →
    ∀ (ν : @Measure (realize H) (generateFrom M.algebra)),
    (∀ E ∈ M.algebra, ν E = M.cost E) →
    letI : MeasurableSpace (realize H) :=
      eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)
    IsFiniteReal (hfSum H (w * F)) ∧
    Integrable (standardPartOn H F) ν.completion ∧
    (∫ x, standardPartOn H F x ∂ν.completion) = st (hfSum H (w * F))

end JointAnalysis.Loeb.Expected
