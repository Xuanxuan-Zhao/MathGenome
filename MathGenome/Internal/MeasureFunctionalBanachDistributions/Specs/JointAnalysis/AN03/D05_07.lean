import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.LoebMeasurability
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory MeasurableSpace
namespace JointAnalysis.Loeb.Expected
universe u

def standardPartIntegral : Prop :=
  ∀ {U : Ultrafilter ℕ} {X : Type u} [Nonempty X]
    (H : InternalSet U X) (w F : InternalFun U X ℝ),
    Hyperfinite H → (∀ x ∈ realize H, 0 ≤ evalFun w x) →
    IsFiniteReal (hfSum H w) →
    IsFiniteReal (absMass H w F) →
    ∀ (M : InternalMass U H), M.family = subFamily H →
    (∀ A ∈ realize M.family, evalFun M.map A = hfSum A w) →
    ∀ (ν : @Measure (realize H) (generateFrom M.algebra)),
    (∀ E ∈ M.algebra, ν E = M.cost E) →
    letI : MeasurableSpace (realize H) :=
      eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)
    (∀ᵐ x : realize H ∂ν.completion, IsFiniteReal (evalFun F x.val)) ∧
    Integrable (standardPartOn H F) ν.completion ∧
    (∫ x, |standardPartOn H F x| ∂ν.completion) ≤ st (absMass H w F) ∧
    IsFiniteReal (hfSum H (w * F)) ∧
    (SIntegrable H w F →
      (∫ x, standardPartOn H F x ∂ν.completion) = st (hfSum H (w * F))) ∧
    (SIntegrable H w F ↔
      (∫ x, |standardPartOn H F x| ∂ν.completion) = st (absMass H w F))

end JointAnalysis.Loeb.Expected
