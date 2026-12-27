import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.LoebMeasurability
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory MeasurableSpace
namespace JointAnalysis.Loeb.Expected
universe u

def internalLift : Prop :=
  ∀ {U : Ultrafilter ℕ} {X : Type u} [Nonempty X]
    (H : InternalSet U X) (w : InternalFun U X ℝ),
    IsFree U → Hyperfinite H → (∀ x ∈ realize H, 0 ≤ evalFun w x) →
    IsFiniteReal (hfSum H w) →
    ∀ (M : InternalMass U H), M.family = subFamily H →
    (∀ A ∈ realize M.family, evalFun M.map A = hfSum A w) →
    ∀ (ν : @Measure (realize H) (generateFrom M.algebra)),
    (∀ E ∈ M.algebra, ν E = M.cost E) →
    letI : MeasurableSpace (realize H) :=
      eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)
    ∀ f : realize H → ℝ, Integrable f ν.completion →
    ∃ F : InternalFun U X ℝ, SIntegrable H w F ∧
      (∀ᵐ x : realize H ∂ν.completion, IsFiniteReal (evalFun F x.val) ∧
        st (evalFun F x.val) = f x) ∧
      (∫ x, f x ∂ν.completion) = st (hfSum H (w * F))

end JointAnalysis.Loeb.Expected
