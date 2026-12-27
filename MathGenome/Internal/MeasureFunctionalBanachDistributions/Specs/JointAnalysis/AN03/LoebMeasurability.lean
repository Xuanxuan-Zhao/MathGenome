import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D05_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D05_06
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

open Set MeasureTheory MeasurableSpace
open scoped ENNReal
namespace JointAnalysis.Loeb
universe u
variable {U : Ultrafilter ℕ} {X : Type u}

def infiniteSet (H : InternalSet U X) (F : InternalFun U X ℝ) : Set (realize H) :=
  {x | ¬ IsFiniteReal (evalFun F x.val)}

noncomputable def standardPartOn (H : InternalSet U X) (F : InternalFun U X ℝ)
    (x : realize H) : ℝ := by
  classical
  exact if IsFiniteReal (evalFun F x.val) then st (evalFun F x.val) else 0

namespace Expected

def loebMeasurability : Prop :=
  ∀ {U : Ultrafilter ℕ} {X : Type u} [Nonempty X]
    (H : InternalSet U X) (w F : InternalFun U X ℝ),
    Hyperfinite H → (∀ x ∈ realize H, 0 ≤ evalFun w x) →
    IsFiniteReal (hfSum H w) → IsFiniteReal (absMass H w F) →
    ∀ (M : InternalMass U H), M.family = subFamily H →
    (∀ A ∈ realize M.family, evalFun M.map A = hfSum A w) →
    ∀ (ν : @Measure (realize H) (generateFrom M.algebra)),
    (∀ E ∈ M.algebra, ν E = M.cost E) →
    (∀ m : ℕ, 0 < m →
      ν.completion {x : realize H | standard U (m : ℝ) < |evalFun F x.val|} ≤
        ENNReal.ofReal (st (absMass H w F) / (m : ℝ))) ∧
    MeasurableSet[eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)] (infiniteSet H F) ∧
    ν.completion (infiniteSet H F) = 0 ∧
    @Measurable _ _ (eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)) _
      (standardPartOn H F)

end Expected
end JointAnalysis.Loeb
