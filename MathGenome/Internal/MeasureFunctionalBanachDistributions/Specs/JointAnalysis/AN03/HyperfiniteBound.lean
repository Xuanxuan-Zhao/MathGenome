import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.LoebMeasurability
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory MeasurableSpace
namespace JointAnalysis.Loeb.Expected
universe u

def hyperfiniteBound : Prop :=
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
    (∀ m : ℕ, 0 < m →
      let G := Filter.Germ.map (fun f : X → ℝ => fun x => min |f x| (m : ℝ)) F
      IsFiniteReal (hfSum H (w * G)) ∧
      Integrable (fun x => min |standardPartOn H F x| (m : ℝ)) ν.completion ∧
      (∫ x, min |standardPartOn H F x| (m : ℝ) ∂ν.completion) =
        st (hfSum H (w * G)) ∧
      st (hfSum H (w * G)) ≤ st (absMass H w F)) ∧
    Integrable (standardPartOn H F) ν.completion ∧
    (∫ x, |standardPartOn H F x| ∂ν.completion) ≤ st (absMass H w F)

end JointAnalysis.Loeb.Expected
