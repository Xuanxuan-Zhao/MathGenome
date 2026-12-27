import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.BoundedSum

open MeasureTheory MeasurableSpace
namespace JointAnalysis.Loeb.Expected
universe u

def internalMassBall : Prop :=
  ∀ {U : Ultrafilter ℕ} {X : Type u} (H : InternalSet U X)
    (w G : InternalFun U X ℝ) (r : ℝ),
    ∃ B : InternalFamily U (X × ℝ), realize B ⊆ realize (mapFamily H) ∧
      ∀ F : InternalFun U X ℝ, graphOn H F ∈ realize B ↔
        absMass H w (F - G) < standard U r

def saturatedLift : Prop :=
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
    ∀ (f : realize H → ℝ), Integrable f ν.completion →
    ∀ (s : ℕ → realize H → ℝ) (G : ℕ → InternalFun U X ℝ),
    (∀ n : ℕ, 1 ≤ n → Integrable (s n) ν.completion ∧
      (∫ x, ‖s n x - f x‖ ∂ν.completion) < ((2 : ℝ) ^ (n + 3))⁻¹ ∧
      (∃ C : ℝ, ∀ x ∈ realize H, |evalFun (G n) x| ≤ standard U C) ∧
      (∀ᵐ x ∂ν.completion, st (evalFun (G n) x.val) = s n x)) →
    ∃ F : InternalFun U X ℝ, IsFiniteReal (absMass H w F) ∧
      ∀ n : ℕ, 1 ≤ n → absMass H w (F - G n) < standard U ((2 : ℝ) ^ n)⁻¹

end JointAnalysis.Loeb.Expected
