import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NormingSet

namespace JointAnalysis.AN08.NormingLists.Spec
universe u

/-- The closed conjugate unit ball, using the coordinate bound at infinity. -/
def dualBall {𝕜 : Type} [RCLike 𝕜] {m : ℕ} (p : ℝ) (a : Fin m → 𝕜) : Prop :=
  if p = 1 then ∀ i, ‖a i‖ ≤ 1 else ∑ i, ‖a i‖ ^ (p / (p - 1)) ≤ 1

def scalarDuality : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {p : ℝ} (_ : 1 ≤ p) {m : ℕ} (z : Fin m → 𝕜),
    IsGreatest {r : ℝ | ∃ a : Fin m → 𝕜, dualBall p a ∧ ‖∑ i, a i * z i‖ = r}
      (Summing.Spec.listNorm p z)

def normingLists : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {K : Set (WeakDual 𝕜 X)} (_ : NormingSet.Spec.normingValue K)
    {p : ℝ} (_ : 1 ≤ p) {m : ℕ} (x : Fin m → X),
    Summing.Spec.weakNorm 𝕜 p x = ⨆ φ : K, Summing.Spec.listNorm p (φ.val ∘ x)

end JointAnalysis.AN08.NormingLists.Spec
