import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NormingLists

namespace JointAnalysis.AN08.FiniteDomination.Spec
universe u v

def finiteDomination : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {K : Set (WeakDual 𝕜 X)} (_ : NormingSet.Spec.normingValue K)
    {p : ℝ} (_ : 1 ≤ p) {T : X →L[𝕜] Y} (_ : Summing.Spec.AbsolutelySumming p T)
    (_ : 0 < Summing.Spec.piNorm p T) {m : ℕ} (x : Fin m → X),
    ∃ (n : ℕ) (φ : Fin n → K) (w : Fin n → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      ∀ i, (‖T (x i)‖ / Summing.Spec.piNorm p T) ^ p ≤
        ∑ j, w j * ‖(φ j).val (x i)‖ ^ p

end JointAnalysis.AN08.FiniteDomination.Spec
