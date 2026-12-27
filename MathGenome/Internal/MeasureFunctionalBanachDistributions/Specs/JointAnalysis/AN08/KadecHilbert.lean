import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.KadecLower
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C04_CANONICAL

namespace JointAnalysis.AN08.KadecHilbert
open MeasureTheory Filter KadecLower ExpandedFA.P1.EquivalentBases.Spec
open scoped ENNReal unitInterval Topology

def Spec.extract : Prop :=
  ∀ (p : ℝ≥0∞) (hp : 2 < p) (_ : p < ∞),
    letI : Fact (1 ≤ p) := ⟨le_trans one_le_two hp.le⟩
    ∀ (x : ℕ → Lp ℝ p (volume : Measure I)),
    (∀ n, ‖x n‖ = 1) →
    (∀ φ : Lp ℝ p (volume : Measure I) →L[ℝ] ℝ, Tendsto (fun n => φ (x n)) atTop (𝓝 0)) →
    ∀ b : ℝ, 0 < b → (∀ n, b ≤ ‖intoTwo hp.le (x n)‖) →
    ∃ idx : ℕ → ℕ, StrictMono idx ∧
      (∃ U : lp (fun _ : ℕ => ℝ) 2 ≃L[ℝ] closedSpan (𝕜 := ℝ) (x ∘ idx),
        ∀ i, U (lp.single 2 i 1) = spanVector (x ∘ idx) i) ∧
      ∃ P : Lp ℝ p (volume : Measure I) →L[ℝ] Lp ℝ p (volume : Measure I),
        P.comp P = P ∧ LinearMap.range P.toLinearMap = closedSpan (x ∘ idx)

end JointAnalysis.AN08.KadecHilbert
