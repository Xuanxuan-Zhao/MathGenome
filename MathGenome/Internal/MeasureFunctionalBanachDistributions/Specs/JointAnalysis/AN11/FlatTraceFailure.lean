import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Tests
import MathGenome.Internal.FourierSobolev.Specs.P102.Fractional.Localization

noncomputable section
open MeasureTheory Filter P102.Fractional
open scoped ENNReal Topology ContDiff

namespace JointAnalysis.AN11

/-- The normal coordinate in upperHalfSpace is the first one. -/
def flatFace {n : ℕ} (x : Domain n) : Domain (n+1) :=
  WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) 0 x.ofLp)

def Expected.flatTraceFailure : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∀ s : ℝ, 0 < s → s ≤ 1 / p.toReal →
    ∃ (φ : P102.U4.TestSpace ℂ (⊤ : TopologicalSpace.Opens (Domain n)))
      (f : ℕ → Domain (n+1) → ℂ)
      (u : ℕ → Space ℂ (upperHalfSpace n) s p),
      (∀ j, ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
        ⇑(firstProjection (u j)) =ᵐ[domainMeasure (upperHalfSpace n)] f j) ∧
      Tendsto u atTop (𝓝 0) ∧
      Tendsto (fun j => ‖∫ x : Domain n, f j (flatFace x) * φ x‖) atTop atTop

end JointAnalysis.AN11
