import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.LipschitzDomains
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_07

open MeasureTheory TopologicalSpace P102.U4 P102.Fractional
open scoped ENNReal
namespace JointAnalysis.AN11.Expected

/-- AN11-C04-09. The last conjunct gives the exact threshold in the
separate gradient-normalized first-order class of AN11-C04-07. -/
def HigherCriticalIntegrability : Prop :=
  (∀ {n : ℕ} (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space (n+1))),
    IsBoundedLipschitzOpen (n := n) Ω →
    ∀ m : ℕ, 1 ≤ m → m < n+1 →
    ∀ p : ℝ, p = ((n+1 : ℕ) : ℝ) / m → ∀ [Fact (1 ≤ ENNReal.ofReal p)],
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ u : Sobolev 𝕜 Ω m (ENNReal.ofReal p), ‖u‖ ≤ 1 →
        (∫⁻ x in Ω, ENNReal.ofReal (Real.exp
          (c * ‖sobolevUnderlying u x‖ ^ (p / (p - 1))))) ≤ ENNReal.ofReal C) ∧
    ((Ω : Set (Space (n+1))).Nonempty → ∀ a c : ℝ, p / (p - 1) < a → 0 < c →
      (⨆ (u : Sobolev 𝕜 Ω m (ENNReal.ofReal p)) (_ : ‖u‖ ≤ 1),
        ∫⁻ x in Ω, ENNReal.ofReal (Real.exp (c * ‖sobolevUnderlying u x‖ ^ a))) = ⊤)) ∧
  CriticalIntegrability

end JointAnalysis.AN11.Expected
