import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_01
import MathGenome.Internal.FourierSobolev.Specs.P102.Sobolev.GagliardoNirenberg
import MathGenome.Internal.FourierSobolev.Specs.P102.Sobolev.TrudingerMoser

noncomputable section
open MeasureTheory TopologicalSpace P102.U4 P102.Sobolev
open scoped ENNReal NNReal
namespace JointAnalysis.AN11.Expected

/-- AN11-C04-07. Reciprocal infinity is zero. -/
def FirstOrderInterpolation : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (d : ℕ), 1 ≤ d →
    ∀ (p r q : ℝ≥0∞) [Fact (1 ≤ p)], p < ⊤ → 1 ≤ r → r < ⊤ → 1 ≤ q →
    ∀ a : ℝ, 0 ≤ a →
    ((p < d ∧ a ≤ 1) ∨ (p = d ∧ 1 < d ∧ a < 1) ∨
      (d < p ∧ a ≤ r.toReal⁻¹ / (r.toReal⁻¹ + (d : ℝ)⁻¹ - p.toReal⁻¹)) ∨
      (d = 1 ∧ p = 1 ∧ a ≤ 1)) →
    q.toReal⁻¹ = a * (p.toReal⁻¹ - (d : ℝ)⁻¹) + (1 - a) * r.toReal⁻¹ →
    ∃ C : ℝ≥0, ∀ u : P102.U4.Sobolev 𝕜 (⊤ : Opens (Space d)) 1 p,
      MemLp (sobolevUnderlying u) r volume →
      MemLp (sobolevUnderlying u) q volume ∧
      eLpNorm (sobolevUnderlying u) q volume ≤
        (C : ℝ≥0∞) * eLpNorm (P102.Sobolev.weakGradient u) p volume ^ a *
          eLpNorm (sobolevUnderlying u) r volume ^ (1 - a)

open TrudingerMoser in
def CriticalIntegrability : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (d : ℕ) (hd : 2 ≤ d),
    letI : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩
    ∀ Ω : Opens (Space d), (Ω : Set (Space d)).Nonempty →
      Bornology.IsBounded (Ω : Set (Space d)) → ∀ α : ℝ,
      (⨆ (u : SobolevZero 𝕜 Ω 1 (d : ℝ≥0∞))
        (_ : eLpNorm (TrudingerMoser.weakGradient u.val) (d : ℝ≥0∞)
          (volume.restrict (Ω : Set (Space d))) ≤ 1),
        exponentialIntegral Ω α (sobolevUnderlying u.val)) < ⊤ ↔
      α ≤ sharpCoefficient d

end JointAnalysis.AN11.Expected
