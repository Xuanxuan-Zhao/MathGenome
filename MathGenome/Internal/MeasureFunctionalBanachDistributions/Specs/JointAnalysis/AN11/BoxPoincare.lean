import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_01
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.SlabPoincare
import Mathlib.MeasureTheory.Integral.Average

noncomputable section
open Set TopologicalSpace MeasureTheory P102.U4 P102.U4.SlabPoincareData
open scoped ENNReal
namespace JointAnalysis.AN11.Expected

/-- Includes every rectangular box, with no choice of axes or eccentricity constraint. -/
def BoxPoincare : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Opens (Space d)),
    Bornology.IsBounded (Ω : Set (Space d)) → Convex ℝ (Ω : Set (Space d)) →
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → ∀ u : Sobolev 𝕜 Ω 1 p,
    (eLpNorm (fun x => sobolevUnderlying u x - ⨍ y in Ω, sobolevUnderlying u y)
      p (volume.restrict (Ω : Set (Space d)))).toReal ≤
      (2 : ℝ) ^ (d + 1) * Metric.diam (Ω : Set (Space d)) * ‖sobolevGradient u‖

/-- Pointwise sup estimate for any uniform derivative bound on the open set. -/
def BoxPoincareSup : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Opens (Space d)),
    Bornology.IsBounded (Ω : Set (Space d)) → Convex ℝ (Ω : Set (Space d)) →
    ∀ f : Space d → 𝕜, ContDiffOn ℝ 1 f Ω →
    ∀ B : ℝ, 0 ≤ B → (∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ B) →
    ∀ x ∈ Ω, ‖f x - ⨍ y in Ω, f y‖ ≤ Metric.diam (Ω : Set (Space d)) * B

end JointAnalysis.AN11.Expected
