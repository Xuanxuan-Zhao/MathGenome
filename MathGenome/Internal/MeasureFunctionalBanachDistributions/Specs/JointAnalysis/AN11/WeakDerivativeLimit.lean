import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VectorSobolev

open TopologicalSpace MeasureTheory P102.U4 Filter
open scoped ENNReal Topology
namespace JointAnalysis.AN11.Expected

def scalarDerivativeLimit : Prop :=
  ∀ {d m : ℕ} {𝕜 : Type} [RCLike 𝕜] {Ω : Opens (Space d)}
    {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p ≠ ∞ →
    ∀ (u : ℕ → Sobolev 𝕜 Ω m p) (f : DomainLp 𝕜 Ω p),
      Tendsto (fun n => sobolevUnderlying (u n)) atTop (𝓝 f) →
      (∃ C : ℝ, ∀ n, ‖u n‖ ≤ C) →
      ∃ v : Sobolev 𝕜 Ω m p, sobolevUnderlying v = f ∧
        ‖v‖ ≤ liminf (fun n => ‖u n‖) atTop

def vectorDerivativeLimit : Prop :=
  ∀ {d k m : ℕ} {Ω : Opens (Space d)} {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p ≠ ∞ →
    ∀ (u : ℕ → VectorSobolevValue k Ω m p)
      (f : Lp (Space k) p (volume.restrict (Ω : Set (Space d)))),
      Tendsto (fun n => eLpNorm (vectorUnderlyingValue (u n) - ⇑f) p
        (volume.restrict (Ω : Set (Space d)))) atTop (𝓝 0) →
      (∃ C : ℝ, ∀ n, vectorSobolevNormValue (u n) ≤ C) →
      ∃ v : VectorSobolevValue k Ω m p,
        vectorUnderlyingValue v =ᵐ[volume.restrict (Ω : Set (Space d))] f ∧
        vectorSobolevNormValue v ≤ liminf (fun n => vectorSobolevNormValue (u n)) atTop

end JointAnalysis.AN11.Expected
