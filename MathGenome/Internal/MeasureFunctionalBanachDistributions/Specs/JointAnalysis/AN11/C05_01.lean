import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.FlatExtension
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.GraphExtension
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_02

open Set TopologicalSpace MeasureTheory Filter P102.U4 P102.Fractional
open scoped Topology ENNReal
namespace JointAnalysis.AN11.Expected

def integerExtension : Prop :=
  ∀ {n : ℕ} (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space (n+1))),
    IsBoundedLipschitzOpen (n := n) Ω →
    ∀ m : ℕ, 1 ≤ m → ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)],
      ∃ K : Set (Space (n+1)), IsCompact K ∧
      ∃ E : Sobolev 𝕜 Ω m p →L[𝕜] Sobolev 𝕜 (⊤ : Opens (Space (n+1))) m p,
      ∀ u, (sobolevUnderlying (E u) =ᵐ[volume.restrict Ω] sobolevUnderlying u) ∧
        ∀ᵐ x ∂volume, x ∉ K → sobolevUnderlying (E u) x = 0

def ambientDensity : Prop :=
  ∀ {n : ℕ} (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space (n+1))),
    IsBoundedLipschitzOpen (n := n) Ω →
    ∀ m : ℕ, 1 ≤ m → ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], p ≠ ⊤ →
      ∀ u : Sobolev 𝕜 Ω m p, ∃ (φ : ℕ → WholeTests (n+1) 𝕜) (v : ℕ → Sobolev 𝕜 Ω m p),
        (∀ j, sobolevUnderlying (v j) =ᵐ[volume.restrict Ω] ⇑(φ j)) ∧
        Tendsto v atTop (𝓝 u)

def integerHalfSpace : Prop := flatExtension

end JointAnalysis.AN11.Expected
