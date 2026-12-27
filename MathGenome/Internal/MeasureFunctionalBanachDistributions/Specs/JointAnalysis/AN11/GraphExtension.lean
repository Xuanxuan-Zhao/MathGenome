import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.GraphDensity
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.GraphGluing

noncomputable section
open Set TopologicalSpace MeasureTheory P102.U4 Filter
open scoped ENNReal ContDiff Topology
namespace JointAnalysis.AN11

def GraphOperator {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {G : Opens (Space d)}
    {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (χ : Space d → 𝕜)
    (E : Sobolev 𝕜 G m p →L[𝕜] Sobolev 𝕜 (⊤ : Opens (Space d)) m p) : Prop :=
  ∀ u, (sobolevUnderlying (E u) =ᵐ[volume.restrict G] fun x => χ x * sobolevUnderlying u x) ∧
    ∀ᵐ x ∂volume, x ∉ tsupport χ → sobolevUnderlying (E u) x = 0

def Expected.graphExtension : Prop :=
  ∀ {n : ℕ} (𝕜 : Type) [RCLike 𝕜] (G : Opens (Space (n+1))), IsGlobalEpigraph G →
  ∀ m : ℕ, 1 ≤ m → ∀ K : Set (Space (n+1)), IsCompact K →
  ∃ χ : Space (n+1) → 𝕜, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    (∀ᶠ x in 𝓝ˢ K, χ x = 1) ∧
    (∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], p ≠ ⊤ →
      ∃ E : Sobolev 𝕜 G m p →L[𝕜] Sobolev 𝕜 (⊤ : Opens (Space (n+1))) m p, GraphOperator χ E) ∧
    ∃ E₁ : Sobolev 𝕜 G m 1 →L[𝕜] Sobolev 𝕜 (⊤ : Opens (Space (n+1))) m 1, GraphOperator χ E₁ ∧
    ∃ S : Submodule 𝕜 (Sobolev 𝕜 G m ⊤),
      (∀ u, u ∈ S ↔ ∀ᵐ x ∂volume.restrict G, x ∉ K → sobolevUnderlying u x = 0) ∧
      ∃ E : S →L[𝕜] Sobolev 𝕜 (⊤ : Opens (Space (n+1))) m ⊤, ∀ u : S,
        (sobolevUnderlying (E u) =ᵐ[volume.restrict G] sobolevUnderlying u.val) ∧
        (∀ᵐ x ∂volume, x ∉ tsupport χ → sobolevUnderlying (E u) x = 0) ∧
        ∃ v : Sobolev 𝕜 G m 1,
          (∀ α, sobolevDerivative v α =ᵐ[volume.restrict G] sobolevDerivative u.val α) ∧
          ∀ α, sobolevDerivative (E₁ v) α =ᵐ[volume] sobolevDerivative (E u) α

end JointAnalysis.AN11
