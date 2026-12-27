import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.LipschitzDomains
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.WholeSpaceDensity

noncomputable section
open Set TopologicalSpace MeasureTheory Filter P102.U4
open scoped Topology ENNReal NNReal
namespace JointAnalysis.AN11

def horizontal {n : ℕ} (x : Space (n+1)) : Space n :=
  WithLp.toLp 2 (fun i : Fin n => x i.castSucc)

def IsGlobalEpigraph {n : ℕ} (G : Opens (Space (n+1))) : Prop :=
  ∃ (a : Space n → ℝ) (L : ℝ≥0), LipschitzWith L a ∧
    ∀ x, x ∈ G ↔ a (horizontal x) < x (Fin.last n)

/-- Convergence of the full finite tuple, including the zeroth coordinate. -/
def GraphApproximation {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {G : Opens (Space d)}
    {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Sobolev 𝕜 G m p)
    (q : ℝ≥0∞) (φ : ℕ → WholeTests d 𝕜) : Prop :=
  ∀ α : SobolevIndex d m, Tendsto (fun j => eLpNorm
    (fun x => multiPartial (φ j) α.val x - sobolevDerivative u α x)
    q (volume.restrict G)) atTop (𝓝 0)

namespace Expected

def graphDensity : Prop :=
  ∀ {n : ℕ} {𝕜 : Type} [RCLike 𝕜] (G : Opens (Space (n+1))), IsGlobalEpigraph G →
  ∀ (m : ℕ), 1 ≤ m → ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
  ∀ u : Sobolev 𝕜 G m p, ∃ φ : ℕ → WholeTests (n+1) 𝕜, GraphApproximation u p φ

def graphDensityTop : Prop :=
  ∀ {n : ℕ} {𝕜 : Type} [RCLike 𝕜] (G : Opens (Space (n+1))), IsGlobalEpigraph G →
  ∀ (m : ℕ), 1 ≤ m → ∀ K : Set (Space (n+1)), IsCompact K →
  ∃ K' : Set (Space (n+1)), IsCompact K' ∧
  ∀ u : Sobolev 𝕜 G m ⊤,
    (∀ᵐ x ∂volume.restrict G, x ∉ K → sobolevUnderlying u x = 0) →
    ∃ φ : ℕ → WholeTests (n+1) 𝕜, GraphApproximation u 1 φ ∧
      (∀ j, tsupport (φ j) ⊆ K') ∧
      ∀ j (α : SobolevIndex (n+1) m),
        eLpNorm (multiPartial (φ j) α.val) ⊤ (volume.restrict G) ≤
        eLpNorm (sobolevDerivative u α) ⊤ (volume.restrict G)

def flatGraph : Prop := ∀ n, IsGlobalEpigraph (P102.Trace.halfSpace n)
end Expected
end JointAnalysis.AN11
