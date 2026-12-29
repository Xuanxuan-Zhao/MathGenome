import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Gaussian

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace FourVolumes.EQ01.C04_06.Spec
open FourVolumes.EQ01.Spatial.Spec (Space spatialMeasure)
open FourVolumes.EQ01.Gaussian.Spec

def kernel : Prop := P201Specs.Heat.kernelPropertiesStatement

def semigroup : Prop := P201Specs.Heat.lpSemigroupStatement

def recovery : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (𝕜 : Type) [RCLike 𝕜] (g : Space n → 𝕜),
    UniformContinuous g → (∃ M : ℝ, ∀ x, ‖g x‖ ≤ M) →
    (∀ t > 0, ∀ x, Integrable
      (fun y => gaussianKernel n t (x - y) • g y) (spatialMeasure n)) ∧
    TendstoUniformly (fun t => heatConvolution t g) g (𝓝[>] 0)

abbrev Linf (n : ℕ) (𝕜 : Type) [RCLike 𝕜] := Lp 𝕜 ∞ (spatialMeasure n)

/-- Every realization of the flow on equivalence classes has a discontinuous orbit. -/
def endpoint : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (𝕜 : Type) [RCLike 𝕜]
    (S : ℝ≥0 → Linf n 𝕜 →L[𝕜] Linf n 𝕜),
    (∀ t f, (S t f : Space n → 𝕜) =ᵐ[spatialMeasure n] heatFlow t f) →
    ∃ f : Linf n 𝕜,
      (∀ᵐ x ∂spatialMeasure n, f x = if 0 < x ⟨0, hn⟩ then 1 else 0) ∧
      ¬ ContinuousAt (fun t => S t f) 0

end FourVolumes.EQ01.C04_06.Spec
