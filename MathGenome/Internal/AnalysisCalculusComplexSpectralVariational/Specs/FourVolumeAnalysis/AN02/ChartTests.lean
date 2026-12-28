import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.ChartHessian
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C06_02

open Filter Topology
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C03.HigherInterfaces.Model
open Specs.D04.C05.ExtremaInterfaces.Model

namespace Specs.FourVolumeAnalysis.AN02

/-- Only local coverage by images of neighborhoods is needed from the chart inverse. -/
def chart_tests : Prop :=
  ∀ {m n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Set (E m)} {U : Set (E n)} {θ : E m → E n} {f : E n → ℝ} {G : E n → F}
    {u₀ : E m} {a : E n} {c : F} {ℓ : F →L[ℝ] ℝ},
    IsOpen A → IsOpen U → ContDiffOn ℝ 2 θ A → ContDiffOn ℝ 2 f U →
    ContDiffOn ℝ 2 G U → Set.MapsTo θ A U → u₀ ∈ A → θ u₀ = a →
    (∀ u ∈ A, G (θ u) = c) → fderiv ℝ f a = ℓ.comp (fderiv ℝ G a) →
    let M := {x ∈ U | G x = c}
    let T := LinearMap.ker (fderiv ℝ G a).toLinearMap
    let B := fun (l : F →L[ℝ] ℝ) (v w : E n) =>
      higherDifferential 2 (fun x => f x - l (G x)) a ![v,w]
    𝓝[M] a ≤ map θ (𝓝 u₀) →
    Function.Injective (fderiv ℝ θ u₀) → Set.range (fderiv ℝ θ u₀) = ↑T →
    (∀ l : F →L[ℝ] ℝ, fderiv ℝ f a = l.comp (fderiv ℝ G a) →
      ∀ v ∈ T, ∀ w ∈ T, B ℓ v w = B l v w) ∧
    (LocalMinimumOn M f a → ∀ v ∈ T, 0 ≤ B ℓ v v) ∧
    (LocalMaximumOn M f a → ∀ v ∈ T, B ℓ v v ≤ 0) ∧
    ((∀ v ∈ T, v ≠ 0 → 0 < B ℓ v v) → StrictLocalMinimumOn M f a ∧
      ∃ b > 0, ∀ᶠ x in 𝓝[M] a, f a + b * ‖x - a‖ ^ 2 ≤ f x) ∧
    ((∀ v ∈ T, v ≠ 0 → B ℓ v v < 0) → StrictLocalMaximumOn M f a ∧
      ∃ b > 0, ∀ᶠ x in 𝓝[M] a, f x ≤ f a - b * ‖x - a‖ ^ 2) ∧
    ((∃ v ∈ T, 0 < B ℓ v v) → (∃ v ∈ T, B ℓ v v < 0) → SaddlePoint M f a)

end Specs.FourVolumeAnalysis.AN02
