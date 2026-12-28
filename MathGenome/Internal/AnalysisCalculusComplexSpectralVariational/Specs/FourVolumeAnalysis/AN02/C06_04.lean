import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.ChartTests

open Filter Topology
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C03.HigherInterfaces.Model
open Specs.D04.C05.ExtremaInterfaces.Model

namespace Specs.FourVolumeAnalysis.AN02

/-- Second variation with the multiplier fixed throughout differentiation. -/
def regular_level_second_variation : Prop :=
  ∀ {n q : ℕ} {U : Set (E n)} {f : E n → ℝ} {G : E n → E q}
    {a : E n} {c : E q} {ℓ : E q →L[ℝ] ℝ},
    IsOpen U → ContDiffOn ℝ 2 f U → ContDiffOn ℝ 2 G U →
    a ∈ U → G a = c → Function.Surjective (fderiv ℝ G a) →
    fderiv ℝ f a = ℓ.comp (fderiv ℝ G a) →
    let M := {x ∈ U | G x = c}
    let T := LinearMap.ker (fderiv ℝ G a).toLinearMap
    let Q := fun v : E n => higherDifferential 2 (fun x => f x - ℓ (G x)) a ![v,v]
    (LocalMinimumOn M f a → ∀ v ∈ T, 0 ≤ Q v) ∧
    (LocalMaximumOn M f a → ∀ v ∈ T, Q v ≤ 0) ∧
    ((∀ v ∈ T, v ≠ 0 → 0 < Q v) → StrictLocalMinimumOn M f a ∧
      ∃ b > 0, ∀ᶠ x in 𝓝[M] a, f a + b * ‖x - a‖ ^ 2 ≤ f x) ∧
    ((∀ v ∈ T, v ≠ 0 → Q v < 0) → StrictLocalMaximumOn M f a ∧
      ∃ b > 0, ∀ᶠ x in 𝓝[M] a, f x ≤ f a - b * ‖x - a‖ ^ 2) ∧
    ((∃ v ∈ T, 0 < Q v) → (∃ v ∈ T, Q v < 0) → SaddlePoint M f a)

end Specs.FourVolumeAnalysis.AN02
