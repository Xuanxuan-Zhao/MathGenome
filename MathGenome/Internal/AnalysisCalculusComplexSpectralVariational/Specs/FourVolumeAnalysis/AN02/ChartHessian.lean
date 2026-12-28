import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C02_09

open Specs.D04.C03.HigherInterfaces.Model

namespace Specs.FourVolumeAnalysis.AN02

def chart_hessian : Prop :=
  ∀ {P E F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Set P} {U : Set E} {θ : P → E} {f : E → ℝ} {G : E → F}
    {u₀ : P} {a : E} {c : F} {ℓ : F →L[ℝ] ℝ},
    IsOpen A → IsOpen U → ContDiffOn ℝ 2 θ A → ContDiffOn ℝ 2 f U →
    ContDiffOn ℝ 2 G U → Set.MapsTo θ A U → u₀ ∈ A → θ u₀ = a →
    (∀ u ∈ A, G (θ u) = c) → fderiv ℝ f a = ℓ.comp (fderiv ℝ G a) →
    fderiv ℝ (f ∘ θ) u₀ = 0 ∧
    ∀ s t : P, higherDifferential 2 (f ∘ θ) u₀ ![s, t] =
      higherDifferential 2 (fun x => f x - ℓ (G x)) a
        ![fderiv ℝ θ u₀ s, fderiv ℝ θ u₀ t]

end Specs.FourVolumeAnalysis.AN02
