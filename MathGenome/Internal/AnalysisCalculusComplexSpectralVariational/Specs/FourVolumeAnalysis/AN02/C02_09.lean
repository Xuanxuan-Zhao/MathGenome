import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C02_01

open Specs.D04.C03.HigherInterfaces.Model

namespace Specs.FourVolumeAnalysis.AN02

def second_chain_rule : Prop :=
  ∀ {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {V : Set F} {f : E → F} {g : F → G},
    IsOpen U → IsOpen V → ContDiffOn ℝ 2 f U → ContDiffOn ℝ 2 g V → Set.MapsTo f U V →
    ContDiffOn ℝ 2 (g ∘ f) U ∧
    ∀ x ∈ U, ∀ u v : E,
      higherDifferential 2 (g ∘ f) x ![u, v] =
        higherDifferential 2 g (f x) ![fderiv ℝ f x u, fderiv ℝ f x v] +
          fderiv ℝ g (f x) (higherDifferential 2 f x ![u, v]) ∧
      (fderiv ℝ g (f x) = 0 →
        higherDifferential 2 (g ∘ f) x ![u, v] =
          higherDifferential 2 g (f x) ![fderiv ℝ f x u, fderiv ℝ f x v])

end Specs.FourVolumeAnalysis.AN02
