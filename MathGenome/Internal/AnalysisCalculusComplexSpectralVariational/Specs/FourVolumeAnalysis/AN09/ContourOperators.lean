import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Contours
import Mathlib.Algebra.Polynomial.AlgebraMap

namespace Specs.FourVolumeAnalysis.AN09

open ExpandedFA.BanachAlgebra.ContourCalculus (Cycle)

universe u

/-- The selected integral and its laws on any open spectral neighborhood.
Agreement on a smaller open neighborhood identifies the values of two germs. -/
def contourOperators : Prop :=
  ∀ {A : Type u} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [Nontrivial A] [NormOneClass A] (T : A) (U : Set ℂ),
    IsOpen U → spectrum ℂ T ⊆ U →
    holomorphicValue T U (fun _ => 1) = 1 ∧
    holomorphicValue T U id = T ∧
    (∀ p : Polynomial ℂ, holomorphicValue T U (fun z => p.eval z) = Polynomial.aeval T p) ∧
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U →
      (∀ Γ : Cycle, Γ.Admissible (spectrum ℂ T) U →
        holomorphicValue T U f = contourValue Γ T f) ∧
      (∀ (V W : Set ℂ) (g : ℂ → ℂ), IsOpen V → IsOpen W →
        spectrum ℂ T ⊆ W → W ⊆ U ∩ V → DifferentiableOn ℂ g V →
        Set.EqOn f g W → holomorphicValue T U f = holomorphicValue T V g) ∧
      (∀ g : ℂ → ℂ, DifferentiableOn ℂ g U →
        (∀ α β : ℂ, holomorphicValue T U (fun z => α * f z + β * g z) =
          α • holomorphicValue T U f + β • holomorphicValue T U g) ∧
        holomorphicValue T U (fun z => f z * g z) =
          holomorphicValue T U f * holomorphicValue T U g) ∧
      spectrum ℂ (holomorphicValue T U f) = f '' spectrum ℂ T ∧
      ∀ S : A, Commute S T → Commute S (holomorphicValue T U f)

end Specs.FourVolumeAnalysis.AN09
