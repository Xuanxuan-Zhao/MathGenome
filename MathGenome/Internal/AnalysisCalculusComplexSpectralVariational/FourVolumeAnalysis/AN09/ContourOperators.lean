import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.Contours
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.BanachAlgebra.HolomorphicSpectralMapping

namespace FourVolumeAnalysis.AN09

open ExpandedFA.BanachAlgebra.ContourCalculus (Cycle)

universe u

/-- The selected integral and its laws on any open spectral neighborhood.
Agreement on a smaller open neighborhood identifies the values of two germs. -/
theorem contourOperators :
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
 := by
  intro A _ _ hcomplete hnonzero hone T U hU hK
  have hA : Specs.ExpandedFA.BanachAlgebra.Conventions.IsUnitalBanachAlgebraValue A :=
    ⟨hcomplete, hnonzero, hone⟩
  obtain ⟨_, select, formula, _, germs, lin, unitLaw, coord, mul, poly, _, mapping,
    _, _, _, comm, _⟩ :=
    ExpandedFA.BanachAlgebra.HolomorphicSpectralMapping.riesz_dunford_calculus.{u}
  refine ⟨unitLaw A hA T U hU hK, coord A hA T U hU hK,
    fun p => poly A hA T U p hU hK, ?_⟩
  intro f hf
  refine ⟨formula A hA T U f hU hK hf, ?_, ?_, mapping A hA T U f hU hK hf,
    fun S => comm A hA T S U f hU hK hf⟩
  · intro V W g hV hW hKW hWV hg heq
    have hKV : spectrum ℂ T ⊆ V := fun _ hz => (hWV (hKW hz)).2
    exact germs A hA T U V W f g hU hV hW hKW hWV hf hg heq _ _
      (select A hA T U hU hK) (select A hA T V hV hKV)
  · intro g hg
    exact ⟨fun α β => lin A hA T U f g α β hU hK hf hg,
      mul A hA T U f g hU hK hf hg⟩

end FourVolumeAnalysis.AN09
