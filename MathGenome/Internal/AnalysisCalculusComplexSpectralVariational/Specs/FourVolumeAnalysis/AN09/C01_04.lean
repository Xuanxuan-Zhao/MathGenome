import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.LeftRegularCalculus
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.PolygonIndex

namespace Specs.FourVolumeAnalysis.AN09
open ExpandedFA.BanachAlgebra.ContourCalculus (Cycle)

universe u

/-- The same value works on all allowed polygonal boundaries.
The algebra laws use representatives on one common open set. -/
def polygonCalculusLaws {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (T : A) (U : Set ℂ) : Prop :=
  (∃ (D : Set ℂ) (Γ : Cycle), polygonBoundary D Γ ∧ spectrum ℂ T ⊆ D ∧ closure D ⊆ U) ∧
  (∀ (D : Set ℂ) (Γ : Cycle), polygonBoundary D Γ → spectrum ℂ T ⊆ D → closure D ⊆ U →
    Γ.trace ⊆ resolventSet ℂ T ∧
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U → holomorphicValue T U f = contourValue Γ T f) ∧
  holomorphicValue T U (fun _ => 1) = 1 ∧
  holomorphicValue T U id = T ∧
  (∀ p : Polynomial ℂ, holomorphicValue T U (fun z => p.eval z) = Polynomial.aeval T p) ∧
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U →
    spectrum ℂ (holomorphicValue T U f) = f '' spectrum ℂ T ∧
    (∀ (V W : Set ℂ) (g : ℂ → ℂ), IsOpen V → IsOpen W →
      spectrum ℂ T ⊆ W → W ⊆ U ∩ V → DifferentiableOn ℂ g V →
      Set.EqOn f g W → holomorphicValue T U f = holomorphicValue T V g) ∧
    ∀ g : ℂ → ℂ, DifferentiableOn ℂ g U →
      (∀ α β : ℂ, holomorphicValue T U (fun z => α * f z + β * g z) =
        α • holomorphicValue T U f + β • holomorphicValue T U g) ∧
      holomorphicValue T U (fun z => f z * g z) =
        holomorphicValue T U f * holomorphicValue T U g

def polygonCalculus : Prop :=
  ∀ {A : Type u} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Nontrivial A]
    (T : A) (U : Set ℂ), IsOpen U → spectrum ℂ T ⊆ U → polygonCalculusLaws T U

def operatorPolygonCalculus : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X]
    (T : X →L[ℂ] X) (U : Set ℂ), IsOpen U → spectrum ℂ T ⊆ U → polygonCalculusLaws T U

end Specs.FourVolumeAnalysis.AN09
