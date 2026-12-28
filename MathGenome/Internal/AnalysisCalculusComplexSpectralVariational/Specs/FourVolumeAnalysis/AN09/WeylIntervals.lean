import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.GraphFredholm
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C05_06

open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.UnboundedNormalSpectralTheorem
namespace FourVolumeAnalysis.AN09.WeylSpec
open SymmetricSpec NormalSpectralSpec
universe u

def intervals : Prop := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : Operator ℂ H H), selfAdjoint A →
    ∃ (h : normal A) (F : ProjectionValuedMeasure ℝ H),
      (∀ B, MeasurableSet B → F (Complex.ofReal ⁻¹' B) = measureValue A h B) ∧
      ∀ t : ℝ,
        let T := GraphFredholm.Spec.shiftValue A (t : ℂ)
        let small := ∃ r : ℝ, 0 < r ∧
          FiniteDimensional ℂ (F (Set.Ioo (t-r) (t+r))).range
        (ExpandedFA.Fredholm.DefinitionsSpec.IsFredholmValue T ↔ small) ∧
        (small ↔ (t : ℂ) ∉ operatorSpectrum A ∨
          ((t : ℂ) ∈ operatorSpectrum A ∧
           (∃ r : ℝ, 0 < r ∧ ∀ z ∈ operatorSpectrum A, dist z (t : ℂ) < r → z = t) ∧
           Nontrivial T.ker ∧ FiniteDimensional ℂ T.ker))

end FourVolumeAnalysis.AN09.WeylSpec
