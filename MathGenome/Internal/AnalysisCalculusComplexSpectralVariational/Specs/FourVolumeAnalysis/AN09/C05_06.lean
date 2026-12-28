import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C05_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C03_02

noncomputable section
open ExpandedFA.Unbounded.UnboundedNormalSpectralTheorem
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure MeasureTheory
namespace FourVolumeAnalysis.AN09.CompositionSpec
open NormalSpectralSpec PVMSpec SymmetricSpec
universe u

def composition : Prop := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : Operator ℂ H H) (h : normal N) (f : ℂ → ℂ), Measurable f →
    let E := measureValue N h
    let T := calculusValue N h f
    ∃ ht : normal T,
      (∀ B, MeasurableSet B → measureValue T ht B = E (f ⁻¹' B)) ∧
      (∀ g : ℂ → ℂ, Measurable g →
        calculusValue T ht g = calculusValue N h (g ∘ f) ∧
        ∀ x, x ∈ (calculusValue T ht g).domain ↔
          (∫⁻ z, ENNReal.ofReal (‖g (f z)‖ ^ 2) ∂E.diagonalMeasure x) < ⊤) ∧
      operatorSpectrum T = {w | ∀ ε : ℝ, 0 < ε → E {z | ‖f z - w‖ < ε} ≠ 0} ∧
      ∀ w : ℂ, {x : H | ∃ hx : x ∈ T.domain, T ⟨x, hx⟩ = w • x} =
        Set.range (E {z | f z = w})

def continuousAgreement : Prop := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (h : normal (A.toPMap ⊤))
    (Φ : C(spectrum ℂ A, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)), Isometry Φ →
    Φ ((ContinuousMap.id ℂ).restrict (spectrum ℂ A)) = A →
    ∀ (f : ℂ → ℂ), Measurable f → ∀ F : C(spectrum ℂ A, ℂ), (∀ z, F z = f z) →
      calculusValue (A.toPMap ⊤) h f = (Φ F).toPMap ⊤

def realRestriction : Prop := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : Operator ℂ H H) (h : normal N), selfAdjoint N →
    ∃ F : ProjectionValuedMeasure ℝ H,
      (∀ B : Set ℂ, MeasurableSet B → F (Complex.ofReal ⁻¹' B) = measureValue N h B) ∧
      (∀ g : ℂ → ℂ, Measurable g → calculusValue N h g = pvmIntegralValue F (g ∘ Complex.ofReal)) ∧
      ∀ f : ℝ → ℂ, Measurable f →
        calculusValue N h (f ∘ Complex.re) = pvmIntegralValue F f ∧
        ∀ x, x ∈ (pvmIntegralValue F f).domain ↔
          (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂F.diagonalMeasure x) < ⊤

end FourVolumeAnalysis.AN09.CompositionSpec
