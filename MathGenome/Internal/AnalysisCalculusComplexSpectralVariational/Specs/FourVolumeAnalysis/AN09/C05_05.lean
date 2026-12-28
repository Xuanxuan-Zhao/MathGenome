import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Symmetric
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.PvmImage
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Unbounded.UnboundedNormalSpectralTheorem

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure MeasureTheory
open ExpandedFA.Unbounded.UnboundedNormalSpectralTheorem
namespace FourVolumeAnalysis.AN09.NormalSpectralSpec
open PVMSpec SymmetricSpec
universe u

abbrev measureType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : Operator ℂ H H), normal N → ProjectionValuedMeasure ℂ H

def measureValue : measureType.{u} := fun {H} _ _ _ N h =>
  (spectral_existence H N h.2.1 h.1 h.2.2).choose

abbrev calculusType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : Operator ℂ H H), normal N → (ℂ → ℂ) → Operator ℂ H H

def calculusValue : calculusType.{u} := fun N h f => pvmIntegralValue (measureValue N h) f

/-- The real restriction F is characterized by its pushforward along inclusion.
The library uses zI - N for the resolvent, whose inverse differs by a sign. -/
def representation : Prop := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : Operator ℂ H H) (h : normal N),
    let E := measureValue N h
    pvmIntegralValue E id = N ∧
    (∀ x, x ∈ N.domain ↔ (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂E.diagonalMeasure x) < ⊤) ∧
    (∀ G : ProjectionValuedMeasure ℂ H, pvmIntegralValue G id = N → samePVMValue E G) ∧
    pvmSupportValue E = operatorSpectrum N ∧
    (selfAdjoint N → E {z | z.im ≠ 0} = 0 ∧
      ∃ F : ProjectionValuedMeasure ℝ H,
        (∀ B : Set ℂ, MeasurableSet B → F (Complex.ofReal ⁻¹' B) = E B) ∧
        pvmIntegralValue F Complex.ofReal = N ∧
        ∀ x, x ∈ N.domain ↔
          (∫⁻ t, ENNReal.ofReal (‖(t : ℂ)‖ ^ 2) ∂F.diagonalMeasure x) < ⊤)

def converse : Prop := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : ProjectionValuedMeasure ℂ H),
    normal (pvmIntegralValue E id) ∧
    (E {z | z.im ≠ 0} = 0 → selfAdjoint (pvmIntegralValue E id))

end FourVolumeAnalysis.AN09.NormalSpectralSpec
