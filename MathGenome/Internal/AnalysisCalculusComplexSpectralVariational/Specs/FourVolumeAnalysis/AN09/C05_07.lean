import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.PvmSum
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C05_05

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure MeasureTheory
open scoped ENNReal
namespace FourVolumeAnalysis.AN09.MultiplicationSpec
open PVMSpec NormalSpectralSpec SymmetricSpec
universe v

set_option maxHeartbeats 800000 in
def model {Ω : Type} [MeasurableSpace Ω] {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (E : ProjectionValuedMeasure Ω H) : Prop :=
  ∃ S : Set H, let μ := fun i : S => E.diagonalMeasure i.val
    let G : S → Type := fun i : S => Lp ℂ 2 (μ i)
    ∃ U : lp G 2 ≃ₗᵢ[ℂ] H, ∀ f : Ω → ℂ, Measurable f → ∀ h : lp G 2,
      (U h ∈ (pvmIntegralValue E f).domain ↔
        (∑' i : S, ∫⁻ s, ‖f s‖ₑ ^ 2 * ‖(h i : Lp ℂ 2 (μ i)) s‖ₑ ^ 2 ∂μ i) < ⊤) ∧
      ∀ hx : U h ∈ (pvmIntegralValue E f).domain, ∀ i : S,
        ⇑(U.symm (pvmIntegralValue E f ⟨U h, hx⟩) i : Lp ℂ 2 (μ i)) =ᵐ[μ i]
          fun s => f s * (h i : Lp ℂ 2 (μ i)) s

def representation : Prop := ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : Operator ℂ H H) (h : normal N),
    let E := measureValue N h
    pvmIntegralValue E id = N ∧ model E ∧
    (selfAdjoint N → ∃ F : ProjectionValuedMeasure ℝ H,
      pvmIntegralValue F Complex.ofReal = N ∧ model F ∧
      ∀ f : ℂ → ℂ, Measurable f →
        calculusValue N h f = pvmIntegralValue F (f ∘ Complex.ofReal))

def realRepresentation : Prop := ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : Operator ℂ H H), selfAdjoint N →
    ∃ (h : normal N) (F : ProjectionValuedMeasure ℝ H),
      pvmIntegralValue F Complex.ofReal = N ∧ model F ∧
      ∀ f : ℂ → ℂ, Measurable f →
        calculusValue N h f = pvmIntegralValue F (f ∘ Complex.ofReal)

end FourVolumeAnalysis.AN09.MultiplicationSpec
