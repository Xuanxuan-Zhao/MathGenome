import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.SpectralMeasure.Definitions
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.SpectralMeasure.BorelNormSpectrum

/-! AN09, spectral integration. The library PVM has arbitrary values outside
the measurable sets. All symbols in the essential range convention are
measurable and the real essential supremum is used for bounded symbols. -/
noncomputable section
open ExpandedFA.SpectralMeasure MeasureTheory Filter
open scoped InnerProductSpace
namespace FourVolumeAnalysis.AN09.PVMSpec
universe u v

abbrev pvmType := Spec.PVMType.{u,v}
abbrev pvmValue : pvmType.{u,v} := Spec.PVMValue

abbrev samePVMType := ∀ {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    ProjectionValuedMeasure Ω H → ProjectionValuedMeasure Ω H → Prop
abbrev samePVMValue : samePVMType.{u,v} :=
  fun E F => ∀ B, MeasurableSet B → E B = F B

abbrev pvmNullType := ∀ {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    ProjectionValuedMeasure Ω H → Set Ω → Prop
abbrev pvmNullValue : pvmNullType.{u,v} :=
  fun E B => MeasurableSet B ∧ E B = 0

abbrev pvmAEType := ∀ {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    ProjectionValuedMeasure Ω H → (Ω → Prop) → Prop
abbrev pvmAEValue : pvmAEType.{u,v} :=
  fun E p => ∃ B, MeasurableSet B ∧ E B = 0 ∧ ∀ ω ∉ B, p ω

abbrev pvmSupportType := ∀ {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace Ω] [OpensMeasurableSpace Ω],
    ProjectionValuedMeasure Ω H → Set Ω
abbrev pvmSupportValue : pvmSupportType.{u,v} :=
  fun {Ω} {_} [_] [_] [_] [_] [_] [_] E => {ω | ∀ U : Set Ω, IsOpen U → ω ∈ U → E U ≠ 0}

abbrev pvmEssentialSupType := ∀ {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    ProjectionValuedMeasure Ω H → (Ω → ℂ) → ℝ
abbrev pvmEssentialSupValue : pvmEssentialSupType.{u,v} :=
  fun E => BorelNormSpectrum.Spec.essentialSup E

abbrev pvmEssentialRangeType := ∀ {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    ProjectionValuedMeasure Ω H → (Ω → ℂ) → Set ℂ
abbrev pvmEssentialRangeValue : pvmEssentialRangeType.{u,v} :=
  fun E => BorelNormSpectrum.Spec.essentialRange E

/-- The printed coefficient ⟨E(B)x,y⟩ is linear in x. -/
def scalarMeasures : Prop := ∀ {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ProjectionValuedMeasure Ω H) (x : H),
    IsFiniteMeasure (E.diagonalMeasure x) ∧
    E.diagonalMeasure x Set.univ = ENNReal.ofReal (‖x‖ ^ 2) ∧
    ∀ B, MeasurableSet B →
      E.diagonalMeasure x B = ENNReal.ofReal (‖E B x‖ ^ 2) ∧
      ⟪x, E B x⟫_ℂ = ((E.diagonalMeasure x).real B : ℂ) ∧
      ∀ y, E.coefficientMeasure y x B = ⟪y, E B x⟫_ℂ

def boundedIntegral : Prop := ∀ {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ProjectionValuedMeasure Ω H),
    (∀ h : SimpleFunc Ω ℂ, E.spectralIntegral h = ∑ c ∈ h.range, c • E (h ⁻¹' {c})) ∧
    ∀ f : Ω → ℂ, Spec.IsBoundedMeasurable f →
      (∃ a : ℕ → SimpleFunc Ω ℂ, TendstoUniformly (fun n => a n) f atTop) ∧
      ∀ a : ℕ → SimpleFunc Ω ℂ, TendstoUniformly (fun n => a n) f atTop →
        Tendsto (fun n => E.simpleIntegral (a n)) atTop (nhds (E.spectralIntegral f))

end FourVolumeAnalysis.AN09.PVMSpec
