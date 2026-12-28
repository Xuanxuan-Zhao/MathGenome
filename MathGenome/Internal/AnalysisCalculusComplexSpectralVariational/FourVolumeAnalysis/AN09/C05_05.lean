import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C05_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.Symmetric
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.PvmImage

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure MeasureTheory
open ExpandedFA.Unbounded.UnboundedNormalSpectralTheorem
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
namespace FourVolumeAnalysis.AN09
open NormalSpectralSpec
universe u

abbrev normalSpectralMeasure : measureType.{u} := @measureValue.{u}
abbrev normalCalculus : calculusType.{u} := @calculusValue.{u}

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem resolves_iff_coordinate (N : Operator ℂ H H) (E : ProjectionValuedMeasure ℂ H) :
    Resolves N E ↔ pvmIntegral E id = N := by
  constructor
  · rintro ⟨C, he, _⟩
    exact ((realizationLaws E).2 C |>.2.2 id measurable_id).symm.trans he
  · intro he
    obtain ⟨⟨C⟩, hC⟩ := realizationLaws E
    have h := ((hC C).2.2 id measurable_id).trans he
    refine ⟨C, h, ?_⟩
    rw [← h]
    exact measurableIntegral_domain C measurable_id

theorem normalSpectralRepresentation : representation.{u} := by
  intro H _ _ _ N h
  let E := normalSpectralMeasure N h
  have hr : Resolves N E := (spectral_existence H N h.2.1 h.1 h.2.2).choose_spec
  have he := (resolves_iff_coordinate N E).mp hr
  obtain ⟨hs, hu⟩ := spectral_uniqueness_and_support H N h.2.1 h.1 h.2.2 E hr
  have unique := fun G hg => hu G ((resolves_iff_coordinate N G).mpr hg)
  refine ⟨he, ?_, unique, ?_, ?_⟩
  · rw (occs := .pos [1]) [← he]
    exact (truncationLaws E id measurable_id).1
  · ext z
    constructor
    · intro hz
      by_contra hn
      exact hz _ hs.1.isOpen_compl hn hs.2.1
    · intro hz U hU hzu
      exact hs.2.2 U hU ⟨z, hzu, hz⟩
  · intro ha
    obtain ⟨⟨F, C, hf, _⟩, hreal⟩ := selfadjoint_spectral H N h.2.1 h.1 ha.2.symm
    have heF := ((realizationLaws F).2 C |>.2.2 Complex.ofReal Complex.measurable_ofReal).symm.trans hf
    refine ⟨hreal E hr, F, ?_, heF, ?_⟩
    · have hi := ((pvmImageLaws F Complex.ofReal Complex.measurable_ofReal).2.2.1 id
        measurable_id).1
      intro B hB
      exact (unique _ (hi.trans heF) B hB).symm
    · rw [← heF]
      exact (truncationLaws F Complex.ofReal Complex.measurable_ofReal).1

theorem coordinateIntegralNormal : converse.{u} := by
  intro H _ _ _ E
  obtain ⟨⟨C⟩, hC⟩ := realizationLaws E
  obtain ⟨_, hd, hc, _, hp, _⟩ := measurable_spectral_calculus C id measurable_id
  rw [(hC C).2.2 id measurable_id] at hd hc hp
  refine ⟨⟨hc, hd, hp⟩, fun hr => ⟨hd, ?_⟩⟩
  have ha := (truncationLaws E id measurable_id).2.2.2.1
  apply Eq.trans _ ha.symm
  apply pvmIntegral_congr E id (star id) measurable_id
    (continuous_star : Continuous (star : ℂ → ℂ)).measurable
  refine ⟨{z | z.im ≠ 0},
    (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl.measurableSet, hr, ?_⟩
  intro z hz
  have h : z.im = 0 := not_not.mp hz
  change z = star z
  apply Complex.ext
  · rfl
  · simp [h]

end FourVolumeAnalysis.AN09
