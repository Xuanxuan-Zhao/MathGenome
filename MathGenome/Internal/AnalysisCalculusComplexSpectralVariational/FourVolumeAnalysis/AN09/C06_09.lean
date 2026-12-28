import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_09
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C05_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C06_01

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure ExpandedFA.Semigroups.Stone
namespace FourVolumeAnalysis.AN09
universe u

/-- Inclusion of the real axis takes a real coordinate resolution to a
complex coordinate resolution. Uniqueness concerns only Borel sets. -/
theorem stoneRealResolution : StoneSpec.realResolution.{u} := by
  intro H _ _ _ Q F hf
  let E := pvmImage F Complex.ofReal Complex.measurable_ofReal
  have he : pvmIntegral E id = Q :=
    ((pvmImageLaws F Complex.ofReal Complex.measurable_ofReal).2.2.1 id
      measurable_id).1.trans hf
  have hn : normal Q := he ▸ (coordinateIntegralNormal E).1
  exact ⟨hn, fun B hB => ((normalSpectralRepresentation Q hn).2.2.1 E he B hB).symm⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Pass between a bounded realization and the canonical bounded integral
for the exponential, and between their truncation limits for the coordinate. -/
theorem stoneFormula_iff (Q : Operator ℂ H H) (U : UnitaryGroup H) :
    StoneSpec.formula Q U ↔ SpectralExponential Q U := by
  constructor
  · rintro ⟨F, hf, hu⟩
    obtain ⟨⟨C⟩, hc⟩ := realizationLaws F
    refine ⟨F, C, ((hc C).2.2 Complex.ofReal Complex.measurable_ofReal).trans hf, ?_⟩
    intro t
    exact (hu t).trans ((hc C).2.1 _ (bounded_exponentialSymbol t)).symm
  · rintro ⟨F, C, hf, hu⟩
    have hc := (realizationLaws F).2 C
    refine ⟨F, (hc.2.2 Complex.ofReal Complex.measurable_ofReal).symm.trans hf, ?_⟩
    intro t
    exact (hu t).trans (hc.2.1 _ (bounded_exponentialSymbol t))

theorem stoneForward : StoneSpec.forward.{u} := by
  intro H _ _ _ U
  obtain ⟨Q, hq, he, hd, huniq⟩ := stone_theorem.1 H U
  exact ⟨Q, hq, (stoneFormula_iff Q U).mpr he,
    ⟨hd, generator_eq_of_derivativeGraph U Q hd⟩,
    fun B hb hf => huniq B hb ((stoneFormula_iff B U).mp hf)⟩

theorem stoneConverse : StoneSpec.converse.{u} := by
  intro H _ _ _ Q hq
  obtain ⟨U, he, hd⟩ := stone_theorem.2 H Q hq
  exact ⟨U, (stoneFormula_iff Q U).mpr he, hd, generator_eq_of_derivativeGraph U Q hd⟩

end FourVolumeAnalysis.AN09
