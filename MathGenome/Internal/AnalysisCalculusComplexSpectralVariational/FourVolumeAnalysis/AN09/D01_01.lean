import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D01_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.BoundedEssential
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C02_04
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Fredholm.EssentialWeylSpectra

namespace FourVolumeAnalysis.AN09.D01_01
open BoundedEssential C02_02

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The spectral identities hold even when the Calkin algebra is trivial. -/
theorem calkinIdentity (T : H →L[ℂ] H) :
    essentialSpectrum T = spectrum ℂ (calkinProjection H T) :=
  ExpandedFA.Fredholm.essentialSpectrum_eq_calkinSpectrum T

/-- Identify the project's index definition with the compact-intersection convention. -/
private theorem weyl_eq (T : H →L[ℂ] H) :
    weylSpectrum T = ExpandedFA.Fredholm.weylSpectrum T := by
  ext z
  exact (not_congr (ExpandedFA.Fredholm.not_mem_weylSpectrum_iff T z)).symm.trans not_not

theorem weylUnion (T : H →L[ℂ] H) :
    weylSpectrum T = essentialSpectrum T ∪
      {z | ∃ h : IsFredholm (T - z • 1), fredholmIndex (T - z • 1) h ≠ 0} :=
  (weyl_eq T).trans (ExpandedFA.Fredholm.weylSpectrum_formula T)

theorem compactInvariance (T K : H →L[ℂ] H) (hK : IsCompactOperator K) :
    essentialSpectrum (T + K) = essentialSpectrum T ∧
    weylSpectrum (T + K) = weylSpectrum T := by
  have hc : ExpandedFA.Compactness.IsCompactLinearMap K.toLinearMap :=
    (compact_iff_unitBall K).mp hK
  rw [weyl_eq, weyl_eq T]
  exact ⟨ExpandedFA.Fredholm.essentialSpectrum_add_compact T K hc,
    ExpandedFA.Fredholm.weylSpectrum_add_compact T K hc⟩

theorem weylIntersection (T : H →L[ℂ] H) :
    weylSpectrum T = ⋂ (K : H →L[ℂ] H) (_ : IsCompactOperator K), spectrum ℂ (T + K) := by
  rw [weyl_eq]
  ext z
  simp only [ExpandedFA.Fredholm.mem_weylSpectrum, Set.mem_iInter]
  exact ⟨fun h K hK => h K ((compact_iff_unitBall K).mp hK),
    fun h K hK => h K ((compact_iff_unitBall K).mpr hK)⟩

end FourVolumeAnalysis.AN09.D01_01
