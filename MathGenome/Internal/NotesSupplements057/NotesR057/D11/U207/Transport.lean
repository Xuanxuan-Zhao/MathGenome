import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U207.Transport
import MathGenome.Internal.RealAnalysis.D11.Ch11.ConvolutionBound

open MeasureTheory D11.Ch03 D11.Ch03.LebesgueMeasures
open Specs.D11.Ch03.LebesgueMeasures

namespace NotesR057.D11.U207

variable {d : ℕ} [NeZero d] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem integrable_completed_iff (u : Point d → F) :
    (letI := lebesgueSpace_value d; Integrable u (lebesgue_value d)) ↔
      Integrable u (volume : Measure (Point d)) := by
  have ht : (lebesgue_value d).trim (native_borel_le d) =
      (volume : Measure (Point d)) := borel_restriction d (native_borel_le d)
  constructor
  · intro hu
    let : MeasurableSpace F := borel F
    let : BorelSpace F := ⟨rfl⟩
    have hm := hu.aestronglyMeasurable
    have hb := D11.Ch11.ConvolutionBound.aemeasurable_of_equal_outer
      volume (lebesgue_value d) (native_borel_le d)
      (EuclideanRegularity.lebesgue_eq_volume d) hm.stronglyMeasurable_mk.measurable
    have ha : AEStronglyMeasurable u volume := by
      apply hb.aestronglyMeasurable.congr
      apply ae_iff.mpr
      rw [← EuclideanRegularity.lebesgue_eq_volume]
      exact ae_iff.mp hm.ae_eq_mk.symm
    rw [← ht] at ha ⊢
    refine ⟨ha, ?_⟩
    exact lt_of_eq_of_lt (lintegral_trim_ae (native_borel_le d) ha.enorm) hu.2
  · intro hu
    rw [← ht] at hu
    exact integrable_of_integrable_trim (native_borel_le d) hu

theorem integral_completed_eq (u : Point d → F)
    (hu : letI := lebesgueSpace_value d; Integrable u (lebesgue_value d)) :
    (∫ x, u x ∂lebesgue_value d) = ∫ x, u x ∂volume := by
  have ht : (lebesgue_value d).trim (native_borel_le d) =
      (volume : Measure (Point d)) := borel_restriction d (native_borel_le d)
  have hb := (integrable_completed_iff u).mp hu
  rw [← ht] at hb ⊢
  exact integral_trim_ae (native_borel_le d) hb.aestronglyMeasurable

end NotesR057.D11.U207
