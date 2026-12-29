import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace A056.OrthogonalVolumeSplit

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  (U V : Submodule ℝ X) (h : V = Uᗮ)

include h

theorem add_preserving :
    MeasurePreserving (fun p : U × V => (p.1 : X) + (p.2 : X))
      ((volume : Measure U).prod (volume : Measure V)) volume := by
  subst V
  exact U.orthogonalDecomposition.symm.measurePreserving.comp
    (WithLp.volume_preserving_toLp U Uᗮ)

theorem affine_preserving : ∀ a : X,
    MeasurePreserving (fun p : U × V => a + ((p.1 : X) + (p.2 : X)))
      ((volume : Measure U).prod (volume : Measure V)) volume := by
  intro a
  exact (measurePreserving_add_left volume a).comp (add_preserving U V h)

theorem tonelli : ∀ (a : X) (f : X → ℝ≥0∞),
    AEMeasurable f volume →
    AEMeasurable (fun u : U => ∫⁻ v : V, f (a + ((u : X) + (v : X)))) volume ∧
    (∫⁻ x, f x) = ∫⁻ u : U, ∫⁻ v : V, f (a + ((u : X) + (v : X))) := by
  intro a f hf
  have hp := affine_preserving U V h a
  have hg := hf.comp_quasiMeasurePreserving hp.quasiMeasurePreserving
  refine ⟨hg.lintegral_prod_right', Eq.trans ?_ (lintegral_prod _ hg)⟩
  rw [← hp.map_eq] at hf ⊢
  exact lintegral_map' hf hp.measurable.aemeasurable

theorem fubini : ∀ (a : X)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (f : X → Y), Integrable f →
    (∀ᵐ u : U, Integrable (fun v : V => f (a + ((u : X) + (v : X))))) ∧
    Integrable (fun u : U => ∫ v : V, f (a + ((u : X) + (v : X)))) ∧
    (∫ x, f x) = ∫ u : U, ∫ v : V, f (a + ((u : X) + (v : X))) := by
  intro a Y _ _ _ f hf
  have hp := affine_preserving U V h a
  have hg := hp.integrable_comp_of_integrable hf
  refine ⟨hg.prod_right_ae, hg.integral_prod_left, Eq.trans ?_ (integral_prod _ hg)⟩
  rw [← hp.map_eq] at hf ⊢
  exact integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable

theorem null_sections : ∀ (a : X) (s : Set X),
    volume s = 0 → ∀ᵐ u : U, volume {v : V | a + ((u : X) + (v : X)) ∈ s} = 0 := by
  intro a s hs
  exact Measure.measure_ae_null_of_prod_null
    ((affine_preserving U V h a).quasiMeasurePreserving.preimage_null hs)

theorem completed_sections : ∀ (a : X) (s : Set X),
    NullMeasurableSet s volume →
    (∀ᵐ u : U, NullMeasurableSet {v : V | a + ((u : X) + (v : X)) ∈ s} volume) ∧
    AEMeasurable (fun u : U => volume {v : V | a + ((u : X) + (v : X)) ∈ s}) volume ∧
    volume s = ∫⁻ u : U, volume {v : V | a + ((u : X) + (v : X)) ∈ s} := by
  intro a s hs
  have hp := affine_preserving U V h a
  have ht := hs.preimage hp.quasiMeasurePreserving
  refine ⟨?_, ?_, (hp.measure_preimage hs).symm.trans (Measure.prod_apply₀ ht)⟩
  · obtain ⟨t, htm, he⟩ := ht
    filter_upwards [Measure.ae_ae_of_ae_prod he] with u hu
    exact ⟨Prod.mk u ⁻¹' t, measurable_prodMk_left htm, hu⟩
  · obtain ⟨t, htm, he⟩ := ht
    refine ⟨fun u => (volume : Measure V) (Prod.mk u ⁻¹' t), measurable_measure_prodMk_left htm, ?_⟩
    filter_upwards [Measure.ae_ae_of_ae_prod he] with u hu
    exact measure_congr hu

end A056.OrthogonalVolumeSplit
