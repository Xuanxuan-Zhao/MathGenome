import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PolarIntegration
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PolarVolumeIntegration
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false

namespace Geo0701.PolarIntegration

open scoped ENNReal
open MeasureTheory Filter
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
open P202.CurvatureData P202.CompletenessData P202.CompleteExponentialData
open P202.CutTimeData P202.CutPolarData P202.PolarVolumeData
open P202.Geometry Specs.Geo0701.PolarIntegration

universe u

theorem polar_measure : polar_measureType.{u} := by
  intro n M _ _ S g hn hc C hC R hR F hF p
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : SecondCountableTopology M := S.topologicalManifold.secondCountable
  have hμ := PolarVolumeIntegration.volume_properties g
  refine ⟨(PolarVolumeIntegration.polarMap_continuous g hc C hC F hF p).measurable, ?_⟩
  exact (PolarVolumeDensity.polar_measure S g hn hc C hC R hR F hF p _ hμ.2.2 hμ.1 hμ.2.1).trans
    (PolarVolumeIntegration.volume_regularDomain g (by omega) hc C hC F hF p)

theorem polar_distance : polar_distanceType.{u} := by
  intro n M _ _ S g hn hc C hC F hF p tv htv
  exact PolarVolumeIntegration.polar_distance g (by omega) hc C hC F hF p tv htv

private theorem ae_eq_on_nonzero_density {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {μ : Measure Y} {P : X → Y} {j : X → ℝ}
    (hj : Measurable j) (hnonneg : ∀ x, 0 ≤ j x)
    (hP : MeasurePreserving P (ν.withDensity fun x => ENNReal.ofReal (j x)) μ)
    {f₁ f₂ : Y → A} (hf : f₁ =ᵐ[μ] f₂) :
    ∀ᵐ x ∂ν, j x ≠ 0 → f₁ (P x) = f₂ (P x) := by
  have heq := hP.quasiMeasurePreserving.ae_eq_comp hf
  filter_upwards [(ae_withDensity_iff hj.ennreal_ofReal).mp heq] with x hx hjx
  exact hx (ENNReal.ofReal_ne_zero_iff.mpr (lt_of_le_of_ne (hnonneg x) (Ne.symm hjx)))

theorem ae_eq_pullback : ae_eq_pullbackType.{u} := by
  intro n M _ _ S g hn hc C hC R hR F hF p
  let : MeasurableSpace M := borel M
  have hP := polar_measure S g hn hc C hC R hR F hF p
  obtain ⟨_, _, hj, hnonneg, _⟩ := PolarVolumeDensity.regularity S g hn hc C hC R hR F hF p
  refine ⟨?_, ?_⟩
  · intro f₁ f₂ hf
    filter_upwards [ae_eq_on_nonzero_density hj hnonneg hP hf] with tv htv
    by_cases h : truncatedDensity g F p tv = 0
    · simp [h]
    · rw [htv h]
  · intro f₁ f₂ hf
    filter_upwards [ae_eq_on_nonzero_density hj hnonneg hP hf] with tv htv
    by_cases h : truncatedDensity g F p tv = 0
    · simp [h]
    · rw [htv h]

theorem lintegral_formula : lintegral_formulaType.{u} := by
  intro n M _ _ S g hn hc C hC R hR F hF p
  let : MeasurableSpace M := borel M
  let := PolarVolumeDensity.sphere_finite g p
  let μ := P202.CutNullData.volume g
  let ν := (volume : Measure ℝ).prod (sphereMeasure g p)
  let P := polarMap g F p
  let w := fun tv => ENNReal.ofReal (truncatedDensity g F p tv)
  have hP : MeasurePreserving P (ν.withDensity w) μ :=
    polar_measure S g hn hc C hC R hR F hF p
  have hw : Measurable w := (PolarVolumeDensity.regularity S g hn hc C hC R hR F hF p).2.2.1.ennreal_ofReal
  dsimp only
  intro f hf
  let h := fun tv => f (P tv) * w tv
  have hh : AEMeasurable h ν := by
    have heq := (ae_eq_pullback S g hn hc C hC R hR F hF p).1 f (hf.mk f) hf.ae_eq_mk
    exact (((hf.measurable_mk.comp hP.measurable).mul hw).aemeasurable).congr heq.symm
  have hmap : (∫⁻ x, f x ∂μ) = ∫⁻ tv, f (P tv) ∂ν.withDensity w := by
    change AEMeasurable f μ at hf
    have hfmap : AEMeasurable f (Measure.map P (ν.withDensity w)) := by
      rwa [hP.map_eq]
    rw [← hP.map_eq]
    exact lintegral_map' hfmap hP.measurable.aemeasurable
  have hprod : (∫⁻ x, f x ∂μ) = ∫⁻ tv, h tv ∂ν := by
    rw [hmap]
    have hcomp : AEMeasurable (fun tv => f (P tv)) (ν.withDensity w) :=
      hf.comp_quasiMeasurePreserving hP.quasiMeasurePreserving
    simpa only [h, Pi.mul_apply, mul_comm] using
      lintegral_withDensity_eq_lintegral_mul₀' hw.aemeasurable hcomp
  exact ⟨hprod, hprod.trans (lintegral_prod h hh), hprod.trans (lintegral_prod_symm h hh)⟩

theorem integrable_iff : integrable_iffType.{u} := by
  intro n M _ _ S g hn hc C hC R hR F hF p
  let : MeasurableSpace M := borel M
  let μ := P202.CutNullData.volume g
  let ν := (volume : Measure ℝ).prod (sphereMeasure g p)
  let P := polarMap g F p
  let j := truncatedDensity g F p
  let w := fun tv => ENNReal.ofReal (j tv)
  have hP : MeasurePreserving P (ν.withDensity w) μ :=
    polar_measure S g hn hc C hC R hR F hF p
  obtain ⟨_, _, hj, hnonneg, _⟩ := PolarVolumeDensity.regularity S g hn hc C hC R hR F hF p
  have hw : Measurable w := hj.ennreal_ofReal
  have hwreal (tv : ℝ × UnitDirection g p) : (w tv).toReal = j tv :=
    ENNReal.toReal_ofReal (hnonneg tv)
  dsimp only
  intro f hf
  refine (hP.integrable_comp hf).symm.trans ?_
  simpa only [Function.comp_apply, hwreal] using
    (integrable_withDensity_iff (μ := ν) hw (by simp [w]) (g := f ∘ P))

theorem integral_formula : integral_formulaType.{u} := by
  intro n M _ _ S g hn hc C hC R hR F hF p
  let : MeasurableSpace M := borel M
  let := PolarVolumeDensity.sphere_finite g p
  let μ := P202.CutNullData.volume g
  let ν := (volume : Measure ℝ).prod (sphereMeasure g p)
  let P := polarMap g F p
  let j := truncatedDensity g F p
  let w := fun tv => ENNReal.ofReal (j tv)
  have hP : MeasurePreserving P (ν.withDensity w) μ :=
    polar_measure S g hn hc C hC R hR F hF p
  obtain ⟨_, _, hj, hnonneg, _⟩ := PolarVolumeDensity.regularity S g hn hc C hC R hR F hF p
  have hw : Measurable w := hj.ennreal_ofReal
  have hwreal (tv : ℝ × UnitDirection g p) : (w tv).toReal = j tv :=
    ENNReal.toReal_ofReal (hnonneg tv)
  dsimp only
  intro f hf
  let h := fun tv => f (P tv) * j tv
  have hh : Integrable h ν :=
    (integrable_iff S g hn hc C hC R hR F hF p f hf.aestronglyMeasurable).mp hf
  have hprod : (∫ x, f x ∂μ) = ∫ tv, h tv ∂ν := by
    calc
      (∫ x, f x ∂μ) = ∫ tv, (f ∘ P) tv ∂ν.withDensity w := by
        have hfmap : AEStronglyMeasurable f (Measure.map P (ν.withDensity w)) := by
          rw [hP.map_eq]
          exact hf.aestronglyMeasurable
        rw [← hP.map_eq]
        exact integral_map hP.measurable.aemeasurable hfmap
      _ = ∫ tv, h tv ∂ν := by
        rw [integral_withDensity_eq_integral_toReal_smul hw (by simp [w])]
        simp only [hwreal, smul_eq_mul, Function.comp_apply, h, mul_comm]
  exact ⟨hh.prod_right_ae, hh.prod_left_ae, hprod,
    hprod.trans (integral_prod h hh), hprod.trans (integral_prod_symm h hh)⟩

end Geo0701.PolarIntegration
