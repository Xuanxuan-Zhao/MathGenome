import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MScaledTest
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MRadialRatio
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Geo05.MRadialRatio

open Geo05.MDistortion
open Geo05.MCoefficients (w_continuous w_pos V_pos)
open Geo05.MScaledTest (h h_measurable h_nonneg lintegral_h lintegral_h_scaled)

/-- Integrating the radial test inequality compares the mass of the inner interval
with that of the outer annulus. The argument also allows mass outside the half-line. -/
theorem radialRatio (K N : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hN : 1 < N) (_hν : ν (Iio 0) = 0)
    (htest : ∀ t : ℝ, t ∈ Ioo 0 1 → ∀ f : ℝ → ℝ, Measurable f → (∀ v, 0 ≤ f v) →
      (∫⁻ u in {u : ℝ | 0 < u ∧ ENNReal.ofReal u < D K N},
        ENNReal.ofReal (f (t * u)) * ENNReal.ofReal (t * w K N (t * u) / w K N u) ∂ν) ≤
        ∫⁻ v, ENNReal.ofReal (f v) ∂ν)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) (hD : ENNReal.ofReal R < D K N) :
    V K N r * (ν (Ioo r R)).toReal ≤
      (V K N R - V K N r) * (ν (Ioo 0 r)).toReal := by
  let T := Ioo (0 : ℝ) 1
  let A := {u : ℝ | 0 < u ∧ ENNReal.ofReal u < D K N}
  let F := fun t v => ENNReal.ofReal (h K N r R t v)
  let G := fun t u => F t (t * u) * ENNReal.ofReal (t * w K N (t * u) / w K N u)
  have hf := h_measurable K N r R hN
  have hF : Measurable (Function.uncurry F) := hf.ennreal_ofReal
  have htu : Measurable (fun p : ℝ × ℝ => p.1 * p.2) := measurable_fst.mul measurable_snd
  have hw := (w_continuous K N hN).measurable
  have hG : Measurable (Function.uncurry G) :=
    (hF.comp (measurable_fst.prodMk htu)).mul
      ((measurable_fst.mul (hw.comp htu)).div (hw.comp measurable_snd)).ennreal_ofReal
  have hintegrated :
      (∫⁻ t in T, ∫⁻ u in A, G t u ∂ν) ≤ ∫⁻ t in T, ∫⁻ v, F t v ∂ν := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    exact htest t ht (h K N r R t)
      (hf.comp (measurable_const.prodMk measurable_id)) (h_nonneg K N r R hr hrR hD t)
  rw [lintegral_lintegral_swap hG.aemeasurable, lintegral_lintegral_swap hF.aemeasurable]
    at hintegrated
  have hleft :
      (∫⁻ u in A, ∫⁻ t in T, G t u ∂volume ∂ν) = ENNReal.ofReal (V K N r) * ν (Ioo r R) := by
    have hA : MeasurableSet A :=
      measurableSet_Ioi.inter (measurable_id.ennreal_ofReal measurableSet_Iio)
    have hsubset : Ioo r R ⊆ A := fun u hu =>
      ⟨hr.trans hu.1, (ENNReal.ofReal_le_ofReal hu.2.le).trans_lt hD⟩
    calc
      (∫⁻ u in A, ∫⁻ t in T, G t u ∂volume ∂ν) =
          ∫⁻ u in A, (Ioo r R).indicator (fun _ => ENNReal.ofReal (V K N r)) u ∂ν := by
        apply setLIntegral_congr_fun hA
        intro u hu
        simpa only [indicator_apply] using lintegral_h_scaled K N r R hN hr hrR hD u hu.1 hu.2
      _ = ENNReal.ofReal (V K N r) * ν (Ioo r R) := by
        rw [lintegral_indicator_const measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo,
          inter_eq_left.mpr hsubset]
  have hright :
      (∫⁻ v, ∫⁻ t in T, F t v ∂volume ∂ν) =
        ENNReal.ofReal (V K N R - V K N r) * ν (Ioo 0 r) := by
    calc
      (∫⁻ v, ∫⁻ t in T, F t v ∂volume ∂ν) =
          ∫⁻ v, (Ioo 0 r).indicator (fun _ => ENNReal.ofReal (V K N R - V K N r)) v ∂ν := by
        apply lintegral_congr
        intro v
        simpa only [indicator_apply] using lintegral_h K N r R hN hr hrR hD v
      _ = _ := lintegral_indicator_const measurableSet_Ioo _
  rw [hleft, hright] at hintegrated
  have hVr : 0 ≤ V K N r :=
    (V_pos K N r hN hr ((ENNReal.ofReal_le_ofReal hrR.le).trans_lt hD)).2.le
  have hdiff : 0 ≤ V K N R - V K N r := by
    have hc := w_continuous K N hN
    have hadd : V K N r + (∫ u in r..R, w K N u) = V K N R :=
      intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) 0 r) (hc.intervalIntegrable r R)
    rw [← hadd, add_sub_cancel_left]
    exact intervalIntegral.integral_nonneg hrR.le fun u hu =>
      (w_pos K N u (hr.trans_le hu.1) ((ENNReal.ofReal_le_ofReal hu.2).trans_lt hD)).le
  have hfinite : ENNReal.ofReal (V K N R - V K N r) * ν (Ioo 0 r) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hVr, ENNReal.toReal_ofReal hdiff]
    using ENNReal.toReal_mono hfinite hintegrated

end Geo05.MRadialRatio
