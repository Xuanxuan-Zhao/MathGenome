import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTQuantileDerivative
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTQuantileLaw
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTDensityVersions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.Monotone

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace A056.Transport

theorem ae_hasDerivAt_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ → ℝ≥0∞)
    (hp : AEMeasurable p volume) (he : volume.withDensity p = μ) :
    ∀ᵐ x, HasDerivAt (cdf μ) (p x).toReal x := by
  have hi : Integrable (fun x => (p x).toReal) volume := by
    apply integrable_toReal_of_lintegral_ne_top hp
    rw [← setLIntegral_univ, ← withDensity_apply p MeasurableSet.univ, he]
    exact measure_ne_top _ _
  have hc (x : ℝ) : cdf μ x = ∫ t in Iic x, (p t).toReal := by
    unfold cdf
    rw [← he]
    exact withDensity_real_apply_eq_integral hp.restrict
      ((OT.density_bounds hp he).1.mono fun _ ht _ => ht) measurableSet_Iic.nullMeasurableSet
  have hf : cdf μ = fun x => (∫ t in (0 : ℝ)..x, (p t).toReal) + cdf μ 0 := by
    funext x
    rw [← sub_eq_iff_eq_add, hc, hc]
    exact intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hi.locallyIntegrable] with x hx
  rw [hf]
  exact (hx 0).add_const _

theorem quantile_derivative : QuantileDerivativeSpec.quantile_derivative := by
  intro μ hμ p hp he
  have hac : μ ≪ volume := he ▸ withDensity_absolutelyContinuous volume p
  let : NullSingletonClass μ := ⟨fun x => hac (measure_singleton x)⟩
  have hd : ∀ᵐ x ∂uniform01.map (quantile μ), HasDerivAt (cdf μ) (p x).toReal x := by
    rw [map_quantile μ]
    exact hac.ae_le (ae_hasDerivAt_cdf μ p hp he)
  have hm := (measurable_quantile μ).aemeasurable (μ := uniform01)
  have hc := (quantile_monotoneOn μ).countable_not_continuousWithinAt
  have hn : ∀ᵐ s ∂volume, s ∉ {x ∈ Ioo (0 : ℝ) 1 |
      ¬ContinuousWithinAt (quantile μ) (Ioo 0 1) x} :=
    ae_iff.mpr (by simpa [and_assoc] using hc.measure_zero (volume : Measure ℝ))
  filter_upwards [show ∀ᵐ s ∂uniform01, s ∈ Ioo (0 : ℝ) 1 from ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae hn, ae_of_ae_map hm hd,
    OT.density_map_bounds hp he hm (map_quantile μ)] with s hs hcont hder hb
  have hq : ContinuousWithinAt (quantile μ) (Ioo 0 1) s :=
    Classical.byContradiction fun h => hcont ⟨hs, h⟩
  have hu := isOpen_Ioo.mem_nhds hs
  have hnz := (ENNReal.toReal_pos hb.1.ne' hb.2.ne).ne'
  have h := HasDerivAt.of_local_left_inverse (hq.continuousAt hu) hder hnz
    (eventually_of_mem hu fun _ ht => cdf_quantile μ ht)
  exact ⟨h.differentiableAt, by rw [h.deriv, mul_inv_cancel₀ hnz]⟩

end A056.Transport
