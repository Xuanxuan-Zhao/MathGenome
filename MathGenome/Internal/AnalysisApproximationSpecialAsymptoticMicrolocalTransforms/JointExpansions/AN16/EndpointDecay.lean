import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.ComplexPrimitive
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.EndpointDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory Set Filter Topology
namespace JointExpansions.AN16

theorem endpointDecayAtTop {f : ℝ → ℂ} {a : ℝ}
    (hac : ∀ b x : ℝ, a < b → b ≤ x → AbsolutelyContinuousOnInterval f b x)
    (hf : IntegrableOn f (Ioi a)) (hd : IntegrableOn (deriv f) (Ioi a)) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := exists_gt a
  have hi := intervalIntegral_tendsto_integral_Ioi b
    (hd.mono_set (Ioi_subset_Ioi hb.le)) tendsto_id
  have hlim : Tendsto f atTop (𝓝 ((∫ t in Ioi b, deriv f t) + f b)) := by
    apply (hi.add_const (f b)).congr'
    filter_upwards [eventually_ge_atTop b] with x hx
    exact (eq_sub_iff_add_eq.mp (complexFTC (hac b x hb hx)).2.2)
  have hfi : IntegrableAtFilter f atTop := ⟨Ioi a, Ioi_mem_atTop a, hf⟩
  suffices (∫ t in Ioi b, deriv f t) + f b = 0 by rwa [this] at hlim
  apply hfi.eq_zero_of_tendsto _ hlim
  intro s hs
  obtain ⟨c, hc⟩ := mem_atTop_sets.mp hs
  rw [← top_le_iff, ← Real.volume_Ici (a := c)]
  exact measure_mono hc

theorem endpointDecayAtBot {f : ℝ → ℂ} {a : ℝ}
    (hac : ∀ x b : ℝ, x ≤ b → b < a → AbsolutelyContinuousOnInterval f x b)
    (hf : IntegrableOn f (Iio a)) (hd : IntegrableOn (deriv f) (Iio a)) :
    Tendsto f atBot (𝓝 0) := by
  obtain ⟨b, hb⟩ := exists_lt a
  have hi := intervalIntegral_tendsto_integral_Iic b
    (hd.mono_set (Iic_subset_Iio.mpr hb)) tendsto_id
  have hlim : Tendsto f atBot (𝓝 (f b - ∫ t in Iic b, deriv f t)) := by
    apply (hi.const_sub (f b)).congr'
    filter_upwards [eventually_le_atBot b] with x hx
    change f b - (∫ t in x..b, deriv f t) = f x
    rw [(complexFTC (hac x b hx hb)).2.2, sub_sub_cancel]
  have hfi : IntegrableAtFilter f atBot := ⟨Iio a, Iio_mem_atBot a, hf⟩
  suffices f b - (∫ t in Iic b, deriv f t) = 0 by rwa [this] at hlim
  apply hfi.eq_zero_of_tendsto _ hlim
  intro s hs
  obtain ⟨c, hc⟩ := mem_atBot_sets.mp hs
  rw [← top_le_iff, ← Real.volume_Iic (a := c)]
  exact measure_mono hc

theorem endpointDecay {f : ℝ → ℂ}
    (hac : ∀ x y : ℝ, x ≤ y → AbsolutelyContinuousOnInterval f x y)
    (hf : Integrable f) (hd : Integrable (deriv f)) :
    Tendsto f atBot (𝓝 0) ∧ Tendsto f atTop (𝓝 0) :=
  ⟨endpointDecayAtBot (a := 0) (fun x b h _ => hac x b h) hf.integrableOn hd.integrableOn,
   endpointDecayAtTop (a := 0) (fun b x _ h => hac b x h) hf.integrableOn hd.integrableOn⟩

end JointExpansions.AN16
