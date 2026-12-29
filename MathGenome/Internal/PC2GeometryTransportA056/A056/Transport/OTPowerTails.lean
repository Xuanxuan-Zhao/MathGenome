import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPowerTails
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTMoments
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTDensityVersions
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

open MeasureTheory Filter
open scoped ENNReal
namespace A056.OT

private lemma fractionalLp {X : Type*} [MeasurableSpace X] {m : Measure X}
    {f : X → ℝ} (hf : Integrable f m) (hn : ∀ x, 0 ≤ f x) {a : ℝ} (ha : 0 < a) :
    MemLp (fun x => f x ^ a) (ENNReal.ofReal (1 / a)) m ∧
    (fun x => (f x ^ a) ^ (1 / a)) = f := by
  have he : (fun x => (f x ^ a) ^ (1 / a)) = f := by
    funext x
    rw [← Real.rpow_mul (hn x), mul_one_div_cancel ha.ne', Real.rpow_one]
  refine ⟨?_, he⟩
  have h0 := (ENNReal.ofReal_pos.mpr (one_div_pos.mpr ha)).ne'
  rw [← memLp_norm_rpow_iff _ h0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (one_div_nonneg.mpr ha.le),
    ENNReal.div_self h0 ENNReal.ofReal_ne_top, memLp_one_iff_integrable]
  · exact hf.congr (ae_of_all _ fun x => by
      dsimp only
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hn x) a)]
      exact (congrFun he x).symm)
  · exact (hf.aemeasurable.pow_const a).aestronglyMeasurable

private lemma fractionalHolder {X : Type*} [MeasurableSpace X] {m : Measure X}
    {f g : X → ℝ} (hf : Integrable f m) (hg : Integrable g m)
    (hn : ∀ x, 0 ≤ f x) (hk : ∀ x, 0 ≤ g x) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    Integrable (fun x => f x ^ a * g x ^ b) m ∧
    (∫ x, f x ^ a * g x ^ b ∂m) ≤ (∫ x, f x ∂m) ^ a * (∫ x, g x ∂m) ^ b := by
  obtain ⟨hu, eu⟩ := fractionalLp hf hn ha
  obtain ⟨hv, ev⟩ := fractionalLp hg hk hb
  have hc := Real.holderConjugate_one_div ha hb hab
  have := hc.ennrealOfReal
  refine ⟨hu.integrable_mul hv, ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (ae_of_all _ fun x => Real.rpow_nonneg (hn x) a)
    (ae_of_all _ fun x => Real.rpow_nonneg (hk x) b) hu hv
  rw [eu, ev, one_div_one_div, one_div_one_div] at h
  exact h

theorem powerTails : Spec.powerTails := by
  intro d q hd hq h1 μ ρ hm hr he
  have h0 : 0 < q := lt_of_le_of_lt (by positivity) hq
  have hb := sub_pos.mpr h1
  have hdq : (Module.finrank ℝ (E d) : ℝ) < 2 * q / (1 - q) := by
    simp only [E, finrank_euclideanSpace_fin]
    rw [lt_div_iff₀ hb]
    have ht := (div_lt_iff₀ (by positivity : (0 : ℝ) < d + 2)).mp hq
    linarith
  let g := fun x : E d => (1 + ‖x‖ ^ 2) ^ (-q / (1 - q))
  have hg : Integrable g := by
    have h := integrable_rpow_neg_one_add_norm_sq (μ := volume) hdq
    rw [show -(2 * q / (1 - q)) / 2 = -q / (1 - q) by ring] at h
    exact h
  have hs : Integrable (fun x => ‖x‖ ^ 2) (μ : Measure (E d)) := by
    simpa only [Real.rpow_two] using
      (euclideanMomentIff (p := 2) (by norm_num) μ).mp hm
  let f := fun x => (ρ x).toReal * (1 + ‖x‖ ^ 2)
  have hf : Integrable f := by
    apply (integrable_withDensity_iff_integrable_smul₀' hr (density_bounds hr he).1
      (g := fun x => 1 + ‖x‖ ^ 2)).mp
    rw [he]
    exact (integrable_const _).add hs
  have ef : (∫ x, f x) = 1 + ∫ x, ‖x‖ ^ 2 ∂(μ : Measure (E d)) := by
    unfold f
    rw [← density_real_integral hr he (fun x => 1 + ‖x‖ ^ 2),
      integral_add (integrable_const _) hs]
    simp
  have hp := fractionalHolder hf hg (fun x => by unfold f; positivity)
    (fun x => by unfold g; positivity) h0 hb (by ring)
  have eq : (fun x => f x ^ q * g x ^ (1 - q)) = fun x => (ρ x).toReal ^ q := by
    funext x
    dsimp only [f, g]
    have hw : 0 < 1 + ‖x‖ ^ 2 := by positivity
    rw [Real.mul_rpow ENNReal.toReal_nonneg hw.le, ← Real.rpow_mul hw.le,
      div_mul_cancel₀ _ hb.ne', mul_assoc, ← Real.rpow_add hw, add_neg_cancel,
      Real.rpow_zero, mul_one]
  rw [eq, ef] at hp
  exact ⟨hg, hp⟩

theorem integrableNegativePart : Spec.integrableNegativePart := by
  intro d q hd hq h1 μ ρ hm hr he f C hf hle
  have hi := (powerTails hd hq h1 hm hr he).2.1
  have hu : Integrable (fun x => (ρ x).toReal) := by
    apply integrable_toReal_of_lintegral_ne_top hr
    rw [← setLIntegral_univ, ← withDensity_apply ρ MeasurableSet.univ, he]
    exact measure_ne_top _ _
  exact ((hu.add hi).const_mul C).mono_nonneg hf (ae_of_all _ fun _ => le_max_right _ _) hle

end A056.OT
