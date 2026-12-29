import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTRecoverContinuous
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTEmbeddingEntropy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C04_02
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

open MeasureTheory Filter Topology
noncomputable section
namespace A056.OT

variable {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]

private lemma compactTest {m : ℕ → ProbabilityMeasure Z} {ν : ProbabilityMeasure Z}
    (hm : Tendsto m atTop (𝓝 ν)) {f : Z → ℝ} (hf : Continuous f) :
    Tendsto (fun j => ∫ x, f x ∂(m j).toMeasure) atTop (𝓝 (∫ x, f x ∂ν.toMeasure)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm
    (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)

private lemma normalizeLaw (m : ProbabilityMeasure Z) {r : Z → ℝ}
    (hr : Continuous r) (hn : ∀ x, 0 ≤ r x) {z : ℝ}
    (he : (∫ x, r x ∂m.toMeasure) = z) (hz : 0 < z) :
    ∃ μ : Pp Z 2 (by norm_num),
      μ.law.toMeasure = m.toMeasure.withDensity (fun x => ENNReal.ofReal (r x / z)) ∧
      relativeEntropy μ.law m =
        (((∫ x, r x * Real.log (r x) ∂m.toMeasure) / z - Real.log z : ℝ) : EReal) ∧
      ∀ f : Z → ℝ, (∫ x, f x ∂μ.law.toMeasure) =
        (∫ x, r x * f x ∂m.toMeasure) / z := by
  let u := fun x => r x / z
  have hu : Continuous u := hr.div_const _
  have hp (x) : 0 ≤ u x := div_nonneg (hn x) hz.le
  have hi {g : Z → ℝ} (hg : Continuous g) : Integrable g m.toMeasure :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : (∫ x, u x ∂m.toMeasure) = 1 := by
    simp only [u, integral_div, he, div_self hz.ne']
  let ρ : ProbabilityMeasure Z :=
    ⟨m.toMeasure.withDensity (fun x => ENNReal.ofReal (u x)), by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hi hu) (Eventually.of_forall hp), h1,
        ENNReal.ofReal_one]⟩
  obtain ⟨o⟩ := m.nonempty
  have hf : HasFiniteMoment 2 ρ := by
    refine ⟨o, Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)⟩
    fun_prop
  refine ⟨⟨ρ, hf⟩, rfl, ?_, ?_⟩
  · change relativeEntropy ρ m = _
    rw [relativeEntropy_density ρ m hu.measurable.aemeasurable (Eventually.of_forall hp) rfl,
      integral_real (hi (Real.Continuous.mul_log hu))]
    have eq (x) : u x * Real.log (u x) =
        r x * Real.log (r x) / z - u x * Real.log z := by
      by_cases hx : r x = 0
      · simp [u, hx]
      simp only [u, Real.log_div hx hz.ne']
      ring
    simp_rw [eq]
    rw [integral_sub ((hi (Real.Continuous.mul_log hr)).div_const _)
      ((hi hu).mul_const _), integral_div, integral_mul_const, h1, one_mul]
  · intro f
    change (∫ x, f x ∂(m.toMeasure.withDensity (fun x => ENNReal.ofReal (u x)))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hu.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
    apply MeasureTheory.integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [ENNReal.toReal_ofReal (hp x), smul_eq_mul]
      exact div_mul_eq_mul_div _ _ _

theorem recoverContinuous : Spec.recoverContinuous := by
  classical
  intro Z _ _ _ _ m ν hm r hr hn h1 z
  have hz : Tendsto z atTop (𝓝 1) := h1 ▸ compactTest hm hr
  have pos := hz.eventually (lt_mem_nhds zero_lt_one)
  obtain ⟨μ, hμ, eμ, tμ⟩ := normalizeLaw ν hr hn h1 zero_lt_one
  simp only [div_one, Real.log_one, sub_zero] at hμ eμ tμ
  letI : Nonempty (Pp Z 2 (by norm_num)) := ⟨μ⟩
  choose! σ hσ using fun j (h : 0 < z j) => normalizeLaw (m j) hr hn rfl h
  have narrow : Tendsto (fun j => (σ j).law) atTop (𝓝 μ.law) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    rw [tμ]
    have ht := (compactTest hm (hr.mul f.continuous)).div hz one_ne_zero
    rw [div_one] at ht
    apply ht.congr'
    filter_upwards [pos] with j hj
    exact ((hσ j hj).2.2 f).symm
  refine ⟨hz, μ, σ, hμ, ?_, narrow, ?_, ?_⟩
  · filter_upwards [pos] with j hj
    exact ⟨hj, (hσ j hj).1, (hσ j hj).2.1⟩
  · have : Nonempty Z := ν.nonempty
    obtain ⟨o⟩ := ν.nonempty
    obtain ⟨_, hmt, htw⟩ := wassersteinTopology σ μ o
    apply htw
    apply hmt
    exact ⟨narrow, compactTest narrow (by fun_prop)⟩
  · rw [eμ]
    have ht := ((compactTest hm (Real.Continuous.mul_log hr)).div hz one_ne_zero).sub
      (hz.log one_ne_zero)
    rw [div_one, Real.log_one, sub_zero] at ht
    apply (continuous_coe_real_ereal.continuousAt.tendsto.comp ht).congr'
    filter_upwards [pos] with j hj
    exact (hσ j hj).2.1.symm

end A056.OT
