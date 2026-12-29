import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpNarrow
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C04_01
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
namespace A056.OT

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
  [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p}

theorem dist_integral_le_wp (μ ν : Pp X p hp) (f : X →ᵇ ℝ)
    {L : NNReal} (hf : LipschitzWith L f) :
    dist (∫ x, f x ∂μ.law.toMeasure) (∫ x, f x ∂ν.law.toMeasure) ≤ (L : ℝ) * Wp μ ν := by
  obtain ⟨π,hπ,e⟩ := wp_attained μ ν
  obtain ⟨a,b⟩ := mem_couplings_iff.mp hπ
  let d : X × X → ℝ := fun z => dist z.1 z.2
  have hd : AEStronglyMeasurable d π.toMeasure :=
    (continuous_fst.dist continuous_snd).aestronglyMeasurable
  have hp0 := zero_lt_one.trans_le hp
  have hn := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hi : MemLp d (ENNReal.ofReal p) π.toMeasure := by
    rw [← integrable_norm_rpow_iff hd hn ENNReal.ofReal_ne_top]
    simpa only [d, Real.norm_eq_abs, abs_of_nonneg dist_nonneg,
      ENNReal.toReal_ofReal hp0.le] using couplingMoment hp μ.2 ν.2 hπ
  have h1 := ENNReal.one_le_ofReal.mpr hp
  have hdi := hi.integrable h1
  have hle : (∫ z, d z ∂π.toMeasure) ≤ Wp μ ν := by
    have h := ENNReal.toReal_mono hi.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (μ := π.toMeasure) (f := d) h1)
    rw [toReal_eLpNorm, toReal_eLpNorm, lpNorm_one_eq_integral_norm hd,
      lpNorm_eq_integral_norm_rpow_toReal hn ENNReal.ofReal_ne_top hd] at h
    rw [← e]
    simpa only [d, Real.norm_eq_abs, abs_of_nonneg dist_nonneg,
      ENNReal.toReal_ofReal hp0.le, one_div] using h
  have ia : Integrable (fun z : X × X => f z.1) π.toMeasure :=
    (f.integrable (μ := π.toMeasure.map Prod.fst)).comp_measurable measurable_fst
  have ib : Integrable (fun z : X × X => f z.2) π.toMeasure :=
    (f.integrable (μ := π.toMeasure.map Prod.snd)).comp_measurable measurable_snd
  rw [← a, ← b, MeasureTheory.integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable,
    MeasureTheory.integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable,
    dist_eq_norm, ← integral_sub ia ib]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle L.coe_nonneg)
  rw [← integral_const_mul]
  apply integral_mono (ia.sub ib).norm (hdi.const_mul _)
  intro z
  simpa only [dist_eq_norm, Pi.sub_apply] using hf.dist_le_mul z.1 z.2

theorem wpNarrow : Spec.wpNarrow := by
  intro X _ _ _ _ _ _ p hp μ ν o h
  constructor
  · apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
    rintro f hb ⟨L,hL⟩
    apply tendsto_iff_dist_tendsto_zero.mpr
    have ht := h.const_mul (L : ℝ)
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => dist_nonneg) (fun j => dist_integral_le_wp (μ j) ν ⟨⟨f,hL.continuous⟩,hb⟩ hL)
  · obtain ⟨δ,hδ,e⟩ := wp_dirac ν o
    have eq (ρ : Pp X p hp) : (∫ x, dist o x ^ p ∂ρ.law.toMeasure) = dist ρ δ ^ p := by
      obtain ⟨η,hη,he⟩ := wp_dirac ρ o
      have heq : η = δ := Subtype.ext (ProbabilityMeasure.toMeasure_injective (hη.trans hδ.symm))
      subst η
      exact he.symm
    simp_rw [eq]
    have ht : Tendsto μ atTop (𝓝 ν) := tendsto_iff_dist_tendsto_zero.mpr h
    exact (ht.dist tendsto_const_nhds).rpow_const (Or.inr (zero_le_one.trans hp))

end A056.OT
