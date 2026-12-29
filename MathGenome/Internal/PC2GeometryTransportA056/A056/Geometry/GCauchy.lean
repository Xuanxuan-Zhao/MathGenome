import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GCauchy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSegmentGain
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSurfaceVariation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.TangentCone.Real

open MeasureTheory
open scoped RealInnerProductSpace Pointwise
namespace A056.Geometry

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {m : ℕ}
local notation "S" => Metric.sphere (0 : V) 1

omit [MeasurableSpace V] [BorelSpace V] in
private lemma segment_support_half (L : ConvexBody V) (u : V)
    (hL : (L : Set V) = segment ℝ 0 u) (v : V) :
    bodySupport L v = (1 / 2 : ℝ) * (⟪u, v⟫ + |⟪u, v⟫|) := by
  have h0 : (0 : V) ∈ L := by rw [← SetLike.mem_coe, hL]; exact left_mem_segment ℝ 0 u
  have hu : u ∈ L := by rw [← SetLike.mem_coe, hL]; exact right_mem_segment ℝ 0 u
  have hn := inner_le_bodySupport h0 v
  rw [inner_zero_left] at hn
  have hp := inner_le_bodySupport hu v
  obtain ⟨x, hx, he⟩ := (support_max L v).1
  rw [hL, segment_eq_image] at hx
  obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := hx
  simp only [smul_zero, zero_add, real_inner_smul_left] at he
  rcases le_total 0 ⟪u, v⟫ with h | h
  · rw [abs_of_nonneg h]
    linarith [mul_le_mul_of_nonneg_right ht' h]
  · rw [abs_of_nonpos h]
    linarith [mul_nonpos_of_nonneg_of_nonpos ht h]

theorem cauchy_projection (hd : Module.finrank ℝ V = m + 1) (hm : 1 ≤ m)
    (K : ConvexBody V) (u : V) (hu : ‖u‖ = 1) :
    volume.real ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto '' (K : Set V)) =
      (1 / 2 : ℝ) * ∫ v : S, |⟪u, v.val⟫|
        ∂(mixedAreaMeasure (fun _ : Fin m => K) : Measure S) := by
  let L : ConvexBody V := ⟨segment ℝ 0 u, convex_segment _ _, by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop), ⟨0, left_mem_segment ℝ 0 u⟩⟩
  let P := (ℝ ∙ u)ᗮ.orthogonalProjectionOnto '' (K : Set V)
  have hc : IsCompact P := K.isCompact.image (ℝ ∙ u)ᗮ.orthogonalProjectionOnto.continuous
  have ha : HasDerivAt (fun t : ℝ => volume.real (K : Set V) + t * volume.real P)
      (volume.real P) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (volume.real P)).const_add
      (volume.real (K : Set V)))
  have hb : HasDerivWithinAt (fun t : ℝ => volume.real ((K + t • L : ConvexBody V) : Set V))
      (volume.real P) (Set.Ici 0) 0 := by
    apply ha.hasDerivWithinAt.congr_of_mem _ Set.self_mem_Ici
    intro t ht
    change (volume ((K : Set V) + t • segment ℝ 0 u)).toReal = _
    rw [GSegmentGain.volume_add_segment _ K.isCompact K.convex u hu t ht,
      ENNReal.toReal_add K.isCompact.measure_lt_top.ne
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc.measure_lt_top.ne),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal ht]
    rfl
  let μ := (mixedAreaMeasure (fun _ : Fin m => K) : Measure S)
  have hi : Integrable (fun v : S => v.val) μ :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf : Integrable (fun v : S => ⟪u, v.val⟫) μ :=
    (continuous_const.inner continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hz : (∫ v : S, ⟪u, v.val⟫ ∂μ) = 0 := by
    change (∫ v : S, (innerSL ℝ u) v.val ∂μ) = 0
    rw [ContinuousLinearMap.integral_comp_comm _ hi, show (∫ v : S, v.val ∂μ) = 0 from
      mixedAreaMeasure_centroid hd hm (fun _ => K), map_zero]
  calc
    volume.real P = ∫ v : S, bodySupport L v.val ∂μ :=
      (hb.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        ((surface_firstVariation hd hm K L).derivWithin (uniqueDiffWithinAt_Ici 0))
    _ = _ := by
      simp_rw [segment_support_half L u rfl]
      rw [integral_const_mul, integral_add hf hf.abs, hz, zero_add]

end A056.Geometry
