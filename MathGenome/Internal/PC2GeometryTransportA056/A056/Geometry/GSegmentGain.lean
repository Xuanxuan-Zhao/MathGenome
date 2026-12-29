import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GOrthogonalSlices
import Mathlib.Algebra.Order.Group.Pointwise.Interval
open MeasureTheory Set
open scoped Pointwise ENNReal InnerProductSpace
namespace A056.Geometry.GSegmentGain

private theorem length_gain {S : Set ℝ} (hc : IsCompact S) (hv : Convex ℝ S)
    (hn : S.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    volume (S + Icc 0 t) = volume S + ENNReal.ofReal t := by
  have hab := csInf_le hc.bddBelow (hc.sSup_mem hn)
  have h : S = Icc (sInf S) (sSup S) :=
    Subset.antisymm (fun _ hx => ⟨csInf_le hc.bddBelow hx, le_csSup hc.bddAbove hx⟩)
      (hv.ordConnected.out (hc.sInf_mem hn) (hc.sSup_mem hn))
  rw [h, Icc_add_Icc hab ht, add_zero, Real.volume_Icc, Real.volume_Icc,
    add_sub_right_comm, ENNReal.ofReal_add (sub_nonneg.mpr hab) ht]

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {e : X}

private theorem line_coordinates (he : ‖e‖ = 1) :
    ∃ f : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ e), ∀ r, (f r : X) = r • e := by
  let g : ℝ →ₗᵢ[ℝ] (ℝ ∙ e) :=
    { (LinearMap.toSpanSingleton ℝ X e).codRestrict (ℝ ∙ e)
        (fun r => Submodule.mem_span_singleton.mpr ⟨r, rfl⟩) with
      norm_map' := by
        intro r
        change ‖r • e‖ = ‖r‖
        rw [norm_smul, he, mul_one] }
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp x.property
    exact ⟨r, Subtype.ext hr⟩
  exact ⟨LinearIsometryEquiv.ofSurjective g hg, fun r => rfl⟩

private theorem scaled_segment (e : X) {t : ℝ} (ht : 0 ≤ t) :
    t • segment ℝ (0 : X) e = (fun r : ℝ => r • e) '' Icc 0 t := by
  rw [← segment_eq_Icc ht, segment_eq_image, segment_eq_image, image_image]
  change (fun x : X => t • x) '' _ = _
  rw [image_image]
  simp only [smul_zero, zero_add, smul_eq_mul, smul_smul, mul_comm t, mul_zero]

private theorem fiber_sum (K : Set X) (y e : X) {t : ℝ} (ht : 0 ≤ t) :
    {r : ℝ | y + r • e ∈ K + t • segment ℝ (0 : X) e} =
      {r : ℝ | y + r • e ∈ K} + Icc 0 t := by
  rw [scaled_segment e ht]
  ext r
  constructor
  · rintro ⟨k, hk, _, ⟨a, ha, rfl⟩, heq⟩
    refine ⟨r - a, ?_, a, ha, sub_add_cancel _ _⟩
    change y + (r - a) • e ∈ K
    rw [sub_smul, ← add_sub_assoc, ← heq, add_sub_cancel_right]
    exact hk
  · rintro ⟨b, hb, a, ha, rfl⟩
    exact ⟨_, hb, _, ⟨a, ha, rfl⟩, by simp only [add_smul, add_assoc]⟩

variable [FiniteDimensional ℝ X]

private theorem fiber_nonempty (K : Set X) (y : (ℝ ∙ e)ᗮ) :
    {r : ℝ | (y : X) + r • e ∈ K}.Nonempty ↔
      y ∈ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto '' K := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨(y : X) + r • e, hr, ?_⟩
    rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
        (show r • e ∈ ℝ ∙ e from Submodule.mem_span_singleton.mpr ⟨r, rfl⟩), add_zero]
  · rintro ⟨x, hx, rfl⟩
    have h := Submodule.sub_starProjection_mem_orthogonal (K := (ℝ ∙ e)ᗮ) x
    rw [Submodule.orthogonal_orthogonal] at h
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h
    refine ⟨r, ?_⟩
    change (ℝ ∙ e)ᗮ.starProjection x + r • e ∈ K
    rw [hr, add_sub_cancel]
    exact hx

private theorem fiber_gain {K : Set X} (hc : IsCompact K) (hv : Convex ℝ K)
    (he : ‖e‖ = 1) {t : ℝ} (ht : 0 ≤ t) (y : (ℝ ∙ e)ᗮ) :
    volume {r : ℝ | (y : X) + r • e ∈ K + t • segment ℝ (0 : X) e} =
      volume {r : ℝ | (y : X) + r • e ∈ K} +
      ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto '' K).indicator (fun _ => ENNReal.ofReal t) y := by
  rw [fiber_sum K y e ht]
  by_cases hy : y ∈ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto '' K
  · rw [indicator_of_mem hy]
    apply length_gain _ _ ((fiber_nonempty K y).mpr hy) ht
    · exact ((IsometryEquiv.addLeft (y : X)).isometry.comp
        (LinearIsometry.toSpanSingleton ℝ X he).isometry).isClosedEmbedding.isCompact_preimage hc
    · intro a ha b hb u v hu hv' huv
      have h := hv (show (y : X) + a • e ∈ K from ha)
        (show (y : X) + b • e ∈ K from hb) hu hv' huv
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, huv, one_smul,
        smul_smul, smul_smul, ← add_smul] at h
      exact h
  · rw [indicator_of_notMem hy, not_nonempty_iff_eq_empty.mp
        (mt (fiber_nonempty K y).mp hy)]
    simp

variable [MeasurableSpace X] [BorelSpace X]

private theorem volume_fibers (he : ‖e‖ = 1) {S : Set X} (hc : IsCompact S) :
    volume S = ∫⁻ y : (ℝ ∙ e)ᗮ, volume {r : ℝ | (y : X) + r • e ∈ S} := by
  rw [GOrthogonalSlices.volume_sections (ℝ ∙ e) 0 S hc.measurableSet.nullMeasurableSet]
  obtain ⟨f, hf⟩ := line_coordinates he
  apply lintegral_congr
  intro y
  simp only [zero_add]
  have hm : MeasurableSet {x : ℝ ∙ e | (y : X) + (x : X) ∈ S} :=
    hc.measurableSet.preimage (measurable_const.add measurable_subtype_coe)
  rw [← f.measurePreserving.measure_preimage hm.nullMeasurableSet]
  simp only [preimage_setOf_eq, hf]

theorem volume_add_segment :
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (K : Set X), IsCompact K → Convex ℝ K → ∀ (e : X), ‖e‖ = 1 →
    ∀ (t : ℝ), 0 ≤ t →
    volume (K + t • segment ℝ (0 : X) e) =
      volume K + ENNReal.ofReal t * volume ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto '' K) := by

  intro X _ _ _ _ _ K hc hv e he t ht
  have hs : IsCompact (t • segment ℝ (0 : X) e) := by
    rw [scaled_segment e ht]
    exact isCompact_Icc.image (continuous_id.smul continuous_const)
  have hm := (hc.image (ℝ ∙ e)ᗮ.orthogonalProjectionOnto.continuous).measurableSet
  rw [volume_fibers he (hc.add hs), volume_fibers he hc,
    ← lintegral_indicator_const hm, ← lintegral_add_right _ (measurable_const.indicator hm)]
  exact lintegral_congr (fiber_gain hc hv he ht)

end A056.Geometry.GSegmentGain
