import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GAreaNecessary
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSurfaceVariation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSegmentGain
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GVolumeInterior

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Pointwise ENNReal Topology
noncomputable section
universe u
namespace A056.Geometry
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {m : ℕ}
local notation "S" => Metric.sphere (0 : V) 1

private def rayBody (e : V) : ConvexBody V :=
  ⟨segment ℝ 0 e, convex_segment _ _, by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop), ⟨0, left_mem_segment ..⟩⟩

private lemma gain (hd : Module.finrank ℝ V = m + 1) (hm : 1 ≤ m)
    (K : ConvexBody V) (e : V) (he : ‖e‖ = 1) :
    (∫ x : S, bodySupport (rayBody e) x.val
       ∂(mixedAreaMeasure (fun _ : Fin m => K) : Measure S)) =
      volume.real ((K + rayBody e : ConvexBody V) : Set V) - volume.real (K : Set V) := by
  let f := (stdOrthonormalBasis ℝ V).repr
  have vol (A : Set V) : volume (f '' A) = volume A := by
    rw [← f.measurePreserving.measure_preimage_emb f.toHomeomorph.measurableEmbedding,
      preimage_image_eq _ f.injective]
  let P := (ℝ ∙ f e)ᗮ.orthogonalProjectionOnto '' (f '' (K : Set V))
  have hc := K.isCompact.image f.continuous
  have hp : IsCompact P := hc.image (ℝ ∙ f e)ᗮ.orthogonalProjectionOnto.continuous
  have eq (t : ℝ) (ht : 0 ≤ t) :
      volume.real ((K + t • rayBody e : ConvexBody V) : Set V) =
        volume.real (K : Set V) + t * volume.real P := by
    have hs : f '' segment ℝ 0 e = segment ℝ 0 (f e) := by
      rw [← map_zero f]
      exact image_segment ℝ f.toLinearEquiv.toLinearMap.toAffineMap 0 e
    have h := GSegmentGain.volume_add_segment _ hc
      (K.convex.linear_image f.toLinearEquiv.toLinearMap) (f e) (by rwa [f.norm_map]) t ht
    rw [Measure.real, ← vol, ConvexBody.coe_add, ConvexBody.coe_smul, image_add,
      image_smul_set, show (rayBody e : Set V) = segment ℝ 0 e from rfl, hs, h,
      ENNReal.toReal_add hc.measure_lt_top.ne
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp.measure_lt_top.ne),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal ht, vol]
    rfl
  have d : HasDerivWithinAt
      (fun t : ℝ => volume.real ((K + t • rayBody e : ConvexBody V) : Set V))
      (volume.real P) (Ici 0) 0 := by
    have a := (((hasDerivAt_id' (0 : ℝ)).mul_const (volume.real P)).const_add
      (volume.real (K : Set V)))
    rw [one_mul] at a
    exact a.hasDerivWithinAt.congr eq (eq 0 le_rfl)
  rw [← (surface_firstVariation hd hm K (rayBody e)).derivWithin (uniqueDiffWithinAt_Ici 0),
    d.derivWithin (uniqueDiffWithinAt_Ici 0)]
  have h := eq 1 zero_le_one
  rw [show (1 : ℝ) • rayBody e = rayBody e from one_smul NNReal (rayBody e), one_mul] at h
  rw [h, add_sub_cancel_left]

private lemma degenerate_direction (hd : Module.finrank ℝ V = m + 1) (hm : 1 ≤ m)
    (K : ConvexBody V) (hi : ¬ (interior (K : Set V)).Nonempty) :
    ∃ e : V, ‖e‖ = 1 ∧ volume ((K + rayBody e : ConvexBody V) : Set V) = 0 ∧
      volume ((K + rayBody (-e) : ConvexBody V) : Set V) = 0 := by
  let A := affineSpan ℝ (K : Set V)
  obtain ⟨x, hx⟩ := K.nonempty
  have hA : x ∈ A := subset_affineSpan ℝ _ hx
  have hn : A ≠ ⊤ := mt (interior_nonempty_iff_affineSpan_top _ K.isCompact K.convex).mpr hi
  obtain ⟨D, hle, hproper, hne⟩ :
      ∃ D : Submodule ℝ V, A.direction ≤ D ∧ D ≠ ⊤ ∧ D ≠ ⊥ := by
    by_cases h : A.direction = ⊥
    · have : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ V)
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      refine ⟨ℝ ∙ v, h ▸ bot_le, ?_, ?_⟩
      · intro ht
        have q := finrank_span_singleton (K := ℝ) hv
        rw [ht, finrank_top] at q
        omega
      · intro hb
        have q := Submodule.mem_span_singleton_self (R := ℝ) v
        rw [hb, Submodule.mem_bot] at q
        exact hv q
    · exact ⟨A.direction, le_rfl, fun ht => hn
        ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x, hA⟩).mp ht), h⟩
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let e := ‖v‖⁻¹ • v
  have he : e ∈ D := D.smul_mem _ hv
  have hz (w : V) (hw : w ∈ D) :
      volume ((K + rayBody w : ConvexBody V) : Set V) = 0 := by
    have hz : volume ((fun z => z + -x) ⁻¹' (D : Set V)) = 0 := by
      rw [measure_preimage_add_right, Measure.addHaar_submodule volume D hproper]
    refine measure_mono_null ?_ hz
    rw [ConvexBody.coe_add]
    rintro _ ⟨y, hy, z, hz, rfl⟩
    change y + z + -x ∈ D
    rw [add_right_comm, ← sub_eq_add_neg]
    exact D.add_mem (hle (AffineSubspace.vsub_mem_direction
      (show y ∈ A from subset_affineSpan ℝ _ hy) hA))
      (D.convex.segment_subset D.zero_mem hw hz)
  refine ⟨e, ?_, hz e he, hz (-e) (D.neg_mem he)⟩
  simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]

theorem surface_interior_iff (hd : Module.finrank ℝ V = m + 1) (hm : 1 ≤ m)
    (K : ConvexBody V) :
    let μ := (mixedAreaMeasure (fun _ : Fin m => K) : Measure S)
    (interior (K : Set V)).Nonempty ↔
      (∫ x, x.val ∂μ) = 0 ∧ ∀ e : V, ‖e‖ = 1 → 0 < μ {x | ⟪e, x.val⟫ ≠ 0} := by
  intro μ
  constructor
  · intro hi
    refine ⟨mixedAreaMeasure_centroid hd hm _, fun e he => ?_⟩
    have sub : (K : Set V) ⊆ ((K + rayBody e : ConvexBody V) : Set V) := by
      intro x hx
      exact ⟨x, hx, 0, left_mem_segment .., add_zero x⟩
    have strict : (K : Set V) ⊂ ((K + rayBody e : ConvexBody V) : Set V) := by
      refine ⟨sub, fun h => ?_⟩
      obtain ⟨x, hx, hmax⟩ := (support_max K e).1
      have b := inner_le_bodySupport (K := K)
        (h (show x + e ∈ ((K + rayBody e : ConvexBody V) : Set V) from
          ⟨x, hx, e, right_mem_segment .., rfl⟩)) e
      change ⟪x, e⟫ = _ at hmax
      rw [inner_add_left, hmax, real_inner_self_eq_norm_sq, he] at b
      norm_num at b
    have hlt := volume_lt_of_ssubset _ K.isCompact K.convex _ (K + rayBody e).isCompact
      (K + rayBody e).convex strict (hi.mono (interior_mono sub))
    have hpos := ENNReal.toReal_lt_toReal K.isCompact.measure_lt_top.ne
      (K + rayBody e).isCompact.measure_lt_top.ne |>.mpr hlt
    by_contra! hz
    have ha : ∀ᵐ x ∂μ, ⟪e, x.val⟫ = 0 := ae_iff.mpr (nonpos_iff_eq_zero.mp hz)
    have hzero : (∫ x : S, bodySupport (rayBody e) x.val ∂μ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ha] with x hx
      obtain ⟨y, hy, hmax⟩ := (support_max (rayBody e) x.val).1
      change ⟪y, x.val⟫ = _ at hmax
      change y ∈ segment ℝ (0 : V) e at hy
      obtain ⟨a, b, _, _, _, rfl⟩ := hy
      simp [← hmax, real_inner_smul_left, hx]
    exact (sub_pos.mpr hpos).ne' ((gain hd hm K e he).symm.trans hzero)
  · rintro ⟨_, hmass⟩
    by_contra hi
    obtain ⟨e, he, hp, hn⟩ := degenerate_direction hd hm K hi
    have hK : volume (K : Set V) = 0 := not_lt.mp
      (mt (volume_pos_iff_interior_nonempty _ K.isCompact K.convex).mp hi) |>.antisymm bot_le
    have side (w : V) (hw : ‖w‖ = 1)
        (hz : volume ((K + rayBody w : ConvexBody V) : Set V) = 0) :
        ∀ᵐ x ∂μ, ⟪w, x.val⟫ ≤ 0 := by
      have hg := gain hd hm K w hw
      rw [Measure.real, Measure.real, hz, hK, sub_self] at hg
      have hnneg : 0 ≤ fun x : S => bodySupport (rayBody w) x.val := by
        intro x
        simpa using inner_le_bodySupport (K := rayBody w)
          (show (0 : V) ∈ rayBody w from left_mem_segment ..) x.val
      have ha := (integral_eq_zero_iff_of_nonneg (μ := μ) hnneg
        (((continuous_bodySupport (rayBody w)).comp continuous_subtype_val).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))).mp hg
      filter_upwards [ha] with x hx
      exact (inner_le_bodySupport (K := rayBody w)
        (show w ∈ rayBody w from right_mem_segment ..) x.val).trans hx.le
    apply (hmass e he).ne'
    suffices ha : ∀ᵐ x ∂μ, ⟪e, x.val⟫ = 0 from ae_iff.mp ha
    filter_upwards [side e he hp, side (-e) (by rwa [norm_neg]) hn] with x hx hy
    rw [inner_neg_left, neg_nonpos] at hy
    exact le_antisymm hx hy

end A056.Geometry
