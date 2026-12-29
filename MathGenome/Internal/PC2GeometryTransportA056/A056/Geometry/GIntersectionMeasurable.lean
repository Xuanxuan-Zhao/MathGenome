import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GIntersectionMeasurable
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSteiner
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PlaneData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GMotions
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
open MeasureTheory Metric Filter Topology
open scoped InnerProductSpace
namespace A056.Geometry
variable {n k j : ℕ}

private lemma dimE (n : ℕ) : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin

private lemma boundByBody (hj : j ≤ n) (B : ConvexBody (E n)) {S : Set (E n)}
    (hs : S ⊆ B) : ‖intrinsicVolumeSet j S‖ ≤ intrinsicVolume j B := by
  by_cases h : ∃ A : ConvexBody (E n), (A : Set (E n)) = S
  · obtain ⟨A,rfl⟩ := h
    rw [intrinsicVolumeSet_coe, Real.norm_of_nonneg (intrinsicVolume_nonneg (dimE n) hj A)]
    exact intrinsicVolume_mono (dimE n) hj A B hs
  · rw [intrinsicVolumeSet, dite_eq_right h, norm_zero]
    exact intrinsicVolume_nonneg (dimE n) hj B

private lemma outerBound (hj : j ≤ n) {S : Set (E n)} (hc : IsCompact S)
    (hv : Convex ℝ S) {a : ℝ} (ha : intrinsicVolumeSet j S < a) :
    ∃ U : Set (E n), IsOpen U ∧ S ⊆ U ∧
      ∀ T : Set (E n), T ⊆ U → intrinsicVolumeSet j T < a := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · refine ⟨∅, isOpen_empty, Set.Subset.rfl, fun T ht => ?_⟩
    rwa [Set.eq_empty_of_subset_empty ht]
  let A : ConvexBody (E n) := ⟨S,hv,hc,hs⟩
  change intrinsicVolumeSet j (A : Set (E n)) < a at ha
  rw [intrinsicVolumeSet_coe] at ha
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp
    ((continuous_intrinsicVolume (dimE n) hj).continuousAt (gt_mem_nhds ha))
  let B : ConvexBody (E n) := ⟨cthickening (δ/2) S, hv.cthickening _,
    isCompact_of_isClosed_isBounded isClosed_cthickening hc.isBounded.cthickening,
    hs.mono (self_subset_cthickening S)⟩
  have hb : intrinsicVolume j B < a := by
    apply hd
    change hausdorffDist (cthickening (δ/2) S) S < δ
    refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (show 0 ≤ δ*3/4 by positivity)
      ?_ ?_) (by linarith)
    · intro x hx
      obtain ⟨y,hy,hdist⟩ := mem_thickening_iff.mp
        (cthickening_subset_thickening' (show 0 < δ*3/4 by positivity)
          (show δ/2 < δ*3/4 by linarith) S hx)
      exact ⟨y,hy,hdist.le⟩
    · intro x hx
      exact ⟨x,self_subset_cthickening S hx, by rw [dist_self]; positivity⟩
  refine ⟨thickening (δ/2) S, isOpen_thickening, self_subset_thickening (by positivity) S,
    fun T ht => ?_⟩
  exact lt_of_le_of_lt ((le_abs_self _).trans
    (boundByBody hj B (ht.trans (thickening_subset_cthickening _ _)))) hb

theorem upperSemicontinuous_intersection {P : Type} [TopologicalSpace P]
    (hj : j ≤ n) {K : Set (E n)} (hc : IsCompact K) (hv : Convex ℝ K)
    (F : P → Set (E n)) (hF : ∀ p, Convex ℝ (F p))
    (hg : IsClosed {z : P × E n | z.2 ∈ F z.1}) :
    UpperSemicontinuous (fun p => intrinsicVolumeSet j (K ∩ F p)) := by
  intro p a ha
  have hcl : IsClosed (F p) := hg.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨U,ho,hs,hu⟩ := outerBound hj (hc.inter_right hcl) (hv.inter (hF p)) ha
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let D := {z : P × K | z.2.val ∈ F z.1} ∩ {z : P × K | z.2.val ∈ U}ᶜ
  have hD : IsClosed D :=
    (hg.preimage (continuous_fst.prodMk continuous_snd.subtype_val)).inter
      (ho.isClosed_compl.preimage continuous_snd.subtype_val)
  have hp : p ∉ Prod.fst '' D := by
    rintro ⟨⟨q,x⟩,⟨hx,hout⟩,rfl⟩
    exact hout (hs ⟨x.property,hx⟩)
  filter_upwards [(isClosedMap_fst_of_compactSpace D hD).isOpen_compl.mem_nhds hp] with q hq
  apply hu
  intro x hx
  by_contra h
  exact hq ⟨(q,⟨x,hx.1⟩),⟨hx.2,h⟩,rfl⟩

theorem flat_regular :
  ∀ {n k j : ℕ}, j ≤ k → k ≤ n → ∀ K : Set (E n), IsCompact K → Convex ℝ K →
  let f := fun p : {q : G n k × E n // q.2 ∈ (planeSubspace q.1)ᗮ} =>
    intrinsicVolumeSet j (K ∩ affinePlane p.val.1 ⟨p.val.2, p.property⟩)
  UpperSemicontinuous f ∧ Measurable f := by
  intro n k j hj hk K hc hv
  let P := {q : G n k × E n // q.2 ∈ (planeSubspace q.1)ᗮ}
  let F (p : P) := affinePlane p.val.1 ⟨p.val.2,p.property⟩
  have hF (p : P) : Convex ℝ (F p) := by
    exact ((planeSubspace p.val.1).convex.translate_preimage_left (-p.val.2) :
      Convex ℝ ((fun y => y + -p.val.2) ⁻¹' (planeSubspace p.val.1 : Set (E n))))
  have hg : IsClosed {z : P × E n | z.2 ∈ F z.1} := by
    have hP : Continuous (fun z : P × E n => z.1.val.1.val) :=
      continuous_fst.subtype_val.fst.subtype_val
    have hy : Continuous (fun z : P × E n => z.2 - z.1.val.2) :=
      continuous_snd.sub continuous_fst.subtype_val.snd
    convert isClosed_eq (hP.clm_apply hy) hy using 1
    ext z
    change z.2 - z.1.val.2 ∈ planeSubspace z.1.val.1 ↔
      z.1.val.1.val (z.2 - z.1.val.2) = z.2 - z.1.val.2
    rw [plane_projection, Submodule.starProjection_eq_self_iff]
  have h := upperSemicontinuous_intersection (hj.trans hk) hc hv F hF hg
  exact ⟨h,h.measurable⟩

local instance soSecond (d : ℕ) : SecondCountableTopology (SO d) :=
  (Topology.IsEmbedding.subtypeVal (p := fun g : O d => g ∈ SO d)).secondCountableTopology

theorem motion_regular :
  ∀ {n j : ℕ}, j ≤ n → ∀ K L : Set (E n), IsCompact K → Convex ℝ K →
    IsCompact L → Convex ℝ L →
  let f := fun p : SO n × E n =>
    intrinsicVolumeSet j (K ∩ (fun y => p.1.val y + p.2) '' L)
  UpperSemicontinuous f ∧ Measurable f := by
  intro n j hj K L hc hv hl hw
  let F (p : SO n × E n) := (fun y => p.1.val y + p.2) '' L
  have he (p : SO n × E n) (x : E n) :
      x ∈ F p ↔ p.1.val.symm (x - p.2) ∈ L := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · intro hx
      exact ⟨_,hx, by simp⟩
  have hF (p : SO n × E n) : Convex ℝ (F p) := by
    have e : F p = (fun x => x + -p.2) ⁻¹' (p.1.val.symm.toLinearEquiv.toLinearMap ⁻¹' L) := by
      ext x
      change x ∈ F p ↔ p.1.val.symm (x + -p.2) ∈ L
      rw [← sub_eq_add_neg, he]
    rw [e]
    exact (hw.linear_preimage _).translate_preimage_left _
  have hg : IsClosed {z : (SO n × E n) × E n | z.2 ∈ F z.1} := by
    simp only [he]
    have hrot : Continuous (fun g : O n => (g : E n →L[ℝ] E n)) :=
      continuous_subtype_val.comp (toUnitary_embedding (E n)).continuous
    have hi : Continuous (fun z : (SO n × E n) × E n =>
        (z.1.1.val.symm : E n →L[ℝ] E n)) :=
      hrot.comp (continuous_fst.fst.subtype_val.inv)
    exact hl.isClosed.preimage (hi.clm_apply (continuous_snd.sub continuous_fst.snd))
  have h := upperSemicontinuous_intersection hj hc hv F hF hg
  exact ⟨h,h.measurable⟩

private def radiusBody (n : ℕ) (r : ℝ) (hr : 0 ≤ r) : ConvexBody (E n) :=
  ⟨closedBall 0 r, convex_closedBall _ _, isCompact_closedBall _ _,
    ⟨0,mem_closedBall_self hr⟩⟩

theorem flat_domination :
  ∀ {n k j : ℕ}, j ≤ k → k ≤ n → ∀ r : ℝ, 0 ≤ r → ∃ C : ℝ, 0 ≤ C ∧
  ∀ W : G n k,
    let b := (closedBall (0 : ↥(planeSubspace W)ᗮ) r).indicator (fun _ => C)
    Integrable b (translationVolume W) ∧
    Integrable (fun p : SO n × ↥(planeSubspace W)ᗮ => b p.2)
      ((rotationHaar n).prod (translationVolume W)) ∧
    ∀ K : Set (E n), K ⊆ closedBall 0 r → ∀ x : ↥(planeSubspace W)ᗮ,
      ‖intrinsicVolumeSet j (K ∩ affinePlane W x)‖ ≤ b x := by
  intro n k j hj hk r hr
  let B := radiusBody n r hr
  refine ⟨intrinsicVolume j B, intrinsicVolume_nonneg (dimE n) (hj.trans hk) B, ?_⟩
  intro W b
  have hi : Integrable b (translationVolume W) := by
    unfold translationVolume
    exact (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  let : SFinite (translationVolume W) := by unfold translationVolume; infer_instance
  refine ⟨hi,hi.comp_snd _,?_⟩
  intro K hK x
  by_cases hx : x ∈ closedBall (0 : ↥(planeSubspace W)ᗮ) r
  · rw [show b x = intrinsicVolume j B from Set.indicator_of_mem hx _]
    exact boundByBody (hj.trans hk) B (Set.inter_subset_left.trans hK)
  have hem : K ∩ affinePlane W x = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro y hy
    have hp : (planeSubspace W)ᗮ.starProjection y = x.val :=
      Submodule.eq_starProjection_of_mem_orthogonal x.property
        ((planeSubspace W).le_orthogonal_orthogonal hy.2)
    apply hx
    rw [mem_closedBall, dist_zero_right]
    change ‖x.val‖ ≤ r
    rw [← hp]
    exact ((planeSubspace W)ᗮ.norm_starProjection_apply_le y).trans
      (by simpa only [mem_closedBall, dist_zero_right] using hK hy.1)
  rw [hem, intrinsicVolumeSet_empty, norm_zero, show b x = 0 from Set.indicator_of_notMem hx _]

theorem motion_domination :
  ∀ {n j : ℕ}, j ≤ n → ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → ∃ C : ℝ, 0 ≤ C ∧
    let b := (closedBall (0 : E n) (r+s)).indicator (fun _ => C)
    Integrable b (euclideanVolume n) ∧
    Integrable (fun p : SO n × E n => b p.2)
      ((rotationHaar n).prod (euclideanVolume n)) ∧
    ∀ K L : Set (E n), K ⊆ closedBall 0 r → L ⊆ closedBall 0 s →
      ∀ (g : SO n) (x : E n),
      ‖intrinsicVolumeSet j (K ∩ (fun y => g.val y + x) '' L)‖ ≤ b x := by
  intro n j hj r s hr _hs
  let B := radiusBody n r hr
  refine ⟨intrinsicVolume j B, intrinsicVolume_nonneg (dimE n) hj B, ?_⟩
  intro b
  have hi : Integrable b (euclideanVolume n) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  refine ⟨hi,hi.comp_snd _,?_⟩
  intro K L hK hL g x
  by_cases hx : x ∈ closedBall (0 : E n) (r+s)
  · rw [show b x = intrinsicVolume j B from Set.indicator_of_mem hx _]
    exact boundByBody hj B (Set.inter_subset_left.trans hK)
  have hem : K ∩ (fun y => g.val y + x) '' L = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨hz,y,hy,rfl⟩
    apply hx
    have h := norm_sub_le (g.val y + x) (g.val y)
    rw [add_sub_cancel_left, g.val.norm_map] at h
    rw [mem_closedBall,dist_zero_right]
    exact h.trans (add_le_add (by simpa using hK hz) (by simpa using hL hy))
  rw [hem, intrinsicVolumeSet_empty, norm_zero, show b x = 0 from Set.indicator_of_notMem hx _]

end A056.Geometry
