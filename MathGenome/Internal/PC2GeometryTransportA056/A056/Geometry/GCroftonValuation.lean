import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Group.Integral
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GCroftonValuation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFiberConvergence
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GIntersectionMeasurable
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GMotionLaws
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GValuationLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section
open MeasureTheory Filter Metric Topology
open scoped InnerProductSpace Pointwise
namespace A056.Geometry
namespace Crofton
variable {n k j : ℕ}
private abbrev N (V : G n k) := ↥(planeSubspace V)ᗮ
private abbrev T (V : G n k) := (planeSubspace V)ᗮ.orthogonalProjectionOnto

private lemma flat (V : G n k) (x : N V) :
    affinePlane V x = {y | T V y = x} := by
  ext y
  have h := Submodule.orthogonalProjectionOnto_eq_zero_iff
    (K := (planeSubspace V)ᗮ) (v := y - x.val)
  rw [map_sub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    sub_eq_zero, Submodule.orthogonal_orthogonal] at h
  exact h.symm

private lemma closed (V : G n k) (x : N V) : IsClosed (affinePlane V x) := by
  rw [flat]
  exact isClosed_eq (T V).continuous continuous_const

private lemma cv (V : G n k) (x : N V) : Convex ℝ (affinePlane V x) :=
  (planeSubspace V).convex.translate_preimage_left (-x.val)

private def slice (j : ℕ) (K : Set (E n)) (V : G n k) (x : N V) :=
  intrinsicVolumeSet j (K ∩ affinePlane V x)

private def avg (j : ℕ) (K : Set (E n)) (V : G n k) :=
  ∫ x, slice j K V x ∂volume

private lemma meas (hj : j ≤ k) (hk : k ≤ n) {K : Set (E n)}
    (hc : IsCompact K) (hv : Convex ℝ K) (V : G n k) :
    Measurable (slice j K V) :=
  (upperSemicontinuous_intersection (hj.trans hk) hc hv (affinePlane V) (cv V) (by
    simp only [flat, Set.mem_setOf_eq]
    exact isClosed_eq ((T V).continuous.comp continuous_snd) continuous_fst)).measurable

private lemma intSlice (hj : j ≤ k) (hk : k ≤ n) {K : Set (E n)}
    (hc : IsCompact K) (hv : Convex ℝ K) (V : G n k) :
    Integrable (slice j K V) volume := by
  obtain ⟨R,hR,hb⟩ := hc.isBounded.exists_pos_norm_le
  obtain ⟨C,_,h⟩ := flat_domination hj hk R hR.le
  exact (h V).1.mono' (meas hj hk hc hv V).aestronglyMeasurable
    (Eventually.of_forall ((h V).2.2 K (fun y hy => mem_closedBall_zero_iff.mpr (hb y hy))))

private lemma limitSet (hj : j ≤ n) (S : ℕ → Set (E n)) (A : ConvexBody (E n))
    (hc : ∀ i, IsCompact (S i)) (hv : ∀ i, Convex ℝ (S i))
    (hne : ∀ᶠ i in atTop, (S i).Nonempty)
    (hd : Tendsto (fun i => hausdorffEDist (S i) A) atTop (𝓝 0)) :
    Tendsto (fun i => intrinsicVolumeSet j (S i)) atTop (𝓝 (intrinsicVolumeSet j (A : Set (E n)))) := by
  classical
  let B (i : ℕ) : ConvexBody (E n) :=
    if h : (S i).Nonempty then ⟨S i,hv i,hc i,h⟩ else A
  have he : ∀ᶠ i in atTop, (B i : Set (E n)) = S i := by
    filter_upwards [hne] with i hi
    simp [B,hi]
  have ht : Tendsto B atTop (𝓝 A) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hh := (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp hd
    rw [ENNReal.toReal_zero] at hh
    refine hh.congr' ?_
    filter_upwards [he] with i hi
    change (hausdorffEDist (S i) A).toReal = dist (B i) A
    rw [← hi, ConvexBody.hausdorffEDist_coe, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  rw [intrinsicVolumeSet_coe]
  refine (((continuous_intrinsicVolume (V := E n) finrank_euclideanSpace_fin hj).tendsto A).comp ht).congr' ?_
  filter_upwards [he] with i hi
  rw [← hi, intrinsicVolumeSet_coe]
  rfl

private lemma contAvg (hj : j ≤ k) (hk : k ≤ n) (V : G n k) :
    Continuous (fun A : ConvexBody (E n) => avg j A V) := by
  apply continuous_iff_seqContinuous.mpr
  intro P A hp
  obtain ⟨R,hR,hb⟩ := A.isBounded.exists_pos_norm_le
  obtain ⟨C,_,h⟩ := flat_domination hj hk (R+1) (by positivity)
  refine tendsto_integral_filter_of_dominated_convergence
    (l := atTop) (F := fun i => slice j (P i) V) (f := slice j A V) (μ := volume) _
    (Eventually.of_forall fun i => (meas hj hk (P i).isCompact (P i).convex V).aestronglyMeasurable)
    ?_ (h V).1 ?_
  · filter_upwards [Metric.tendsto_nhds.mp hp 1 one_pos] with i hi
    apply Eventually.of_forall
    apply (h V).2.2 (P i)
    intro p hpi
    obtain ⟨y,hy,hpy⟩ := exists_dist_lt_of_hausdorffDist_lt hpi hi ConvexBody.hausdorffEDist_ne_top
    rw [mem_closedBall]
    have hy' := hb y hy
    rw [← dist_zero_right] at hy'
    linarith [dist_triangle p y 0]
  obtain ⟨_,hout,_,hae⟩ := fiber_convergence P A (T V).toLinearMap hp
  filter_upwards [hae] with x hx
  unfold slice
  rw [flat]
  by_cases hx' : x ∈ (T V).toLinearMap '' (A : Set (E n))
  · let B : ConvexBody (E n) := ⟨(A : Set (E n)) ∩ affinePlane V x,
      A.convex.inter (cv V x), A.isCompact.inter_right (closed V x), by
        rw [flat]; obtain ⟨p,hy,he⟩ := hx'; exact ⟨p,hy,he⟩⟩
    rw [← flat]
    exact limitSet (hj.trans hk) (fun i => (P i : Set (E n)) ∩ affinePlane V x) B
      (fun i => (P i).isCompact.inter_right (closed V x))
      (fun i => (P i).convex.inter (cv V x)) (by rw [flat]; exact hx.1 hx')
      (by dsimp [B]; simp only [flat]; exact hx.2)
  · apply tendsto_const_nhds.congr'
    filter_upwards [hout x hx'] with i hi
    have he : (A : Set (E n)) ∩ {y | T V y = x} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun y hy => hx' ⟨y,hy.1,hy.2⟩
    change (P i : Set (E n)) ∩ {y | T V y = x} = ∅ at hi
    rw [he, hi]

private def lin (f : E n →L[ℝ] E n) (K : ConvexBody (E n)) : ConvexBody (E n) :=
  ⟨f '' (K : Set (E n)), K.convex.linear_image f.toLinearMap, K.isCompact.image f.continuous,
    K.nonempty.image _⟩

private lemma contLin (K : ConvexBody (E n)) :
    Continuous (fun f : E n →L[ℝ] E n => lin f K) := by
  obtain ⟨R,hR,hb⟩ := K.isBounded.exists_pos_norm_le
  apply Metric.continuous_iff.mpr
  intro g ε he
  refine ⟨ε/R, by positivity, fun f hf => ?_⟩
  rw [dist_eq_norm, lt_div_iff₀ hR] at hf
  have h (y) (hy : y ∈ K) : dist (f y) (g y) ≤ ‖f-g‖ * R := by
    rw [dist_eq_norm]
    exact ((f-g).le_opNorm y).trans (mul_le_mul_of_nonneg_left (hb y hy) (norm_nonneg _))
  refine lt_of_le_of_lt ?_ hf
  rw [← ConvexBody.hausdorffDist_coe]
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨_,⟨y,hy,rfl⟩,h y hy⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨_,⟨y,hy,rfl⟩,(dist_comm _ _).le.trans (h y hy)⟩

private lemma rigid (hj : j ≤ n) {K : Set (E n)} (hc : IsCompact K) (hv : Convex ℝ K)
    (g : O n) (a : E n) :
    intrinsicVolumeSet j ((fun y => a + g y) '' K) = intrinsicVolumeSet j K := by
  rcases K.eq_empty_or_nonempty with h|h
  · simp [h]
  let A : ConvexBody (E n) := ⟨K,hv,hc,h⟩
  let B : ConvexBody (E n) := ⟨(fun y => a + g y) '' K, by
    have hh := (hv.linear_image g.toLinearMap).translate a; rw [Set.image_image] at hh; exact hh,
    hc.image (continuous_const.add g.continuous), h.image _⟩
  change intrinsicVolumeSet j (B : Set (E n)) = intrinsicVolumeSet j (A : Set (E n))
  rw [intrinsicVolumeSet_coe, intrinsicVolumeSet_coe]
  apply intrinsicVolume_rigidMotion finrank_euclideanSpace_fin hj g a A B
  simp [B,A,add_comm]

private lemma rotate (hj : j ≤ k) (hk : k ≤ n) {K : Set (E n)}
    (hc : IsCompact K) (hv : Convex ℝ K) (V : G n k) (g : O n) :
    avg j (g '' K) (rotatePlane V g) = avg j K V := by
  refine (integral_normals V g (fun F => intrinsicVolumeSet j ((g '' K) ∩ F))).trans ?_
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have h := rigid (hj.trans hk) (hc.inter_right (closed V x)) (hv.inter (cv V x)) g 0
  simp only [zero_add, Set.image_inter g.injective] at h
  exact h

private def rot (g : SO n) := (g.val.symm : E n →L[ℝ] E n)

private lemma contRot : Continuous (rot (n := n)) := by
  have h : Continuous (fun g : O n => (g : E n →L[ℝ] E n)) :=
    continuous_subtype_val.comp (toUnitary_embedding (E n)).continuous
  exact h.comp continuous_subtype_val.inv

private lemma contBody :
    Continuous (fun p : ConvexBody (E n) × SO n => lin (rot p.2) p.1) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  refine (((contLin p.1).comp contRot).tendsto p.2 |>.comp (continuous_snd.tendsto p)).congr_dist ?_
  have he (q : ConvexBody (E n) × SO n) : dist (lin (rot q.2) p.1) (lin (rot q.2) q.1) =
      dist q.1 p.1 := by
    rw [dist_comm, ← ConvexBody.hausdorffDist_coe, ← ConvexBody.hausdorffDist_coe]
    exact hausdorffDist_image q.2.val.symm.isometry
  simp only [Function.comp_apply,he]
  exact tendsto_iff_dist_tendsto_zero.mp (continuous_fst.tendsto p)

private lemma orbit (hj : j ≤ k) (hk : k ≤ n) (V : G n k) (A : ConvexBody (E n)) (g : SO n) :
    avg j A (rotatePlane V g.val) = avg j (lin (rot g) A) V := by
  have h := rotate hj hk (lin (rot g) A).isCompact (lin (rot g) A).convex V g.val
  have he : g.val '' (lin (rot g) A : Set (E n)) = A := by
    change g.val '' (g.val.symm '' (A : Set (E n))) = _
    simp [Set.image_image]
  rwa [he] at h

private lemma contPlane (hj : j ≤ k) (hk : k ≤ n) {K : Set (E n)}
    (hc : IsCompact K) (hv : Convex ℝ K) (V : G n k) : Continuous (avg j K (k := k)) := by
  rcases K.eq_empty_or_nonempty with he|he
  · unfold avg slice; simp [he,intrinsicVolumeSet_empty,continuous_const]
  let A : ConvexBody (E n) := ⟨K,hv,hc,he⟩
  have h : Continuous (fun g : SO n => rotatePlane V g.val) :=
    (continuous_rotatePlane V).comp continuous_subtype_val
  apply (h.isClosedMap.isQuotientMap h (fun W => (rotation_planes V W).1)).continuous_iff.mpr
  exact ((contAvg hj hk V).comp ((contLin A).comp contRot)).congr
    (fun g => (orbit hj hk V A g).symm)

private def phi (j : ℕ) (V : G n k) (K : Set (E n)) := ∫ W, avg j K W ∂ν V

private lemma contPhi (hj : j ≤ k) (hk : k ≤ n) (V : G n k) :
    IsHausdorffContinuous (phi j V) := by
  let f (A : ConvexBody (E n)) (g : SO n) := avg j (lin (rot g) A) V
  have hf : Continuous f.uncurry := (contAvg hj hk V).comp contBody
  have hi : Continuous (fun A => ∫ g, f A g ∂rotationHaar n) :=
    continuousOn_univ.mp (continuousOn_integral_of_compact_support
      isCompact_univ hf.continuousOn (fun _ _ _ h => (h trivial).elim))
  apply hi.congr
  intro A
  unfold phi
  rw [integral_planes V V _ (contPlane hj hk A.isCompact A.convex V).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun g => (orbit hj hk V A g).symm)

private lemma intAvg (hj : j ≤ k) (hk : k ≤ n) {K : Set (E n)}
    (hc : IsCompact K) (hv : Convex ℝ K) (V : G n k) :
    Integrable (avg j K) (ν V) := by
  have h : Continuous (fun g : SO n => rotatePlane V g.val) :=
    (continuous_rotatePlane V).comp continuous_subtype_val
  have hs : Function.Surjective (fun g : SO n => rotatePlane V g.val) :=
    fun W => (rotation_planes V W).1
  letI : CompactSpace (G n k) := ⟨by
    simpa only [Set.image_univ,hs.range_eq] using isCompact_univ.image h⟩
  exact (contPlane hj hk hc hv V).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma valuation (hj : j ≤ k) (hk : k ≤ n) (V : G n k) :
    IsConvexValuation (phi j V) := by
  constructor
  · unfold phi avg slice; simp [intrinsicVolumeSet_empty]
  intro K L hc hv hd hw hu
  unfold phi
  rw [← integral_add (intAvg hj hk (hc.union hd) hu V)
      (intAvg hj hk (hc.inter hd) (hv.inter hw) V),
    ← integral_add (intAvg hj hk hc hv V) (intAvg hj hk hd hw V)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro W
  unfold avg
  dsimp only
  rw [← integral_add (intSlice hj hk (hc.union hd) hu W)
      (intSlice hj hk (hc.inter hd) (hv.inter hw) W),
    ← integral_add (intSlice hj hk hc hv W) (intSlice hj hk hd hw W)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have h := GValuationLaw.intrinsicVolumeSet_valuation
    (V := E n) (by rw [finrank_euclideanSpace_fin]; exact hj.trans hk : j ≤ Module.finrank ℝ (E n))
    _ _ (hc.inter_right (closed W x)) (hv.inter (cv W x))
    (hd.inter_right (closed W x)) (hw.inter (cv W x))
    (by rw [← Set.union_inter_distrib_right]; exact hu.inter (cv W x))
  unfold slice
  dsimp only
  rw [Set.union_inter_distrib_right, show (K ∩ L) ∩ affinePlane W x =
    (K ∩ affinePlane W x) ∩ (L ∩ affinePlane W x) by grind]
  exact h

private lemma translate (hj : j ≤ k) (hk : k ≤ n) (V : G n k) :
    IsTranslationInvariant (phi j V) := by
  intro K hc hv a
  apply integral_congr_ae
  apply Eventually.of_forall
  intro W
  let f := slice j ((fun y => a + y) '' K) W
  refine (integral_add_left_eq_self (μ := volume) f (T W a)).symm.trans ?_
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have he : ((fun y => a + y) '' K) ∩ affinePlane W (T W a + x) =
      (fun y => a + y) '' (K ∩ affinePlane W x) := by
    simp only [flat]
    ext y
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hy⟩
      exact ⟨z,⟨hz,by simpa using hy⟩,rfl⟩
    · rintro ⟨z,⟨hz,he⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,by change T W z = x at he; simp [he]⟩
  change intrinsicVolumeSet j (_ ∩ affinePlane W (T W a + x)) = _
  rw [he]
  exact rigid (hj.trans hk) (hc.inter_right (closed W x)) (hv.inter (cv W x)) 1 a

open private plane_mul from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GMotionLaws in
private lemma rotation (hj : j ≤ k) (hk : k ≤ n) (V : G n k) :
    IsProperRotationInvariant (phi j V) := by
  intro K hc hv g
  have h : Continuous (avg j (g.val '' K) (k := k)) :=
    contPlane hj hk (hc.image g.val.continuous) (hv.linear_image g.val.toLinearMap) V
  unfold phi
  rw [integral_planes V V _ h.aestronglyMeasurable,
    integral_planes V V _ (contPlane hj hk hc hv V).aestronglyMeasurable]
  let f (a : SO n) := avg j (g.val '' K) (rotatePlane V a.val)
  have hm := (rotation_laws n).2.2 g |>.1
  have hf : Continuous f := h.comp ((continuous_rotatePlane V).comp continuous_subtype_val)
  have he : (∫ a, f a ∂rotationHaar n) = ∫ a, f (g * a) ∂rotationHaar n := by
    exact (congrArg (fun μ => ∫ a, f a ∂μ) hm.symm).trans
      (integral_map (measurable_const_mul g).aemeasurable hf.aestronglyMeasurable)
  refine he.trans (integral_congr_ae (Eventually.of_forall fun a => ?_))
  change avg j (g.val '' K) (rotatePlane V (g.val * a.val)) = _
  rw [← plane_mul]
  exact rotate hj hk hc hv _ _

private lemma dilate (hj : j ≤ n) {K : Set (E n)} (hc : IsCompact K) (hv : Convex ℝ K)
    (c : ℝ) (hp : 0 ≤ c) :
    intrinsicVolumeSet j (c • K) = c ^ j * intrinsicVolumeSet j K := by
  rcases K.eq_empty_or_nonempty with h|h
  · simp [h,intrinsicVolumeSet_empty]
  let A : ConvexBody (E n) := ⟨K,hv,hc,h⟩
  change intrinsicVolumeSet j (c • (A : Set (E n))) = c ^ j * intrinsicVolumeSet j (A : Set (E n))
  rw [← ConvexBody.coe_smul, intrinsicVolumeSet_coe, intrinsicVolumeSet_coe]
  exact intrinsicVolume_smul finrank_euclideanSpace_fin hj A c hp

private lemma scale (hj : j ≤ k) (hk : k ≤ n) (V : G n k) {K : Set (E n)}
    (hc : IsCompact K) (hv : Convex ℝ K) (c : ℝ) (hp : 0 < c) :
    phi j V (c • K) = c ^ (n-k+j) * phi j V K := by
  unfold phi
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro W
  have hd : Module.finrank ℝ (N W) = n-k := by
    have h := (planeSubspace W).finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin, show Module.finrank ℝ (planeSubspace W) = k from W.property.2] at h
    exact Nat.eq_sub_of_add_eq' h
  have he (x : N W) : slice j (c • K) W x = c ^ j * slice j K W (c⁻¹ • x) := by
    have hs : (c • K) ∩ affinePlane W x = c • (K ∩ affinePlane W (c⁻¹ • x)) := by
      rw [flat,flat]
      ext y
      constructor
      · rintro ⟨⟨z,hz,rfl⟩,hy⟩
        refine ⟨z,⟨hz,?_⟩,rfl⟩
        change T W (c • z) = x at hy
        change T W z = c⁻¹ • x
        rw [← hy,map_smul,inv_smul_smul₀ hp.ne']
      · rintro ⟨z,⟨hz,hy⟩,rfl⟩
        refine ⟨⟨z,hz,rfl⟩,?_⟩
        change T W z = c⁻¹ • x at hy
        change T W (c • z) = x
        rw [map_smul,hy,smul_inv_smul₀ hp.ne']
    unfold slice
    rw [hs,dilate (hj.trans hk) (hc.inter_right (closed W _)) (hv.inter (cv W _)) c hp.le]
  unfold avg
  dsimp only
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume (slice j K W) hp.le,
    hd,smul_eq_mul,pow_add]
  ring

private lemma homogeneous (hj : j ≤ k) (hk : k ≤ n) (V : G n k) {K : Set (E n)}
    (hc : IsCompact K) (hv : Convex ℝ K) (c : ℝ) (hp : 0 ≤ c) :
    phi j V (c • K) = c ^ (n-k+j) * phi j V K := by
  rcases K.eq_empty_or_nonempty with h|h
  · simp [h,(valuation hj hk V).1]
  let A : ConvexBody (E n) := ⟨K,hv,hc,h⟩
  have hlin : Continuous (fun r : ℝ => lin (r • ContinuousLinearMap.id ℝ (E n)) A) :=
    (contLin A).comp (continuous_id.smul continuous_const)
  have hh : Continuous (fun r : ℝ => phi j V (r • K)) :=
    (show Continuous (fun B : ConvexBody (E n) => phi j V B) from contPhi hj hk V).comp hlin
  have hr : Continuous (fun r : ℝ => r ^ (n-k+j) * phi j V K) :=
    (continuous_id.pow _).mul continuous_const
  apply tendsto_nhds_unique_of_eventuallyEq (hh.continuousWithinAt (s := Set.Ioi c))
    (hr.continuousWithinAt (s := Set.Ioi c))
  filter_upwards [self_mem_nhdsWithin] with r hcr
  exact scale hj hk V hc hv r (hp.trans_lt hcr)

end Crofton

theorem crofton_valuation {n k j : ℕ} (hj : j ≤ k) (hk : k ≤ n) (V : G n k) :
    let φ := fun K : Set (E n) =>
      affineIntegral V (fun F => intrinsicVolumeSet j (K ∩ F))
    IsContinuousInvariantValuation φ ∧
      ∀ K : Set (E n), IsCompact K → Convex ℝ K →
        ∀ c : ℝ, 0 ≤ c → φ (c • K) = c ^ (n - k + j) * φ K :=
  ⟨⟨Crofton.valuation hj hk V, Crofton.contPhi hj hk V,
    Crofton.translate hj hk V, Crofton.rotation hj hk V⟩,
    fun _ hc hv => Crofton.homogeneous hj hk V hc hv⟩

end A056.Geometry
