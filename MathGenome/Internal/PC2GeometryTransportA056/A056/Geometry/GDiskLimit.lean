import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GDiskLimit
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GKinematicValuation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_06
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Metric Filter Topology
open scoped Pointwise InnerProductSpace ENNReal
namespace A056.Geometry.GDiskLimit
open private ballVolume from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_06
open private boundByBody from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GIntersectionMeasurable
variable {n k j : ℕ}

local instance soSecond (d : ℕ) : SecondCountableTopology (SO d) :=
  (Topology.IsEmbedding.subtypeVal (p := fun g : O d => g ∈ SO d)).secondCountableTopology
local instance prob (d : ℕ) : IsProbabilityMeasure (rotationHaar d) := (rotation_laws d).2.1


private def disk (V : G n k) (r : ℝ) : Set (E n) :=
  (planeSubspace V : Set (E n)) ∩ closedBall 0 r

private lemma scale_disk (V : G n k) {r : ℝ} (hr : 0 ≤ r) :
    r • ((planeSubspace V).subtype '' (unitBody (planeSubspace V) : Set (planeSubspace V))) =
      disk V r := by
  have he : disk V r = (planeSubspace V).subtype '' closedBall 0 r := by
    ext z
    constructor
    · exact fun h => ⟨⟨z,h.1⟩, mem_closedBall_zero_iff.mpr (mem_closedBall_zero_iff.mp h.2), rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property, mem_closedBall_zero_iff.mpr (mem_closedBall_zero_iff.mp hx)⟩
  rw [he, ← smul_unitClosedBall_of_nonneg hr]
  change (fun x : E n => r • x) '' (_ '' _) = _ '' ((fun x : planeSubspace V => r • x) '' _)
  rw [Set.image_image, Set.image_image]
  rfl

private lemma rotate_disk (V : G n k) (g : SO n) (r : ℝ) :
    g.val '' disk V r = disk (rotatePlane V g.val) r := by
  unfold disk
  rw [Set.image_inter g.val.injective, rotatePlane_subspace,
    LinearIsometryEquiv.image_closedBall, map_zero]
  rfl

private lemma nonneg (hj : j ≤ n) (S : Set (E n)) : 0 ≤ intrinsicVolumeSet j S := by
  unfold intrinsicVolumeSet
  split
  · exact intrinsicVolume_nonneg finrank_euclideanSpace_fin hj _
  · exact le_rfl

private def slice (j : ℕ) (K : Set (E n)) (W : G n k) (x : ↥(planeSubspace W)ᗮ) :=
  intrinsicVolumeSet j (K ∩ affinePlane W x)

private def value (j : ℕ) (K : Set (E n)) (W : G n k) (r : ℝ) (t : E n) :=
  intrinsicVolumeSet j (K ∩ (fun z => z + t) '' disk W r)

private lemma bounds (hj : j ≤ n) {K : Set (E n)} (hc : IsCompact K) (hv : Convex ℝ K)
    {M : ℝ} (hK : K ⊆ closedBall 0 M) (W : G n k) (r : ℝ)
    (x : ↥(planeSubspace W)ᗮ) (y : planeSubspace W) :
    (closedBall 0 (r-M)).indicator (fun _ => slice j K W x) y ≤
      value j K W r (x.val + y.val) ∧
    value j K W r (x.val + y.val) ≤
      (closedBall 0 (r+M)).indicator (fun _ => slice j K W x) y := by
  let U := planeSubspace W
  let S := K ∩ affinePlane W x
  let T := K ∩ (fun z => z + (x.val + y.val)) '' disk W r
  have mem (p : E n) : p ∈ T ↔ p ∈ S ∧ ‖p - x.val - y.val‖ ≤ r := by
    constructor
    · rintro ⟨hp,z,⟨hz,hr⟩,rfl⟩
      rw [show z + (x.val + y.val) - x.val = z + y.val by abel, add_sub_cancel_right]
      exact ⟨⟨hp, show z + (x.val + y.val) - x.val ∈ U from by
        rw [show z + (x.val + y.val) - x.val = z + y.val by abel]
        exact U.add_mem hz y.property⟩,mem_closedBall_zero_iff.mp hr⟩
    · rintro ⟨⟨hp,hz⟩,hr⟩
      exact ⟨hp,_,⟨U.sub_mem hz y.property,mem_closedBall_zero_iff.mpr hr⟩, by abel⟩
  have sub : T ⊆ S := fun p hp => ((mem p).mp hp).1
  have proj (p : E n) (hp : p ∈ S) : ‖p - x.val‖ ≤ M := by
    have he : U.starProjection p = p - x.val :=
      Submodule.eq_starProjection_of_mem_orthogonal hp.2 (by simp)
    rw [← he]
    exact (U.norm_starProjection_apply_le p).trans (mem_closedBall_zero_iff.mp (hK hp.1))
  change (closedBall 0 (r-M)).indicator (fun _ => intrinsicVolumeSet j S) y ≤
    intrinsicVolumeSet j T ∧ intrinsicVolumeSet j T ≤
    (closedBall 0 (r+M)).indicator (fun _ => intrinsicVolumeSet j S) y
  constructor
  · by_cases h : y ∈ closedBall 0 (r-M)
    · rw [Set.indicator_of_mem h]
      have he : T = S := sub.antisymm fun p hp => (mem p).mpr ⟨hp,
        (norm_sub_le _ _).trans (by
          have hy : ‖y.val‖ ≤ r-M := mem_closedBall_zero_iff.mp h
          linarith [proj p hp])⟩
      rw [he]
    · rw [Set.indicator_of_notMem h]
      exact nonneg hj _
  · by_cases h : y ∈ closedBall 0 (r+M)
    · rw [Set.indicator_of_mem h]
      rcases S.eq_empty_or_nonempty with hs | hs
      · rw [Set.eq_empty_of_subset_empty (sub.trans hs.subset),hs]
      have cs : Convex ℝ S := hv.inter (U.convex.translate_preimage_left (-x.val))
      have ks : IsCompact S := hc.inter_right (U.closed_of_finiteDimensional.preimage
        (continuous_id.sub (continuous_const (y := x.val))))
      let B : ConvexBody (E n) := ⟨S,cs,ks,hs⟩
      exact (le_abs_self _).trans ((boundByBody hj B sub).trans_eq
        (intrinsicVolumeSet_coe j B).symm)
    · rw [Set.indicator_of_notMem h]
      have ht : T = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro p hp
        obtain ⟨hs,hr⟩ := (mem p).mp hp
        apply h
        rw [mem_closedBall_zero_iff]
        change ‖y.val‖ ≤ _
        rw [← sub_sub_cancel (p - x.val) y.val]
        exact (norm_sub_le _ _).trans (by linarith [proj p hs])
      rw [ht,intrinsicVolumeSet_empty]


private def mass (k : ℕ) (r : ℝ) := (κ k).toReal * r^k

private lemma sandwich {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f b : α → ℝ} {a c : ℝ} (hf : Integrable f μ) (hb : Integrable b μ)
    (h : ∀ᵐ x ∂μ, a * b x ≤ f x ∧ f x ≤ c * b x) :
    a * (∫ x, b x ∂μ) ≤ (∫ x, f x ∂μ) ∧ (∫ x, f x ∂μ) ≤ c * (∫ x, b x ∂μ) := by
  rw [← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono_ae (hb.const_mul a) hf (h.mono fun _ hx => hx.1),
    integral_mono_ae hf (hb.const_mul c) (h.mono fun _ hx => hx.2)⟩

private lemma inner (hj : j ≤ n) {K : Set (E n)} (hc : IsCompact K) (hv : Convex ℝ K)
    {M r : ℝ} (hM : 0 < M) (hr : M < r) (hK : K ⊆ closedBall 0 M)
    (W : G n k) (x : ↥(planeSubspace W)ᗮ)
    (hi : Integrable (fun y : planeSubspace W => value j K W r (x.val + y.val))) :
    mass k (r-M) * slice j K W x ≤
      (∫ y : planeSubspace W, value j K W r (x.val + y.val)) ∧
      (∫ y : planeSubspace W, value j K W r (x.val + y.val)) ≤
      mass k (r+M) * slice j K W x := by
  let b (s : ℝ) := (closedBall (0 : planeSubspace W) s).indicator (fun _ => slice j K W x)
  have ib (s : ℝ) : Integrable (b s) := (integrable_indicator_iff measurableSet_closedBall).2
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have eb (s : ℝ) (hs : 0 ≤ s) : (∫ y, b s y) = mass k s * slice j K W x := by
    unfold b mass
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, Measure.real,
      ballVolume (show Module.finrank ℝ (planeSubspace W) = k from W.property.2) hs,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs]
  rw [← eb _ (by linarith : 0 ≤ r-M), ← eb _ (by linarith : 0 ≤ r+M)]
  exact ⟨integral_mono (ib _) hi fun y => (bounds hj hc hv hK W r x y).1,
    integral_mono hi (ib _) fun y => (bounds hj hc hv hK W r x y).2⟩


private def avg (j : ℕ) (K : Set (E n)) (V : G n k) (r : ℝ) (g : SO n) :=
  ∫ t, value j K (rotatePlane V g.val) r t

private def flat (j : ℕ) (K : Set (E n)) (W : G n k) :=
  ∫ x, slice j K W x

private lemma regular (hj : j ≤ n) {K : Set (E n)} (hc : IsCompact K) (hv : Convex ℝ K)
    {M : ℝ} (hM : 0 < M) (hK : K ⊆ closedBall 0 M)
    (V : G n k) {r : ℝ} (hr : 0 ≤ r) :
    Measurable (avg j K V r) ∧ Integrable (avg j K V r) (rotationHaar n) ∧
    ∀ g : SO n, Integrable (value j K (rotatePlane V g.val) r) := by
  have hd : IsCompact (disk V r) :=
    (isCompact_closedBall _ _).inter_left (planeSubspace V).closed_of_finiteDimensional
  have cd : Convex ℝ (disk V r) := (planeSubspace V).convex.inter (convex_closedBall _ _)
  let f (p : SO n × E n) := value j K (rotatePlane V p.1.val) r p.2
  have he (p : SO n × E n) : f p =
      intrinsicVolumeSet j (K ∩ (fun z => p.1.val z + p.2) '' disk V r) := by
    unfold f value
    rw [← rotate_disk, Set.image_image]
  have hm : Measurable f := by
    simp_rw [show f = _ from funext he]
    exact (motion_regular hj K _ hc hv hd cd).2
  obtain ⟨C,_,hb,hp,dom⟩ := motion_domination hj M r hM.le hr
  have hdom (p : SO n × E n) := dom K (disk V r) hK Set.inter_subset_right p.1 p.2
  have hi : Integrable f ((rotationHaar n).prod (euclideanVolume n)) :=
    hp.mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => by rw [he]; exact hdom p)
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.measurable,hi.integral_prod_left,?_⟩
  intro g
  change Integrable (fun t => f (g,t))
  exact hb.mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [he]; exact hdom (g,t))

private lemma slice_int (hj : j ≤ k) (hk : k ≤ n) {K : Set (E n)} (hc : IsCompact K)
    (hv : Convex ℝ K) {M : ℝ} (hM : 0 < M) (hK : K ⊆ closedBall 0 M)
    (W : G n k) : Integrable (slice j K W) := by
  let U := planeSubspace W
  let P := {q : G n k × E n // q.2 ∈ (planeSubspace q.1)ᗮ}
  let e : ↥Uᗮ → P := fun x => ⟨(W,x.val),x.property⟩
  have he : Measurable e := by
    have he' : Measurable (fun x : Uᗮ => (W,x.val)) :=
      measurable_const.prodMk measurable_subtype_coe
    exact he'.subtype_mk (h := fun x => x.property)
  have hcomp := (flat_regular hj hk K hc hv).2.comp he
  have hs : Measurable (slice j K W) := hcomp
  obtain ⟨C,_,hb⟩ := flat_domination hj hk M hM.le
  exact
    (hb W).1.mono' hs.aestronglyMeasurable (Eventually.of_forall ((hb W).2.2 K hK))

private lemma split_bounds (U : Submodule ℝ (E n)) (f : E n → ℝ) (b : ↥Uᗮ → ℝ)
    (a c : ℝ) (hf : Integrable f) (hb : Integrable b)
    (h : ∀ x : Uᗮ, Integrable (fun y : U => f (x.val + y.val)) →
      a * b x ≤ (∫ y : U, f (x.val + y.val)) ∧
      (∫ y : U, f (x.val + y.val)) ≤ c * b x) :
    a * (∫ x, b x) ≤ (∫ t, f t) ∧ (∫ t, f t) ≤ c * (∫ x, b x) := by
  have H := OrthogonalVolumeSplit.fubini Uᗮ U U.orthogonal_orthogonal.symm 0 f hf
  simp only [zero_add] at H
  rw [H.2.2]
  exact sandwich H.2.1 hb (H.1.mono h)

private lemma fixed (hj : j ≤ k) (hk : k ≤ n) {K : Set (E n)} (hc : IsCompact K)
    (hv : Convex ℝ K) {M : ℝ} (hM : 0 < M) (hK : K ⊆ closedBall 0 M)
    (V : G n k) {r : ℝ} (hr : M < r) (g : SO n) :
    mass k (r-M) * flat j K (rotatePlane V g.val) ≤ avg j K V r g ∧
    avg j K V r g ≤ mass k (r+M) * flat j K (rotatePlane V g.val) := by
  let W := rotatePlane V g.val
  exact split_bounds (planeSubspace W) (value j K W r) (slice j K W)
    (mass k (r-M)) (mass k (r+M))
    ((regular (hj.trans hk) hc hv hM hK V (hM.trans hr).le).2.2 g)
    (slice_int hj hk hc hv hM hK W) (inner (hj.trans hk) hc hv hM hr hK W)

private lemma mass_pos (k : ℕ) {r : ℝ} (h : 0 < r) : 0 < mass k r :=
  mul_pos (kappaReal_pos k) (pow_pos h k)

private lemma limit_of_bounds {f : ℝ → ℝ} {L M : ℝ} (hM : 0 < M)
    (h : ∀ r : ℝ, M < r → mass k (r-M) * L ≤ f r ∧ f r ≤ mass k (r+M) * L) :
    Tendsto (fun r => f r / mass k r) atTop (𝓝 L) := by
  have lim (a : ℝ) :
      Tendsto (fun r => mass k (r+a) * L / mass k r) atTop (𝓝 L) := by
    have h0 : Tendsto (fun r : ℝ => a / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have ht := ((tendsto_const_nhds (x := (1 : ℝ)) |>.add h0).pow k).mul
      (tendsto_const_nhds (x := L))
    rw [add_zero, one_pow, one_mul] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hp := kappaReal_pos k
    unfold mass
    rw [show 1 + a / r = (r+a)/r by field_simp, div_pow]
    field_simp
  have lo := lim (-M)
  simp only [← sub_eq_add_neg] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo (lim M) ?_ ?_
  · filter_upwards [eventually_gt_atTop M] with r hr
    exact div_le_div_of_nonneg_right (h r hr).1 (mass_pos k (hM.trans hr)).le
  · filter_upwards [eventually_gt_atTop M] with r hr
    exact div_le_div_of_nonneg_right (h r hr).2 (mass_pos k (hM.trans hr)).le


private lemma standard (n : ℕ) : StandardBorelSpace (SO n) := by
  have e := (IsEmbedding.subtypeVal.comp (toUnitary_embedding (E n))).comp
    (IsEmbedding.subtypeVal (p := fun g : O n => g ∈ SO n))
  have ec : IsClosedEmbedding _ := ⟨e, (isCompact_range e.continuous).isClosed⟩
  have : PolishSpace (SO n) := ec.polishSpace
  infer_instance

private lemma flat_meas (hj : j ≤ k) (hk : k ≤ n) {K : Set (E n)} (hc : IsCompact K)
    (hv : Convex ℝ K) {M : ℝ} (hM : 0 < M) (hK : K ⊆ closedBall 0 M)
    (V : G n k) : Measurable (flat j K : G n k → ℝ) := by
  have := standard n
  have hrot : Measurable (fun g : SO n => rotatePlane V g.val) :=
    ((continuous_rotatePlane V).comp continuous_subtype_val).measurable
  apply (hrot.measurable_comp_iff_of_surjective (fun W => (rotation_planes V W).1)).mp
  refine measurable_of_tendsto_metrizable
    (f := fun i : ℕ => fun g => avg j K V i g / mass k i)
    (fun i => (regular (hj.trans hk) hc hv hM hK V (Nat.cast_nonneg i)).1.div_const _) ?_
  apply tendsto_pi_nhds.mpr
  intro g
  exact (limit_of_bounds (f := fun r => avg j K V r g) (k := k) hM
    (fun _ hr => fixed hj hk hc hv hM hK V hr g)).comp tendsto_natCast_atTop_atTop


theorem disk_limit : GDiskLimitSpec.disk_limit := by
  intro n k j hj hk V K hc hv
  obtain ⟨M,hM,hm⟩ := hc.isBounded.exists_pos_norm_le
  have hK : K ⊆ closedBall 0 M := fun z hz => mem_closedBall_zero_iff.mpr (hm z hz)
  let b (g : SO n) := flat j K (rotatePlane V g.val)
  have hf := flat_meas hj hk hc hv hM hK V
  have hb : Measurable b :=
    hf.comp ((continuous_rotatePlane V).comp continuous_subtype_val).measurable
  have ib : Integrable b (rotationHaar n) := by
    have hr : M < M+1 := by linarith
    have hi := (regular (hj.trans hk) hc hv hM hK V (hM.trans hr).le).2.1
    apply (hi.div_const (mass k (M+1-M))).mono' hb.aestronglyMeasurable
    refine Eventually.of_forall fun g => ?_
    have hn : 0 ≤ b g := integral_nonneg fun _ => nonneg (hj.trans hk) _
    rw [Real.norm_of_nonneg hn, le_div_iff₀ (mass_pos k (sub_pos.mpr hr)), mul_comm]
    exact (fixed hj hk hc hv hM hK V hr g).1
  have he : affineIntegral V (fun P => intrinsicVolumeSet j (K ∩ P)) =
      ∫ g, b g ∂rotationHaar n := integral_planes V V (flat j K) hf.aestronglyMeasurable
  rw [he]
  apply limit_of_bounds (k := k) hM
  intro r hr
  have hp := (hM.trans hr).le
  have eq : kinematicIntegral j K (disk V r) = ∫ g, avg j K V r g ∂rotationHaar n := by
    unfold kinematicIntegral avg value
    simp_rw [← rotate_disk, Set.image_image]
  rw [scale_disk V hp, eq]
  exact sandwich (regular (hj.trans hk) hc hv hM hK V hp).2.1 ib
    (Eventually.of_forall (fixed hj hk hc hv hM hK V hr))

end A056.Geometry.GDiskLimit

