import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GMotionLaws
import Mathlib.MeasureTheory.Group.Integral
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GKinematicValuation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFiberConvergence
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GIntersectionMeasurable
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GValuationLaw
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic

noncomputable section
open MeasureTheory Metric Filter Topology
open scoped Pointwise ENNReal
namespace A056.Geometry.GKinematicValuation
variable {n j : ℕ}

local instance soSecond (d : ℕ) : SecondCountableTopology (SO d) :=
  (Topology.IsEmbedding.subtypeVal (p := fun g : O d => g ∈ SO d)).secondCountableTopology
local instance haar (d : ℕ) : (rotationHaar d).IsHaarMeasure := by
  unfold rotationHaar
  infer_instance

local instance rightHaar (d : ℕ) : (rotationHaar d).IsMulRightInvariant :=
  ⟨fun g => ((rotation_laws d).2.2 g).2⟩

local instance invHaar (d : ℕ) : (rotationHaar d).IsInvInvariant := by
  constructor
  let K : TopologicalSpace.PositiveCompacts (SO d) := ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  have h : (rotationHaar d).inv K = 1 := by
    change (rotationHaar d).inv Set.univ = 1
    rw [Measure.inv_apply, Set.inv_univ, measure_univ]
  have he := Measure.haarMeasure_unique (rotationHaar d).inv K
  rw [h,one_smul] at he
  exact he

private lemma dim (n : ℕ) : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin

private def move (g : SO n) (x : E n) (K : Set (E n)) :=
  (fun y => g.val y + x) '' K

private lemma compact_move {K : Set (E n)} (h : IsCompact K) (g : SO n) (x : E n) :
    IsCompact (move g x K) := h.image (g.val.continuous.add continuous_const)

private lemma convex_move {K : Set (E n)} (h : Convex ℝ K) (g : SO n) (x : E n) :
    Convex ℝ (move g x K) := by
  have a : Convex ℝ (g.val '' K) := h.linear_image g.val.toLinearMap
  simpa only [move, Set.image_image, add_comm x] using a.translate x

private lemma rigid (hj : j ≤ n) {K : Set (E n)} (hk : IsCompact K) (ck : Convex ℝ K)
    (g : SO n) (x : E n) : intrinsicVolumeSet j (move g x K) = intrinsicVolumeSet j K := by
  rcases K.eq_empty_or_nonempty with rfl | h
  · simp [move]
  let A : ConvexBody (E n) := ⟨K,ck,hk,h⟩
  let B : ConvexBody (E n) := ⟨move g x K, convex_move ck g x, compact_move hk g x,h.image _⟩
  change intrinsicVolumeSet j (B : Set (E n)) = intrinsicVolumeSet j (A : Set (E n))
  rw [intrinsicVolumeSet_coe, intrinsicVolumeSet_coe]
  exact intrinsicVolume_rigidMotion (dim n) hj g.val x A B rfl

private def f (j : ℕ) (K L : Set (E n)) (p : SO n × E n) :=
  intrinsicVolumeSet j (K ∩ move p.1 p.2 L)

private lemma swap (hj : j ≤ n) (K L : Set (E n)) (hk : IsCompact K) (ck : Convex ℝ K)
    (hl : IsCompact L) (cl : Convex ℝ L) (g : SO n) (x : E n) :
    f j K L (g,x) = f j L K (g⁻¹, -g.val.symm x) := by
  unfold f
  rw [← rigid hj (hk.inter (compact_move hl g x)) (ck.inter (convex_move cl g x))
    g⁻¹ (-g.val.symm x)]
  congr 1
  change (fun y => g.val.symm y + -g.val.symm x) '' (K ∩ move g x L) =
    L ∩ move g⁻¹ (-g.val.symm x) K
  rw [Set.image_inter (show Function.Injective (fun y => g.val.symm y + -g.val.symm x)
    from fun _ _ h => g.val.symm.injective (add_right_cancel h)), Set.inter_comm]
  simp [move, Set.image_image]

theorem symmetry : GKinematicValuationSpec.symmetry := by
  intro n j hj K L hk ck hl cl
  let F (g : SO n) := ∫ x, f j L K (g,x)
  refine Eq.trans ?_ (integral_inv_eq_self F (rotationHaar n))
  apply integral_congr_ae
  filter_upwards with g
  let H (x : E n) := f j L K (g⁻¹,x)
  refine Eq.trans ?_ (MeasureTheory.integral_comp (LinearIsometryEquiv.neg ℝ (E := E n)) H)
  refine Eq.trans ?_ (MeasureTheory.integral_comp g.val.symm (fun x => H (-x)))
  exact integral_congr_ae (Eventually.of_forall (swap hj K L hk ck hl cl g))


private lemma hd_image {X Y : Type} [MetricSpace X] [MetricSpace Y] {u : X → Y}
    (hu : UniformContinuous u) {S : ℕ → Set X} {A : Set X}
    (h : Tendsto (fun i => hausdorffEDist (S i) A) atTop (𝓝 0)) :
    Tendsto (fun i => hausdorffEDist (u '' S i) (u '' A)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := EMetric.uniformContinuous_iff.mp hu ε hε
  have aux (B C : Set X) (hb : hausdorffEDist B C < δ) :
      ∀ x ∈ u '' B, ∃ y ∈ u '' C, edist x y ≤ ε := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := exists_edist_lt_of_hausdorffEDist_lt hx hb
    exact ⟨_,⟨y,hy,rfl⟩,(hd he).le⟩
  filter_upwards [h.eventually (gt_mem_nhds hδ)] with i hi
  exact hausdorffEDist_le_of_mem_edist (aux _ _ hi) (aux _ _ (by rwa [hausdorffEDist_comm]))

private lemma vol_limit (hj : j ≤ n) (S : ℕ → Set (E n)) (A : Set (E n))
    (hs : ∀ i, IsCompact (S i) ∧ Convex ℝ (S i)) (ha : IsCompact A) (ca : Convex ℝ A)
    (h : Tendsto (fun i => hausdorffEDist (S i) A) atTop (𝓝 0)) :
    Tendsto (fun i => intrinsicVolumeSet j (S i)) atTop (𝓝 (intrinsicVolumeSet j A)) := by
  have fin := h.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ⊤ from by simp))
  rcases A.eq_empty_or_nonempty with rfl | hn
  · apply tendsto_const_nhds.congr'
    filter_upwards [fin] with i hi
    rcases (S i).eq_empty_or_nonempty with he | ne
    · simp [he]
    exact (hi.ne (hausdorffEDist_empty ne)).elim
  let B : ConvexBody (E n) := ⟨A,ca,ha,hn⟩
  change Tendsto _ _ (𝓝 (intrinsicVolumeSet j (B : Set (E n))))
  rw [intrinsicVolumeSet_coe]
  apply EMetric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,hd'⟩ := EMetric.continuousAt_iff.mp
    ((continuous_intrinsicVolume (dim n) hj).continuousAt (x := B)) ε he
  filter_upwards [fin,h.eventually (gt_mem_nhds hd)] with i hi hi'
  have ni : (S i).Nonempty := nonempty_of_hausdorffEDist_ne_top hn
    (by rw [hausdorffEDist_comm]; exact hi.ne)
  let C : ConvexBody (E n) := ⟨S i,(hs i).2,(hs i).1,ni⟩
  change edist (intrinsicVolumeSet j (C : Set (E n))) _ < ε
  rw [intrinsicVolumeSet_coe]
  apply hd'
  rw [← ConvexBody.hausdorffEDist_coe]
  exact hi'

private lemma slice_limit (hj : j ≤ n) (P : ℕ → ConvexBody (E n)) (K L : ConvexBody (E n))
    (hp : Tendsto P atTop (𝓝 K)) (g : SO n) :
    ∀ᵐ x ∂euclideanVolume n, Tendsto (fun i => f j (P i) L (g,x)) atTop (𝓝 (f j K L (g,x))) := by
  let D := g.val '' (L : Set (E n))
  have dc : Convex ℝ D := L.convex.linear_image g.val.toLinearMap
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (E n) (E n)).symm
  let Q (B : ConvexBody (E n)) : ConvexBody (EProd n n) :=
    ⟨e '' ((B : Set (E n)) ×ˢ D), (B.convex.prod dc).linear_image e.toLinearEquiv.toLinearMap,
      (B.isCompact.prod (L.isCompact.image g.val.continuous)).image e.continuous,
      (B.nonempty.prod (L.nonempty.image g.val)).image e⟩
  have hq : Tendsto (fun i => Q (P i)) atTop (𝓝 (Q K)) := by
    rw [tendsto_iff_edist_tendsto_0]
    simp only [← ConvexBody.hausdorffEDist_coe]
    apply hd_image (u := e) e.toContinuousLinearMap.uniformContinuous (S := fun i => (P i : Set (E n)) ×ˢ D)
      (A := (K : Set (E n)) ×ˢ D)
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε he
    filter_upwards [EMetric.tendsto_nhds.mp hp ε he] with i hi
    exact hausdorffEDist_prod_le.trans (max_le
      (by rw [ConvexBody.hausdorffEDist_coe]; exact hi.le) (by simp))
  let T := WithLp.fstₗ 2 ℝ (E n) (E n) - WithLp.sndₗ 2 ℝ (E n) (E n)
  let u := WithLp.fstL 2 ℝ (E n) (E n)
  have eq (B : ConvexBody (E n)) (x : E n) :
      u '' {p ∈ Q B | T p = x} = (B : Set (E n)) ∩ move g x L := by
    ext z
    constructor
    · rintro ⟨p,⟨⟨⟨a,b⟩,⟨ha,y,hy,hb⟩,rfl⟩,ht⟩,rfl⟩
      change a - b = x at ht
      change g.val y = b at hb
      exact ⟨ha,y,hy,show g.val y + x = a by rw [hb,← ht,add_sub_cancel]⟩
    · rintro ⟨hz,y,hy,hyz⟩
      exact ⟨e (z,g.val y),⟨⟨(z,g.val y),⟨hz,y,hy,rfl⟩,rfl⟩,
        show z - g.val y = x by rw [← hyz,add_sub_cancel_left]⟩,rfl⟩
  filter_upwards [(fiber_convergence (fun i => Q (P i)) (Q K) T hq).2.2.2] with x hx
  have lim := hd_image u.uniformContinuous hx.2
  simp only [eq] at lim
  have reg (B : ConvexBody (E n)) :=
    And.intro (B.isCompact.inter (compact_move L.isCompact g x))
      (B.convex.inter (convex_move L.convex g x))
  exact vol_limit hj _ _ (fun i => reg (P i)) (reg K).1 (reg K).2 lim

private lemma radius {K : Set (E n)} (hk : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ K ⊆ closedBall 0 r := by
  obtain ⟨r,hr,h⟩ := hk.isBounded.exists_pos_norm_le
  exact ⟨r,hr,fun x hx => mem_closedBall_zero_iff.mpr (h x hx)⟩

private lemma int_f (hj : j ≤ n) (K L : Set (E n)) (hk : IsCompact K) (ck : Convex ℝ K)
    (hl : IsCompact L) (cl : Convex ℝ L) :
    Integrable (f j K L) ((rotationHaar n).prod (euclideanVolume n)) := by
  obtain ⟨r,hr,kr⟩ := radius hk
  obtain ⟨s,hs,ls⟩ := radius hl
  obtain ⟨C,_,_,hb,hd⟩ := motion_domination hj r s hr.le hs.le
  exact hb.mono' (motion_regular hj K L hk ck hl cl).2.aestronglyMeasurable
    (Eventually.of_forall fun p => hd K L kr ls p.1 p.2)

private lemma prod_eq (hj : j ≤ n) (K L : Set (E n)) (hk : IsCompact K) (ck : Convex ℝ K)
    (hl : IsCompact L) (cl : Convex ℝ L) :
    kinematicIntegral j K L = ∫ p, f j K L p ∂(rotationHaar n).prod (euclideanVolume n) :=
  (integral_prod _ (int_f hj K L hk ck hl cl)).symm

private lemma cont (hj : j ≤ n) (L : Set (E n)) (hl : IsCompact L) (cl : Convex ℝ L) :
    IsHausdorffContinuous (fun K => kinematicIntegral j K L) := by
  rcases L.eq_empty_or_nonempty with rfl | hn
  · simp [IsHausdorffContinuous, kinematicIntegral, intrinsicVolumeSet_empty]
    exact continuous_const
  let B : ConvexBody (E n) := ⟨L,cl,hl,hn⟩
  unfold IsHausdorffContinuous
  simp_rw [show ∀ K : ConvexBody (E n), kinematicIntegral j K L =
    ∫ p, f j K L p ∂(rotationHaar n).prod (euclideanVolume n) from
    fun K => prod_eq hj _ _ K.isCompact K.convex hl cl]
  apply continuous_iff_seqContinuous.mpr
  intro P K hp
  obtain ⟨r,hr,kr⟩ := radius K.isCompact
  obtain ⟨s,hs,ls⟩ := radius hl
  obtain ⟨C,_,_,hb,hd⟩ := motion_domination hj (r+1) s (by positivity) hs.le
  have hm (A : ConvexBody (E n)) : Measurable (f j A L) :=
    (motion_regular hj _ _ A.isCompact A.convex hl cl).2
  refine tendsto_integral_filter_of_dominated_convergence (l := atTop) (F := fun i => f j (P i) L)
    (f := f j K L) _ (Eventually.of_forall fun i => (hm (P i)).aestronglyMeasurable) ?_ hb ?_
  · filter_upwards [Metric.tendsto_nhds.mp hp 1 one_pos] with i hi
    have hi' : (P i : Set (E n)) ⊆ closedBall 0 (r+1) := by
      intro x hx
      obtain ⟨y,hy,hy'⟩ := exists_dist_lt_of_hausdorffDist_lt hx hi
        ConvexBody.hausdorffEDist_ne_top
      exact mem_closedBall.mpr ((dist_triangle x y 0).trans
        (by rw [add_comm r]; exact add_le_add hy'.le (mem_closedBall.mp (kr hy))))
    exact Eventually.of_forall fun p => hd _ _ hi' ls p.1 p.2
  · apply (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto_fun (l := atTop)
      (fun i => hm (P i)) (hm K))).mpr
    exact Eventually.of_forall (slice_limit hj P K B hp)

private lemma val (hj : j ≤ n) (M : Set (E n)) (hm : IsCompact M) (cm : Convex ℝ M) :
    IsConvexValuation (fun K => kinematicIntegral j K M) := by
  constructor
  · simp [kinematicIntegral, intrinsicVolumeSet_empty]
  intro K L hk ck hl cl cu
  dsimp only
  rw [prod_eq hj _ _ (hk.union hl) cu hm cm, prod_eq hj _ _ (hk.inter hl) (ck.inter cl) hm cm,
    prod_eq hj _ _ hk ck hm cm, prod_eq hj _ _ hl cl hm cm,
    ← integral_add (int_f hj _ _ (hk.union hl) cu hm cm)
      (int_f hj _ _ (hk.inter hl) (ck.inter cl) hm cm),
    ← integral_add (int_f hj _ _ hk ck hm cm) (int_f hj _ _ hl cl hm cm)]
  apply integral_congr_ae
  filter_upwards with p
  let S := move p.1 p.2 M
  have hs := compact_move hm p.1 p.2
  have cs := convex_move cm p.1 p.2
  have h := GValuationLaw.intrinsicVolumeSet_valuation (j := j) (V := E n) (by rwa [dim]) (K ∩ S) (L ∩ S)
    (hk.inter hs) (ck.inter cs) (hl.inter hs) (cl.inter cs)
    (by rw [← Set.union_inter_distrib_right]; exact cu.inter cs)
  rw [← Set.union_inter_distrib_right, show (K ∩ S) ∩ (L ∩ S) = (K ∩ L) ∩ S by
    ext; simp; tauto] at h
  exact h

private lemma trans_right (K L : Set (E n)) (a : E n) :
    kinematicIntegral j K ((fun x => a + x) '' L) = kinematicIntegral j K L := by
  apply integral_congr_ae
  filter_upwards with g
  refine Eq.trans ?_ (integral_add_left_eq_self (μ := euclideanVolume n)
    (fun x => f j K L (g,x)) (g.val a))
  apply integral_congr_ae
  filter_upwards with x
  simp only [f, move, Set.image_image, map_add, add_assoc, add_left_comm]

private lemma rot_right (K L : Set (E n)) (a : SO n) :
    kinematicIntegral j K (a.val '' L) = kinematicIntegral j K L := by
  refine Eq.trans ?_ (integral_mul_right_eq_self (μ := rotationHaar n)
    (fun g => ∫ x, f j K L (g,x)) a)
  apply integral_congr_ae
  filter_upwards with g
  simp only [f, move, Set.image_image]
  rfl

theorem valuations : GKinematicValuationSpec.valuations := by
  intro n j hj L hl cl
  have sym (A : Set (E n)) (ha : IsCompact A) (ca : Convex ℝ A) :
      kinematicIntegral j L A = kinematicIntegral j A L := symmetry hj L A hl cl ha ca
  have hv := val hj L hl cl
  have hc := cont hj L hl cl
  refine ⟨⟨hv,hc,?_,?_⟩,⟨⟨?_,?_⟩,?_,fun K _ _ a => trans_right L K a,
    fun K _ _ a => rot_right L K a⟩⟩
  · intro K hk ck a
    exact (sym _ (hk.image (continuous_const.add continuous_id')) (ck.translate a)).symm.trans
      ((trans_right L K a).trans (sym K hk ck))
  · intro K hk ck a
    have ca : Convex ℝ (a.val '' K) := ck.linear_image a.val.toLinearMap
    exact (sym _ (hk.image a.val.continuous) ca).symm.trans
      ((rot_right L K a).trans (sym K hk ck))
  · exact (sym ∅ isCompact_empty convex_empty).trans hv.1
  · intro K M hk ck hm cm cu
    rw [sym _ (hk.union hm) cu, sym _ (hk.inter hm) (ck.inter cm), sym K hk ck, sym M hm cm]
    exact hv.2 K M hk ck hm cm cu
  · unfold IsHausdorffContinuous
    simp_rw [show ∀ A : ConvexBody (E n), kinematicIntegral j L A = kinematicIntegral j A L
      from fun A => sym _ A.isCompact A.convex]
    exact hc


private lemma scale_set (hj : j ≤ n) {A : Set (E n)} (ha : IsCompact A) (ca : Convex ℝ A)
    {c : ℝ} (hc : 0 ≤ c) :
    intrinsicVolumeSet j (c • A) = c^j * intrinsicVolumeSet j A := by
  rcases A.eq_empty_or_nonempty with rfl | hn
  · simp [intrinsicVolumeSet_empty]
  let B : ConvexBody (E n) := ⟨A,ca,ha,hn⟩
  change intrinsicVolumeSet j ((c • B : ConvexBody (E n)) : Set (E n)) =
    c^j * intrinsicVolumeSet j (B : Set (E n))
  rw [intrinsicVolumeSet_coe, intrinsicVolumeSet_coe, intrinsicVolume_smul (dim n) hj B c hc]

private lemma scale_pos (hj : j ≤ n) (K L : Set (E n)) (hk : IsCompact K) (ck : Convex ℝ K)
    (hl : IsCompact L) (cl : Convex ℝ L) {c : ℝ} (hc : 0 < c) (g : SO n) :
    (∫ x, f j (c • K) (c • L) (g,x)) = c^(n+j) * ∫ x, f j K L (g,x) := by
  have eq (x : E n) : move g x (c • L) = c • move g (c⁻¹ • x) L := by
    change (fun y => g.val y + x) '' ((fun y => c • y) '' L) =
      (fun y => c • y) '' ((fun y => g.val y + c⁻¹ • x) '' L)
    simp only [Set.image_image, map_smul, smul_add, smul_inv_smul₀ hc.ne']
  have pt (x : E n) : f j (c • K) (c • L) (g,x) = c^j * f j K L (g,c⁻¹ • x) := by
    simp only [f, eq, ← Set.smul_set_inter₀ hc.ne']
    exact scale_set hj (hk.inter (compact_move hl _ _)) (ck.inter (convex_move cl _ _)) hc.le
  simp_rw [pt]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x => f j K L (g,x)) hc.le, smul_eq_mul, dim, pow_add]
  ring

private lemma scale_zero [NeZero n] (K L : Set (E n)) :
    kinematicIntegral j ((0 : ℝ) • K) ((0 : ℝ) • L) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with g
  apply integral_eq_zero_of_ae
  filter_upwards [(euclideanVolume n).ae_ne 0] with x hx
  have he : (0 : ℝ) • K ∩ (fun y => g.val y + x) '' ((0 : ℝ) • L) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz,y,hy,rfl⟩
    have h : y = 0 := Set.zero_smul_set_subset (α := ℝ) L hy
    have h' : g.val y + x = 0 := Set.zero_smul_set_subset (α := ℝ) K hz
    exact hx (by simpa [h] using h')
  rw [he,intrinsicVolumeSet_empty]
  rfl

theorem scaling : GKinematicValuationSpec.scaling := by
  intro n j hj K L hk ck hl cl c hc
  rcases hc.eq_or_lt with rfl | h
  · by_cases hn : n = 0
    · subst n
      have hzero (A : Set (E 0)) : (0 : ℝ) • A = A := by
        change (fun y : E 0 => (0 : ℝ) • y) '' A = A
        rw [show (fun y : E 0 => (0 : ℝ) • y) = id from funext fun _ => Subsingleton.elim _ _,
          Set.image_id]
      simp [hzero, Nat.eq_zero_of_le_zero hj]
    · letI : NeZero n := ⟨hn⟩
      rw [scale_zero,zero_pow (show n+j ≠ 0 by omega),zero_mul]
  · unfold kinematicIntegral
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall (scale_pos hj K L hk ck hl cl h))

end A056.Geometry.GKinematicValuation
