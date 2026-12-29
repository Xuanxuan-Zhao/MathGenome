import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GridMeasurable
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.OrderedPrism
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GridData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.NormalPush
import Mathlib.MeasureTheory.Integral.Prod

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GridSweep
noncomputable section
open Set MeasureTheory TopologicalSpace Filter A056.GridSweep
open scoped Topology NNReal ContDiff A056.IntegerFlatMetric
namespace A056.GridMeasurable
variable {N k : ℕ} {m : ℤ}

open PolyhedralOperations OrderedPrism

private lemma pieceRep (p : Piece N k) (hs : Geometry.IsSimplex p.cell) (z : ℤ) :
    ∃ (v : Fin (k+1) → E N) (w : ℤ), z • p.act = w • orderedSimplex v := by
  obtain ⟨v,hv,he⟩ := vertices hs p.dim
  obtain ⟨f,P,hp,eq,sign⟩ := SimplexStokes.identification v hv
  have ornt := orientation p ⟨f,P,hp⟩ (eq.trans he).symm
  change p.act = polytopeCurrent f P ∨ p.act = -polytopeCurrent f P at ornt
  refine ⟨v,?_⟩
  rcases ornt with e|e <;> rcases sign with a|a <;> rw [e,a]
  · exact ⟨z,rfl⟩
  · exact ⟨-z,by simp⟩
  · exact ⟨-z,by simp⟩
  · exact ⟨z,rfl⟩

private lemma sigmaNat (N k : ℕ) : SigmaCompactSpace (PolyhedralChain N k) := by
  let F (l : ℕ) (w : Fin l → ℤ) (x : Fin l → Fin (k+1) → E N) :=
    ∑ i, w i • simplex (x i)
  have hc (l w) : Continuous (F l w) := by
    exact continuous_finsetSum _ fun i _ =>
      (continuous_simplex.comp (continuous_apply i)).const_smul (w i)
  apply isSigmaCompact_univ_iff.mp
  have he : (univ : Set (PolyhedralChain N k)) = ⋃ l, ⋃ w, range (F l w) := by
    refine eq_univ_of_forall (s := ⋃ l, ⋃ w, range (F l w)) ?_ |>.symm
    intro A
    obtain ⟨D,s,p,n,_,_,hs,ht⟩ := refinement A.property
    choose v w h using fun i => pieceRep (p i)
      (by rw [(hs i).2.2.2]; exact (hs i).2.1) (n i)
    let e := (Fintype.equivFin ↥s).symm
    refine mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨w ∘ e,v ∘ e,?_⟩⟩
    apply Subtype.ext
    rw [ht]
    unfold F
    change (polyhedralIn (univ : Set (E N)) k).subtype _ = _
    rw [map_sum]
    exact Fintype.sum_equiv e _ _ fun i => (h (e i)).symm
  rw [he]
  exact isSigmaCompact_iUnion _ fun l => isSigmaCompact_iUnion _ fun w =>
    isSigmaCompact_range (hc l w)

private theorem sigmaFlat (N : ℕ) (m : ℤ) : SigmaCompactSpace (PolyhedralChain N m) := by
  cases m with
  | ofNat k => exact sigmaNat N k
  | negSucc k =>
    haveI := polyhedral_outside (N := N) (m := Int.negSucc k) (Or.inl (by omega))
    infer_instance

private lemma normUnique (p : AddGroupNorm (PolyhedralChain N m))
    (h : letI := p.toNormedAddCommGroup
         ∀ A B : PolyhedralChain N m, dist A B = (polyhedralFlat (A-B)).toReal) :
    p = IntegerFlatMetric.flatNorm N m := by
  ext A
  have he := h A 0
  letI := p.toNormedAddCommGroup
  rw [dist_eq_norm] at he
  rw [sub_zero] at he
  exact he

theorem separation_conditional : Spec.separation := by
  intro N m p
  intro h
  have hp := normUnique p h
  subst p
  haveI := sigmaFlat N m
  exact ⟨this,inferInstance⟩

private lemma weakMeas {X : Type*} [MeasurableSpace X] {f : X → PolyhedralChain N m}
    (h : ∀ α : AmbientTest N m, Measurable fun x => (f x).val α) :
    @Measurable _ _ _ (borel (PolyhedralChain N m)) f := by
  haveI := sigmaFlat N m
  let U (α : AmbientTest N m) := {p : PolyhedralChain N m × PolyhedralChain N m |
    p.1.val α ≠ p.2.val α}
  have ho (α) : IsOpen (U α) :=
    isOpen_ne_fun ((IntegerFlatMetric.test_lipschitz α).continuous.comp continuous_fst)
      ((IntegerFlatMetric.test_lipschitz α).continuous.comp continuous_snd)
  obtain ⟨s,hs,he⟩ := isOpen_iUnion_countable U ho
  haveI := hs.to_subtype
  let Evl (A : PolyhedralChain N m) (α : ↥s) := A.val α.val
  have hinj : Function.Injective Evl := by
    intro A B hAB
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro α
    by_contra hn
    have hu : (A,B) ∈ ⋃ i, U i := mem_iUnion.mpr ⟨α,hn⟩
    rw [← he] at hu
    obtain ⟨β,hβ⟩ := mem_iUnion.mp hu
    obtain ⟨hb,hh⟩ := mem_iUnion.mp hβ
    exact hh (congrFun hAB ⟨β,hb⟩)
  have hc : Continuous Evl := continuous_pi fun α =>
    (IntegerFlatMetric.test_lipschitz α.val).continuous
  have hm : Measurable (Evl ∘ f) := Measurable.of_eval fun α => h α.val
  letI := borel (PolyhedralChain N m)
  haveI : BorelSpace (PolyhedralChain N m) := ⟨rfl⟩
  apply measurable_of_isClosed
  intro K hk
  obtain ⟨C,hC,hU⟩ := isSigmaCompact_univ.of_isClosed_subset hk (subset_univ K)
  rw [← hU, preimage_iUnion]
  refine MeasurableSet.iUnion fun j => ?_
  simpa only [preimage_comp,preimage_image_eq _ hinj] using
    hm ((hC j).image hc).isClosed.measurableSet

private lemma normal (A : PolyhedralChain N m) : CompactNormal A.val :=
  ⟨(PolyhedralOperations.support A).1,(PolyhedralOperations.support A).2.1,
    (PolyhedralOperations.support (IntegerFlatMetric.boundary N m A)).2.1⟩

variable {δ η : ℝ}
private lemma rampLip (hd : 0 < δ) (he : gridWidthOK η) :
    ∃ L : ℝ≥0, 1 ≤ L ∧ LipschitzWith L (gridCoordinate δ η 0) := by
  let d := 2*η
  have hp : 0 < d := by unfold d; linarith [he.1]
  have h1 : d ≤ 1 := by unfold d; linarith [he.2]
  let j (x : ℝ) := ⌊(x - 0 + η * δ) / δ⌋
  let a (x : ℝ) := (j x : ℝ) * δ
  let r (x : ℝ) := x - 0 + η * δ - a x
  have hr (x) : 0 ≤ r x ∧ r x < δ := by
    have h := Int.floor_eq_iff.mp (show ⌊(x - 0 + η * δ) / δ⌋ = j x from rfl)
    rw [le_div_iff₀ hd, div_lt_iff₀ hd] at h
    unfold r a
    constructor <;> linarith
  let f := gridCoordinate δ η 0
  have formula (x) : f x * d = a x * d + min (δ*d) (r x) := by
    change (a x + min δ (r x / d)) * d = _
    rw [add_mul,min_mul_of_nonneg _ _ hp.le,div_mul_cancel₀ _ hp.ne']
  have bound (x y : ℝ) (h : x ≤ y) :
      f x ≤ f y ∧ (f y - f x)*d ≤ y-x := by
    have ha : j x ≤ j y := Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hd.le)
    have eq : r y - r x = y - x - (a y - a x) := by unfold r; ring
    rw [← mul_le_mul_iff_left₀ hp,sub_mul,formula,formula]
    rcases ha.eq_or_lt with hh|hh
    · have e : a x = a y := by unfold a; rw [hh]
      rw [e] at eq ⊢
      simp only [min_def]
      split_ifs <;> constructor <;> linarith
    · have lt : (j x : ℝ) + 1 ≤ j y := by exact_mod_cast hh
      have gap : a x + δ ≤ a y := by
        unfold a
        nlinarith [mul_le_mul_of_nonneg_right lt hd.le]
      have up : r x - δ*(1-d) ≤ min (δ*d) (r x) :=
        le_min (by linarith [(hr x).2]) (by nlinarith)
      have low : 0 ≤ min (δ*d) (r y) := le_min (by positivity) (hr y).1
      constructor
      · nlinarith [min_le_left (δ*d) (r x)]
      · nlinarith [min_le_right (δ*d) (r y), mul_nonneg (show 0 ≤ a y-a x-δ by linarith)
          (sub_nonneg.mpr h1)]
  refine ⟨⟨1/d,by positivity⟩,show (1:ℝ) ≤ 1/d from (le_div_iff₀ hp).mpr (by linarith),
    LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  change dist (f x) (f y) ≤ 1 / d * dist x y
  rw [Real.dist_eq,Real.dist_eq,div_mul_eq_mul_div,one_mul,le_div_iff₀ hp]
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr (bound x y h).1),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact (bound x y h).2
  · rw [abs_of_nonneg (sub_nonneg.mpr (bound y x h).1),abs_of_nonneg (sub_nonneg.mpr h)]
    exact (bound y x h).2

private def compress (δ η : ℝ) (b : Fin N → Prop) [DecidablePred b] (v x : E N) : E N :=
  WithLp.toLp 2 fun i => if b i then gridCoordinate δ η (v i) (x i) else x i

private lemma compressLip (hd : 0 < δ) (he : gridWidthOK η)
    (b : Fin N → Prop) [DecidablePred b] :
    ∃ K : ℝ≥0, (∀ v, LipschitzWith K (compress δ η b v)) ∧
      ∀ x, LipschitzWith K (fun v => compress δ η b v x) := by
  obtain ⟨L,h1,hL⟩ := rampLip hd he
  have eq (v t) : gridCoordinate δ η v t = gridCoordinate δ η 0 (t-v) := by
    simp [gridCoordinate]
  have ht := PiLp.lipschitzWith_toLp 2 (fun _ : Fin N => ℝ)
  refine ⟨_ * L,fun v => ht.comp (LipschitzWith.of_dist_le_mul ?_),
    fun x => ht.comp (LipschitzWith.of_dist_le_mul ?_)⟩
  · intro x y
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    simp only
    split
    · rw [eq,eq _ (y i)]
      exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
        (by rw [dist_sub_right]; exact PiLp.dist_apply_le x y i) L.coe_nonneg)
    · exact (PiLp.dist_apply_le x y i).trans (le_mul_of_one_le_left dist_nonneg h1)
  · intro v w
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    simp only
    split
    · rw [eq,eq (w i)]
      exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
        (by rw [dist_sub_left]; exact PiLp.dist_apply_le v w i) L.coe_nonneg)
    · rw [dist_self]; positivity

private lemma intervalMeas {X : Type*} [MeasurableSpace X] (A : X → PolyhedralChain N m)
    (hA : ∀ α : AmbientTest N m, Measurable fun x => (A x).val α)
    (β : AmbientTest (N+1) (m+1)) :
    Measurable fun x => intervalPairing (A x).val β := by
  let u (s : ℝ) (x : X) := (A x).val (sliceTest m β s)
  have hu := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := u)
    (fun x => SmoothPush.sliceCont (normal (A x)) β) (fun s => (hA _).stronglyMeasurable)
  simp only [intervalPairing,intervalIntegral.integral_of_le zero_le_one]
  exact (hu.integral_prod_left (μ := volume.restrict (Ioc 0 1))).measurable

private lemma fixedStep {X : Type*} [MeasurableSpace X] {g : E N → E N} {L : ℝ≥0}
    (hg : LipschitzWith L g) (A : X → PolyhedralChain N m)
    (hA : ∀ α : AmbientTest N m, Measurable fun x => (A x).val α)
    (B : X → PolyhedralChain N (m+1))
    (hb : ∀ x, IsHomotopyCurrent (A x).val id g (B x).val)
    (α : AmbientTest N (m+1)) : Measurable fun x => (B x).val α := by
  obtain ⟨F,a⟩ := NormalPush.regularize (LipschitzWith.id (α := E N))
  obtain ⟨G,b⟩ := NormalPush.regularize hg
  let W (j : ℕ) := straightHomotopy (F j) (G j)
  choose χ hχ hc _ h1 _ using fun j : ℕ =>
    pullback_cutoff (U := (⊤ : Opens (E (N+1)))) (f := id) 0 (α := fun _ => 0)
      (isCompact_closedBall (0 : E (N+1)) (j : ℝ)) (subset_univ _)
      contDiffOn_id (fun _ _ => contDiffAt_const)
  apply measurable_of_tendsto_metrizable (fun j =>
    intervalMeas A hA (cutoffPullback (W j) (χ j) α))
  apply tendsto_pi_nhds.mpr
  intro x
  obtain ⟨P,hp,hn,_⟩ := SmoothPush.interval (normal (A x))
  obtain ⟨Q,hq,hl⟩ := hb x
  have e : Q = P := ContinuousLinearMap.ext fun β => (hq β).trans (hp β).symm
  subst Q
  obtain ⟨R,_,hr⟩ := hn.1.isBounded.exists_pos_norm_le
  obtain ⟨n,hn'⟩ := exists_nat_gt R
  let ψ (j : ℕ) := χ (max n j)
  have ht := (hl α).2 W ψ ⟨NormalPush.straightApprox a b hn.1,fun j =>
    ⟨hχ _,hc _,fun z hz => h1 _ z (by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (hr z hz).trans (hn'.le.trans (by exact_mod_cast le_max_left n j))),
      fun _ _ => SmoothHomotopy.smoothAt (a.smooth j).contDiffAt (b.smooth j).contDiffAt⟩⟩
  apply ht.congr'
  filter_upwards [eventually_ge_atTop n] with j hj
  change P (cutoffPullback (W j) (χ (max n j)) α) = _
  rw [max_eq_right hj,hp]

private lemma uniformShift {V : Type} [MetricSpace V] {g : V → E N → E N} {L : ℝ≥0}
    (hg : ∀ x, LipschitzWith L (fun v => g v x)) {v : V} {w : ℕ → V}
    (hw : Tendsto w atTop (𝓝 v)) (U : Set (E N)) :
    TendstoUniformlyOn (fun j => g (w j)) (g v) atTop U := by
  have h : Tendsto (fun j => (L : ℝ) * dist v (w j)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (L : ℝ))).mul
      (tendsto_const_nhds.dist hw (a := v))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds hε)] with j hj
  exact fun x _ => lt_of_le_of_lt ((hg x).dist_le_mul v (w j)) hj

private lemma stepCont {V : Type} [MetricSpace V] {g : V → E N → E N} {L : ℝ≥0}
    (hl : ∀ v, LipschitzWith L (g v))
    (hg : ∀ x, LipschitzWith L (fun v => g v x))
    (A : PolyhedralChain N m) (B : V → PolyhedralChain N (m+1))
    (hb : ∀ v, IsHomotopyCurrent A.val id (g v) (B v).val)
    (α : AmbientTest N (m+1)) : Continuous fun v => (B v).val α := by
  obtain ⟨P,hp,hn,_⟩ := SmoothPush.interval (normal A)
  have he (v) : IsPushLimit P (straightHomotopy id (g v)) (B v).val := by
    obtain ⟨Q,hq,h⟩ := hb v
    have e : Q = P := ContinuousLinearMap.ext fun β => (hq β).trans (hp β).symm
    exact e ▸ h
  apply continuous_iff_seqContinuous.mpr
  intro w v hw
  obtain ⟨U,hu,hi,_⟩ := exists_compact_between hn.1 isOpen_univ (subset_univ _)
  let t := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (N+1)) 0
  obtain ⟨hc,M,hM⟩ := NormalPush.smulFamily
    ((LipschitzWith.const (1 : ℝ)).sub t.lipschitzWith)
    (fun _ => (spaceProjection N).lipschitzWith)
    (f := spaceProjection N) (fun _ _ => Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Eventually.of_forall fun _ _ _ => by simpa) hu
  obtain ⟨hd,R,hR⟩ := NormalPush.smulFamily t.lipschitzWith
    (fun j => (hl (w j)).comp (spaceProjection N).lipschitzWith)
    (fun V _ => ((uniformShift hg hw univ).comp (spaceProjection N)).mono
      (fun _ _ => mem_univ _)) hu
  exact NormalPush.continuity (F := fun j => straightHomotopy id (g (w j)))
    (R := fun j => (B (w j)).val) hn isOpen_interior hi
    (fun j => ((hM j).add (hR j)).mono interior_subset)
    ((hc.add hd).mono (hi.trans interior_subset)) (he v) (fun j => he _) α

private abbrev Shift (N : ℕ) (δ : ℝ) := ↥(gridShifts N δ)

private lemma shiftLip (hd : 0 < δ) (he : gridWidthOK η)
    (b : Fin N → Prop) [DecidablePred b] :
    ∃ K : ℝ≥0, (∀ v : Shift N δ, LipschitzWith K (compress δ η b v.val)) ∧
      ∀ x, LipschitzWith K (fun v : Shift N δ => compress δ η b v.val x) := by
  obtain ⟨K,hk,hx⟩ := compressLip hd he b
  exact ⟨K,fun v => hk v.val,fun x => LipschitzWith.of_dist_le_mul fun v w =>
    (hx x).dist_le_mul v.val w.val⟩

private lemma pushMeas (hd : 0 < δ) (he : gridWidthOK η)
    (r : ℕ) (A : PolyhedralChain N m) (B : Shift N δ → PolyhedralChain N m)
    (hb : ∀ v, IsPushLimit A.val (partialCompression δ η v.val r) (B v).val)
    (α : AmbientTest N m) : Measurable fun v => (B v).val α := by
  obtain ⟨K,hk,hx⟩ := shiftLip hd he (fun i : Fin N => i.val < r)
  apply Continuous.measurable
  apply continuous_iff_seqContinuous.mpr
  intro w v hw
  exact NormalPush.continuity (F := fun j => partialCompression δ η (w j).val r)
    (R := fun j => (B (w j)).val) (normal A) isOpen_univ (subset_univ _)
    (fun j => (hk (w j)).lipschitzOnWith)
    (uniformShift (g := fun v : Shift N δ => partialCompression δ η v.val r) hx hw _)
    (hb v) (fun j => hb _) α

private lemma sweepMeas (hd : 0 < δ) (he : gridWidthOK η)
    (i : Fin N) (S : Shift N δ → Step N)
    (hs : ∀ v, IsStep δ η v.val i (S v))
    (A : Shift N δ → PolyhedralChain N m)
    (ha : ∀ α : AmbientTest N m, Measurable fun v => (A v).val α)
    (α : AmbientTest N (m+1)) :
    Measurable fun v => (S v m (A v)).val α := by
  obtain ⟨K,hk,hx⟩ := shiftLip hd he (fun j => j = i)
  let u (v w : Shift N δ) := (S v m (A w)).val α
  have hu : StronglyMeasurable (Function.uncurry u) := by
    apply stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    · intro w
      exact stepCont (g := fun v : Shift N δ => change δ η v.val i) hk hx (A w)
        (fun v => S v m (A w)) (fun v => ((hs v).1 m _).1) α
    · intro v
      exact (fixedStep (hk v) A ha (fun w => S v m (A w))
        (fun w => ((hs v).1 m _).1) α).stronglyMeasurable
  exact hu.measurable.comp (measurable_id.prodMk measurable_id)

theorem outputs_conditional : GridSweep.Spec.sweep → Spec.outputs := by
  intro sw N δ η hd he
  choose P S hs using fun v : Shift N δ => sw hd he v.property
  refine ⟨P,S,hs,?_⟩
  intro p hp m A
  have eq : p = IntegerFlatMetric.flatNorm N := funext fun j => normUnique (p j) (hp j)
  subst p
  have hP (r : ℕ) (hr : r ≤ N) := pushMeas hd he r A (fun v => P v r m A)
    (fun v => ((hs v).2.1 r hr m A).1)
  have hS (i : Fin N) := sweepMeas hd he i (fun v => S v i) (fun v => (hs v).1 i)
    (fun v => P v i.val m A) (hP i.val i.isLt.le)
  refine ⟨fun r hr => weakMeas (hP r hr),fun i => weakMeas
    (sweepMeas hd he i (fun v => S v i) (fun v => (hs v).1 i)
      (fun _ => A) (fun _ => measurable_const)),fun i => weakMeas (hS i),?_⟩
  apply weakMeas
  intro α
  let ev : PolyhedralChain N (m+1) →+ ℝ :=
    { toFun := fun B => B.val α
      map_add' := fun _ _ => rfl
      map_zero' := rfl }
  change Measurable fun v => ev (total (P v) (S v) m A)
  simp only [total,AddMonoidHom.finsetSum_apply,map_sum]
  exact Finset.measurable_fun_sum _ fun i _ => hS i α

end A056.GridMeasurable

theorem _root_.«A056».«GridMeasurable».«outputs» : _root_.«A056».«GridMeasurable».«Spec».«outputs» :=
  @_root_.«A056».«GridMeasurable».«outputs_conditional» (@_root_.«A056».«GridSweep».«sweep»)
theorem _root_.«A056».«GridMeasurable».«separation» : _root_.«A056».«GridMeasurable».«Spec».«separation» :=
  @_root_.«A056».«GridMeasurable».«separation_conditional»
