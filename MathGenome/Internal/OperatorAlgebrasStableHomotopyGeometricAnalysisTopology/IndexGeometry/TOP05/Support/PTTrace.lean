import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PTTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PTCoordinates
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.DeformationTrace

noncomputable section
open Set Filter Topology
open scoped OnePoint unitInterval Manifold
namespace IndexGeometry.TOP05.PTTrace
open BordismSpec StructuredZeroSpec Result44.NormalMap
open FramedCollapse (Local local_lift toSlab slab_join toSlab_cont resizeH resizeH_val
  homeo_local local_slab normal_chart local_smooth_add)
open Collars (joinTime)
open JointGeometry.UniversalBundle
open Function (invFun)
variable {G : StructureGroup} {n r q d : ℕ} {K : TopCat.{0}}
variable {T : Trace G n K} {A B : Cycle G n K}

abbrev N (T : Trace G n K) := Total T.data
def zero (T : Trace G n K) (w : T.W) : N T := ⟨(w,0),Submodule.zero_mem _⟩
def loc (T : Trace G n K) (w : T.W) := joinTime (T.space w,T.height w)
def time (T : Trace G n K) (w : T.W) : I := ⟨T.height w,T.interval w⟩
def add (T : Trace G n K) (p : N T) := loc T p.val.1 + p.val.2
def slab (T : Trace G n K) := toSlab ∘ add T

lemma emb (T : Trace G n K) : IsEmbedding (loc T) := T.embedded.2.1
lemma cont (T : Trace G n K) : Continuous (slab T) :=
  toSlab_cont.comp (((emb T).continuous.comp (continuous_fst.comp continuous_subtype_val)).add
    (continuous_snd.comp continuous_subtype_val))
lemma core (w : T.W) : slab T (zero T w) = (time T w,T.space w) := by
  simp only [slab,Function.comp_apply,add,zero,add_zero]
  exact slab_join _ (time T w)

def lift {e : ℕ} (h : d = e) (v : V d) : V (e+1) := Fin.snoc (resize h v) 0

lemma carried {e s l : ℕ} {a : Datum G r d q} {b : Datum G s (e+1) l}
    {hd : d = e} {hq : q = l} (h : Carries a b (lift hd) (resize hq)) :
    HEq a.plane b.plane ∧ ∀ w : b.normal, ∃ v : a.normal, w.val = lift hd v.val := by
  obtain rfl := h.1
  subst e l
  have k : Carries a b (TraceGlue.liftVec d) id := h
  have eq := TraceGlue.carried_unique k (c := DeformationTrace.graphDatum a 0)
    (DeformationTrace.collarLift (DeformationTrace.carries_id a))
  obtain ⟨L,m,_⟩ := TraceGlue.carried_equiv k
  refine ⟨by rw [eq],fun w => ?_⟩
  obtain ⟨v,rfl⟩ := L.surjective w
  exact ⟨v,m v⟩

def graphN (T : Trace G n K) (p : N T) := (loc T p.val.1,p.val.2)
def graphA (A : Cycle G n K) {e : ℕ} (hd : A.d = e) (p : I × Normal A) :=
  (joinTime (resize hd (A.emb p.2.val.1),p.1.val),lift hd p.2.val.2)

lemma graphA_emb {e : ℕ} (hd : A.d = e) : IsEmbedding (graphA A hd) := by
  subst e
  have i : IsEmbedding (FramedCollapse.fromSlab (d := A.d)) :=
    Function.LeftInverse.isEmbedding (f := toSlab) (fun p => slab_join p.2 p.1)
      toSlab_cont FramedCollapse.fromSlab_cont
  have j : IsEmbedding (TraceGlue.liftVec A.d) :=
    Function.LeftInverse.isEmbedding (f := DeformationTrace.headVec)
      (fun v => DeformationTrace.headJoin v 0) (DeformationTrace.headSmooth _).continuous
      (TraceGlue.liftVec _).continuous_of_finiteDimensional
  exact ((i.comp (IsEmbedding.id.prodMap A.embedded.2.1)).prodMap j).comp
    ((Homeomorph.prodAssoc I A.M (V A.d)).symm.isEmbedding.comp
      (IsEmbedding.id.prodMap IsEmbedding.subtypeVal))

lemma add_lift {e : ℕ} (hd : d = e) (t : I) (x v : V d) :
    joinTime (resize hd x,t.val) + lift hd v = joinTime (resize hd (x+v),t.val) := by
  subst e
  ext i
  cases i using Fin.lastCases <;> simp [joinTime,lift,resize]

/-- Inside the collar the embedded normal bundle is the product of the
interval with the end normal bundle, with zero last vector coordinate. -/
lemma band {t : I} (ha : Collar T A t.val) (hd : A.d = T.d) :
    ∀ᶠ s in 𝓝 t, (∀ p : N T, time T p.val.1 = s →
      ∃ u : Normal A, graphA A hd (s,u) = graphN T p) ∧
      ∀ u : Normal A, graphA A hd (s,u) ∈ range (graphN T) := by
  obtain ⟨ε,hε,_,_,hq,_,h⟩ := ha
  filter_upwards [Metric.ball_mem_nhds t hε] with s hs
  obtain ⟨l,k⟩ := h s.val s.property (show dist s.val t.val < ε from hs)
  constructor
  · intro p hp
    have ht := congrArg Subtype.val hp
    obtain ⟨x,hx⟩ := l _ ht
    obtain ⟨w,hw,he,_,hc⟩ := k x
    have ew : w = p.val.1 := (emb T).injective (by
      unfold loc
      rw [he,hx,hw,show T.height p.val.1 = s.val from ht])
    subst w
    obtain ⟨v,hv⟩ := (carried hc).2 ⟨_,p.property⟩
    refine ⟨⟨(x,v.val),v.property⟩,Prod.ext ?_ hv.symm⟩
    change joinTime (_,_) = loc T _
    rw [loc,hx,hw]
  · intro u
    obtain ⟨w,hw,he,_,hc⟩ := k u.val.1
    obtain ⟨v,hv,_⟩ := hc.2.1 ⟨_,u.property⟩
    refine ⟨⟨(w,v.val),v.property⟩,Prod.ext ?_ hv⟩
    change loc T w = joinTime (_,_)
    rw [loc,he,hw]

lemma local_end (w : T.W) (ha : Collar T A (time T w).val) :
    Local (slab T) (zero T w) ∧
    ∀ᶠ p in 𝓝 (zero T w), (slab T p).1 = time T p.val.1 := by
  obtain ⟨_,_,_,hd,_,_,_⟩ := id ha
  have b := band ha hd
  have ct : Continuous (time T) := by
    have eq : time T = fun y => (toSlab (loc T y)).1 :=
      funext fun y => (congrArg Prod.fst (slab_join (T.space y) (time T y))).symm
    rw [eq]
    exact (toSlab_cont.comp (emb T).continuous).fst
  have e := graphA_emb (A := A) hd
  obtain ⟨u,hu⟩ := b.self_of_nhds.1 (zero T w) rfl
  let : Nonempty (N T) := ⟨zero T w⟩
  let : Nonempty (I × Normal A) := ⟨(time T w,u)⟩
  let g := invFun (graphA A hd) ∘ graphN T
  have near : ∀ᶠ p in 𝓝 (zero T w), (g p).1 = time T p.val.1 ∧
      graphA A hd (g p) = graphN T p := by
    filter_upwards [(ct.comp (continuous_fst.comp continuous_subtype_val)).continuousAt.eventually b]
      with p hp
    obtain ⟨v,hv⟩ := hp.1 p rfl
    rw [show g p = (time T p.val.1,v) by
      unfold g
      rw [Function.comp_apply,← hv,Function.leftInverse_invFun e.injective _]
      rfl]
    exact ⟨rfl,hv⟩
  have h0 : g (zero T w) = (time T w,StructuredZeroCore.center A u.val.1) := by
    apply e.injective
    rw [near.self_of_nhds.2,← hu]
    exact Prod.ext rfl ((congrArg Prod.snd hu).trans (show (0 : V (T.d+1)) = lift hd 0 by
      ext i; cases i using Fin.lastCases <;> simp [lift,resize]))
  have lg : Local g (zero T w) := by
    have m : IsEmbedding (graphN T) :=
      ((emb T).prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal
    apply local_lift m e (near.mono fun p h => ⟨_,h.2⟩)
    change ∀ᶠ z in 𝓝 (g (zero T w)), graphA A hd z ∈ range (graphN T)
    rw [h0]
    filter_upwards [continuous_fst.continuousAt.eventually b] with z hz using hz.2 z.2
  let f := Prod.map (id : I → I) (resize hd ∘ StructuredZeroCore.offset A)
  have l : Local f (g (zero T w)) := by
    rw [h0]
    have a := homeo_local (resizeH hd) (StructuredZeroCore.offset A (StructuredZeroCore.center A u.val.1))
    rw [resizeH_val] at a
    exact (homeo_local (Homeomorph.refl I) _).prod (a.comp (StructuredZeroCore.offset_local A _))
  have eq : slab T =ᶠ[𝓝 (zero T w)] f ∘ g := by
    filter_upwards [near] with p hp
    change toSlab (loc T p.val.1 + p.val.2) =
      ((g p).1,resize hd (A.emb (g p).2.val.1 + (g p).2.val.2))
    obtain ⟨h,k⟩ := Prod.mk.inj hp.2
    rw [← h,← k,add_lift,slab_join]
  exact ⟨(l.comp lg).congr eq,(eq.and near).mono fun p h =>
    (congrArg Prod.fst h.1).trans h.2.1⟩

open SmoothManifolds.EuclideanTubular.NormalFrames

/-- Use smooth normal frames only as local coordinates. The collapse
itself will use the given continuous bundle map. -/
lemma interior_add (w : T.W) (hw : T.W.model.IsInteriorPoint w) :
    Local (add T) (zero T w) := by
  let e := extChartAt T.W.model w
  let f := loc T ∘ e.symm
  let D := fderiv ℝ f
  have ht : e w ∈ interior e.target := ModelWithCorners.isInteriorPoint_iff.mp hw
  obtain ⟨hf,hi,hr⟩ := normal_chart (f := loc T) T.embedded w hw
  obtain ⟨U,o,_,m,B,L,cb,cl,h⟩ := exists_local_normal_frames isOpen_interior D
    (hf.fderiv_of_isOpen isOpen_interior (by simp)) _ ht hi
  have ce : ContinuousAt e w := (contMDiffAt_extChartAt (n := 1)).continuousAt
  have ev : ∀ᶠ y in 𝓝 w, e y ∈ U ∧ y ∈ e.source ∧
      LinearMap.range (B (e y)).toLinearMap = (T.data y).normal := by
    filter_upwards [hr,ce.eventually (o.eventually_mem m),
      show e.source ∈ 𝓝 w from extChartAt_source_mem_nhds w] with y hy a b
    refine ⟨a,b,?_⟩
    rw [(h _ a).1,show LinearMap.range (D (e y)).toLinearMap = _ from hy]
    apply SetLike.ext
    intro v
    rw [T.normal y]
    exact ⟨fun k u => k _ ⟨u,rfl⟩,fun k _ ⟨u,he⟩ => he ▸ k u⟩
  let F (p : N T) := (e p.val.1,L (e p.val.1) p.val.2)
  let J (z : V T.W.dim × V (T.d+1-T.W.dim)) := (e.symm z.1,B z.1 z.2)
  have near : ∀ᶠ p in 𝓝 (zero T w), ContinuousAt F p ∧ J (F p) = p.val := by
    filter_upwards [(continuous_fst.comp continuous_subtype_val).continuousAt.eventually ev]
      with p hp
    have u := ((continuousOn_extChartAt w).continuousAt
      ((isOpen_extChartAt_source _).mem_nhds hp.2.1)).comp
        (continuous_fst.comp continuous_subtype_val).continuousAt
    refine ⟨u.prodMk_nhds (((cl.continuousOn.continuousAt (o.mem_nhds hp.1)).comp
      (f := fun z : N T => e z.val.1) u).clm_apply (continuous_snd.comp continuous_subtype_val).continuousAt),
      Prod.ext (e.left_inv hp.2.1) ((h _ hp.1).2.2 _ ?_)⟩
    rw [← (h _ hp.1).1,hp.2.2]
    exact p.property
  have cs : ContinuousAt e.symm (e w) :=
    (contMDiffWithinAt_extChartAt_symm_target_self w (n := 1)).continuousWithinAt.continuousAt
      (mem_interior_iff_mem_nhds.mp ht)
  have ts : Tendsto e.symm (𝓝 (e w)) (𝓝 w) := by
    simpa only [ContinuousAt,e.left_inv (mem_extChartAt_source w)] using cs
  let : Nonempty (N T) := ⟨zero T w⟩
  let R := invFun (Subtype.val : N T → _) ∘ J
  have back : ∀ᶠ z in 𝓝 (F (zero T w)), ContinuousAt J z ∧
      (R z).val = J z ∧ F (R z) = z := by
    have aux : ∀ᶠ y in 𝓝 (e w), y ∈ interior e.target ∧ y ∈ U ∧
        LinearMap.range (B y).toLinearMap = (T.data (e.symm y)).normal := by
      filter_upwards [ts.eventually ev,isOpen_interior.eventually_mem ht] with y a b
      rw [e.right_inv (interior_subset b)] at a
      exact ⟨b,a.1,a.2.2⟩
    filter_upwards [continuous_fst.continuousAt.eventually aux] with z hz
    have a : (R z).val = J z := by
      apply Function.invFun_eq
      refine ⟨⟨J z,?_⟩,rfl⟩
      change B z.1 z.2 ∈ (T.data (e.symm z.1)).normal
      rw [← hz.2.2]
      exact ⟨_,rfl⟩
    refine ⟨?_,a,?_⟩
    · exact (((continuousOn_extChartAt_symm w).continuousAt
        (mem_interior_iff_mem_nhds.mp hz.1)).comp continuous_fst.continuousAt).prodMk_nhds
        (((cb.continuousOn.continuousAt (o.mem_nhds hz.2.1)).comp
          continuous_fst.continuousAt).clm_apply continuous_snd.continuousAt)
    · simp only [F,a,J,e.right_inv (interior_subset hz.1),(h _ hz.2.1).2.1]
  have l : Local F (zero T w) := by
    apply FramedCollapse.local_inverse_pair (g := R)
    · filter_upwards [near] with p hp
      exact ⟨hp.1,(congrArg (invFun (Subtype.val : N T → _)) hp.2).trans
        (Function.leftInverse_invFun Subtype.val_injective p)⟩
    · filter_upwards [eventually_eventually_nhds.mpr back] with z hz
      exact ⟨IsInducing.subtypeVal.continuousAt_iff.mpr
        (hz.self_of_nhds.1.congr (hz.mono fun _ k => k.2.1.symm)),hz.self_of_nhds.2.2⟩
  have a := local_smooth_add (g := f) (B := B)
    (hf.contDiffAt (isOpen_interior.mem_nhds ht)) (cb.contDiffAt (o.mem_nhds m))
    hi (Function.LeftInverse.injective (h _ m).2.1) (h _ m).1
  apply Local.congr (Local.comp (by simpa only [F,zero,map_zero] using a) l)
  exact near.mono fun p hp => congrArg (fun z => loc T z.1 + z.2) hp.2.symm

def Keeps (T : Trace G n K) (p : N T) :=
  ∀ t : I, (t = 0 ∨ t = 1) → (slab T p).1 = t → time T p.val.1 = t

lemma around (ha : Collar T A 0) (hb : Collar T B 1) (w : T.W) :
    Local (slab T) (zero T w) ∧ ∀ᶠ p in 𝓝 (zero T w), Keeps T p := by
  by_cases h : T.height w = 0 ∨ T.height w = 1
  · obtain ⟨C,hc⟩ : ∃ C : Cycle G n K, Collar T C (time T w).val := by
      change ∃ C : Cycle G n K, Collar T C (T.height w)
      rcases h with h|h
      · rw [h]; exact ⟨A,ha⟩
      · rw [h]; exact ⟨B,hb⟩
    obtain ⟨l,m⟩ := local_end w hc
    exact ⟨l,m.mono fun _ e _ _ k => e.symm.trans k⟩
  have hi : T.W.model.IsInteriorPoint w := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun hw => h ((T.boundary w).mp hw)
  obtain ⟨a,b⟩ := not_or.mp h
  have ht : T.height w ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne (T.interval w).1 (Ne.symm a),lt_of_le_of_ne (T.interval w).2 b⟩
  constructor
  · apply Local.comp (f := add T) _ (interior_add w hi)
    apply local_slab
    simpa only [add,zero,add_zero,loc,DeformationTrace.tailJoin] using ht
  · have m : ((slab T (zero T w)).1).val ∈ Ioo (0:ℝ) 1 := by rw [core]; exact ht
    filter_upwards [(cont T).fst.subtype_val.continuousAt.eventually
      (isOpen_Ioo.eventually_mem m)] with p hp
    rintro t (rfl|rfl) e
    · exact ((ne_of_gt hp.1) (congrArg Subtype.val e)).elim
    · exact ((ne_of_lt hp.2) (congrArg Subtype.val e)).elim

open private continuousSquaredLength from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle

def factor (c : ℝ) (p : N T) := 1 + c * squaredLength p.val.2
def scale (c : ℝ) (p : N T) : N T :=
  ⟨(p.val.1,(Real.sqrt (factor c p))⁻¹ • p.val.2),Submodule.smul_mem _ _ p.property⟩

variable {c : ℝ}
lemma positive (hc : 0 < c) (p : N T) : 0 < factor c p :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc.le (squaredLength_nonneg _))

lemma reverse_scale (p : N T) (h : 0 < factor c p) :
    0 < factor (-c) (scale c p) ∧ scale (-c) (scale c p) = p := by
  have eq : factor (-c) (scale c p) = (factor c p)⁻¹ := by
    change 1 + -c * squaredLength ((Real.sqrt (factor c p))⁻¹ • p.val.2) = _
    rw [squaredLength_smul,inv_pow,Real.sq_sqrt h.le]
    field_simp
    unfold factor
    ring
  refine ⟨eq.symm ▸ inv_pos.mpr h,Subtype.ext (Prod.ext rfl ?_)⟩
  change (Real.sqrt (factor (-c) (scale c p)))⁻¹ •
    ((Real.sqrt (factor c p))⁻¹ • p.val.2) = _
  rw [eq,Real.sqrt_inv,inv_inv,smul_inv_smul₀ (Real.sqrt_pos.mpr h).ne']

lemma scale_open (T : Trace G n K) (hc : 0 < c) :
    IsOpenEmbedding (scale (T := T) c) := by
  have cf (b : ℝ) : Continuous (factor (T := T) b) :=
    continuous_const.add (continuous_const.mul
      (continuousSquaredLength.comp (continuous_snd.comp continuous_subtype_val)))
  have cs (b : ℝ) (p : N T) (h : 0 < factor b p) : ContinuousAt (scale b) p :=
    IsInducing.subtypeVal.continuousAt_iff.mpr
      ((continuous_fst.comp continuous_subtype_val).continuousAt.prodMk_nhds
        (((cf b).sqrt.continuousAt.inv₀ (Real.sqrt_pos.mpr h).ne').smul
        (continuous_snd.comp continuous_subtype_val).continuousAt))
  let e : OpenPartialHomeomorph (N T) (N T) :=
    { toFun := scale c
      invFun := scale (-c)
      source := univ
      target := {p | 0 < factor (-c) p}
      map_source' := fun p _ => (reverse_scale p (positive hc p)).1
      map_target' := fun _ _ => trivial
      left_inv' := fun p _ => (reverse_scale p (positive hc p)).2
      right_inv' := fun p h => by simpa only [neg_neg] using
        (reverse_scale p (show 0 < factor (-c) p from h)).2
      open_source := isOpen_univ
      open_target := isOpen_lt continuous_const (cf _)
      continuousOn_toFun := fun p _ => (cs _ p (positive hc p)).continuousWithinAt
      continuousOn_invFun := fun p h => (cs _ p h).continuousWithinAt }
  exact e.isOpenEmbedding rfl

lemma uniform {P : N T → Prop} (h : ∀ w, ∀ᶠ p in 𝓝 (zero T w), P p) :
    ∀ᶠ c : ℝ in atTop, ∀ p : N T, P (scale c p) := by
  let := T.compact
  have small : ∀ w : T.W, ∀ᶠ z in 𝓝 (w,(0 : V (T.d+1))),
      ∀ hz : z.2 ∈ (T.data z.1).normal, P ⟨z,hz⟩ := by
    intro w
    have a := h w
    rw [nhds_subtype_eq_comap] at a
    obtain ⟨s,hs,he⟩ := a
    exact mem_of_superset hs (fun z hz hm => he (show (⟨z,hm⟩ : N T) ∈ Subtype.val ⁻¹' s from hz))
  obtain ⟨b,hb,k⟩ := FramedCollapse.uniform_small small
  filter_upwards [eventually_gt_atTop ((b^2)⁻¹)] with c hc p
  have cp := (inv_pos.mpr (pow_pos hb 2)).trans hc
  have a := (reverse_scale p (positive cp p)).1
  rw [factor,neg_mul] at a
  have l : squaredLength (scale c p).val.2 < b^2 := by
    refine lt_of_lt_of_le ?_ (inv_le_of_inv_le₀ (pow_pos hb 2) hc.le)
    rw [← one_div,lt_div_iff₀ cp,mul_comm]
    linarith
  apply k _ _ _ (scale c p).property
  apply (pi_norm_lt_iff hb).mpr
  intro i
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs,Real.sqrt_lt' hb]
  exact lt_of_le_of_lt (Finset.single_le_sum (f := fun j => ((scale c p).val.2 j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) l

def tubeT (T : Trace G n K) (c : ℝ) := slab T ∘ scale c

/-- Compactness gives a common radius for injectivity, openness, and
control of which fibers can meet each end. -/
lemma tube_open (ha : Collar T A 0) (hb : Collar T B 1) :
    ∀ᶠ c : ℝ in atTop, IsOpenEmbedding (tubeT T c) ∧ ∀ p : N T, Keeps T (scale c p) := by
  let := T.compact
  let S := range (zero T)
  have ck : IsCompact S := isCompact_range (show Continuous (zero T) from
    (continuous_id.prodMk continuous_const).subtype_mk _)
  let R := {p : N T × N T | slab T p.1 = slab T p.2 → p.1 = p.2}
  have sub : S ×ˢ S ⊆ interior R := by
    rintro ⟨_,_⟩ ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
    apply mem_interior_iff_mem_nhds.mpr
    by_cases he : x = y
    · subst y
      obtain ⟨U,o,m,i,_⟩ := (around ha hb x).1.near
      exact mem_of_superset ((o.prod o).mem_nhds ⟨m,m⟩) (fun _ hz => i hz.1 hz.2)
    · have ne : slab T (zero T x) ≠ slab T (zero T y) := by
        rw [core,core]
        exact fun h => he ((emb T).injective (congrArg FramedCollapse.fromSlab h))
      exact mem_of_superset ((isOpen_ne_fun ((cont T).comp continuous_fst)
        ((cont T).comp continuous_snd)).mem_nhds ne) fun _ hn e => (hn e).elim
  obtain ⟨U,W,ou,ow,su,sw,j⟩ := generalized_tube_lemma ck ck isOpen_interior sub
  have h := uniform (T := T) (P := fun z => z ∈ U ∧ z ∈ W ∧ Keeps T z ∧
      map (slab T) (𝓝 z) = 𝓝 (slab T z)) (by
    intro x
    have m : zero T x ∈ S := mem_range_self x
    obtain ⟨l,k⟩ := around ha hb x
    obtain ⟨V,o,v,_,op⟩ := l.near
    filter_upwards [ou.eventually_mem (su m),ow.eventually_mem (sw m),k,o.eventually_mem v]
      with z a b d e using ⟨a,b,d,op _ e⟩)
  filter_upwards [h,eventually_gt_atTop 0] with c u hc
  have e := scale_open T hc
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap ((cont T).comp e.continuous)
    ?_ (IsOpenMap.of_nhds_le ?_),fun p => (u p).2.2.1⟩
  · intro a b he
    have m : (scale c a,scale c b) ∈ R := interior_subset (j ⟨(u a).1,(u b).2.1⟩)
    exact e.injective (m he)
  · intro p
    rw [tubeT,← map_map,e.map_nhds_eq]
    exact (u p).2.2.2.ge

lemma scale_lift {e : ℕ} (hd : d = e) (v : V d) (c : ℝ) :
    (Real.sqrt (1+c*squaredLength (lift hd v)))⁻¹ • lift hd v =
    lift hd ((Real.sqrt (1+c*squaredLength v))⁻¹ • v) := by
  subst e
  have h : squaredLength (lift (rfl : d = d) v) = squaredLength v := by
    simp [squaredLength,Fin.sum_univ_castSucc,lift,resize]
  rw [h]
  exact (TraceGlue.liftVec _).map_smul _ _ |>.symm

lemma tube_match {hd : A.d = T.d} {t : I} {u : Normal A} {p : N T}
    (h : graphA A hd (t,u) = graphN T p) (c : ℝ) :
    tubeT T c p = (t,resize hd (tube A c u)) := by
  obtain ⟨e,m⟩ := Prod.mk.inj h
  change toSlab (loc T p.val.1 +
    (Real.sqrt (1+c*squaredLength p.val.2))⁻¹ • p.val.2) = _
  rw [← e,← m,scale_lift,add_lift,slab_join]
  rfl

def incl (T : Trace G n K) (c : ℝ) (p : N T) : I × OnePoint (V T.d) :=
  ((tubeT T c p).1,↑(tubeT T c p).2)

lemma incl_open (ho : IsOpenEmbedding (tubeT T c)) : IsOpenEmbedding (incl T c) :=
  (IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe).comp ho

def Coord (T : Trace G n K) (F : C(OnePoint (N T),Target G T.r T.q K)) :=
  F ∞ = (Target G T.r T.q K).point ∧
  ∀ p : N T, Reads (F ↑p) (T.data p.val.1).plane (vector T.data p) (T.label p.val.1)

variable [CompactSpace K] [T2Space K]

lemma coordinates (hg : G ≠ .framed) (hr : 0 < T.r) : ∃ F, Coord T F := by
  let := T.compact
  have proper : IsProperMap (vector T.data) :=
    vector_proper (fun {_ _} F => FramedCollapse.leftOp F)
      (fun {_ _ _} hi => FramedCollapse.leftOp_left hi)
      (by intro D inst i j F cf hi; exact FramedCollapse.leftOp_cont cf hi) T.regular
  have ha : Admissible G T.r T.q := ⟨hg,T.fits,T.unitaryStage⟩
  have cp : Continuous (fun p : N T => p.val.1) := continuous_fst.comp continuous_subtype_val
  obtain ⟨f,hf⟩ := family_reads (DeformationTrace.family_comp T.regular cp) ha hr
    (T.label.comp ⟨_,cp⟩) ⟨_,proper.continuous⟩
    (fun p => ((T.data p.val.1).iso ⟨_,p.property⟩).property)
  obtain ⟨D⟩ := StructuredZeroCore.fiber_target ha K
  let := D.haus
  obtain ⟨F,b,m⟩ := extend_at_pole D.e D.v D.proper.continuous _ D.point f f.continuous
    (vector T.data) proper (by
      intro p
      obtain ⟨y,hy,eq,_⟩ := D.read (hf p)
      exact ⟨y,hy,eq⟩)
  exact ⟨F,b,fun p => by rw [m]; exact hf p⟩

omit [CompactSpace K] [T2Space K] in
lemma slice {t : I} (ht : t = 0 ∨ t = 1) (ha : Collar T A t.val)
    (hc : 0 < c) (ho : IsOpenEmbedding (tubeT T c))
    (keep : ∀ p : N T, Keeps T (scale c p)) (ea : IsOpenEmbedding (tube A c))
    {F} (hf : Coord T F) (f : Map G T.r T.q T.d K)
    (eq : ∀ y, f.f y = F (CollapseSpec.inverse (incl T c) (t,y))) : Collapse A f := by
  obtain ⟨_,hε,_,hd,hq,hr,h⟩ := id ha
  refine ⟨hd,hr,hq,c,hc,ea,?_,?_⟩
  · intro u
    obtain ⟨w,hw,he,hl,k⟩ := (h t.val t.property (by simpa using hε)).2 u.val.1
    obtain ⟨v,hv,hiso⟩ := k.2.1 ⟨_,u.property⟩
    let p : N T := ⟨(w,v.val),v.property⟩
    have m : graphA A hd (t,u) = graphN T p := by
      refine Prod.ext ?_ hv.symm
      change joinTime (_,_) = loc T w
      rw [loc,hw,he]
    have i : incl T c p = (t,↑(resize hd (tube A c u))) := by
      rw [incl,tube_match m]
    refine ⟨_,(carried k).1,?_⟩
    rw [eq]
    have j := (Collapse.finite_iff (incl_open ho).injective _ p).mpr i
    rw [j,← hiso,← hl]
    exact hf.2 p
  · intro x hx
    rw [eq,Collapse.outside,hf.1]
    rintro ⟨p,hp⟩
    have he : (tubeT T c p).1 = t := congrArg Prod.fst hp
    have u : time T p.val.1 = t := keep p t ht he
    obtain ⟨a,ma⟩ := (band ha hd).self_of_nhds.1 p u
    refine hx ⟨a,?_⟩
    have y : (tubeT T c p).2 = x := OnePoint.coe_eq_coe.mp (congrArg Prod.snd hp)
    rw [tube_match ma] at y
    exact y

lemma independent (hg : G ≠ .framed) {f g : Map G r q d K}
    (hf : Collapse A f) (hg' : Collapse A g) : f.f.HomotopicRel g.f {∞} := by
  obtain ⟨hd,hr,hq,_⟩ := id hf
  subst d r q
  exact Result44.TubePath.independent hg hf hg'

/-- Collapse in the slab first, then vary the two end tube radii independently. -/
lemma common (hg : G ≠ .framed) (hr : 0 < T.r) (ha : Collar T A 0) (hb : Collar T B 1)
    {f g : Map G T.r T.q T.d K} (hf : Collapse A f) (hk : Collapse B g) :
    f.f.HomotopicRel g.f {∞} := by
  obtain ⟨F,hF⟩ := coordinates hg hr
  have eo (C : Cycle G n K) := StructuredZeroCore.tube_open C (P := fun _ => True)
    (fun _ => Eventually.of_forall fun _ => trivial)
  obtain ⟨c,⟨ho,keep⟩,⟨hc,ea,_⟩,_,eb,_⟩ := ((tube_open ha hb).and ((eo A).and (eo B))).exists
  let H := F ∘ CollapseSpec.inverse (incl T c)
  have ch : Continuous H := F.continuous.comp (Collapse.inverse_continuous (incl_open ho))
  have base (t : I) : H (t,∞) = (Target G T.r T.q K).point := by
    unfold H
    rw [Function.comp_apply,Collapse.outside,hF.1]
    exact fun ⟨p,hp⟩ => OnePoint.coe_ne_infty _ (congrArg Prod.snd hp)
  let a (t : I) : Map G T.r T.q T.d K :=
    ⟨⟨fun x => H (t,x),ch.comp (continuous_const.prodMk continuous_id)⟩,base t⟩
  have l := slice (t := 0) (.inl rfl) ha hc ho keep ea hF (a 0) (fun _ => rfl)
  have m := slice (t := 1) (.inr rfl) hb hc ho keep eb hF (a 1) (fun _ => rfl)
  refine (independent hg hf l).trans (ContinuousMap.HomotopicRel.trans ?_ (independent hg m hk))
  refine ⟨{ toFun := H
            continuous_toFun := ch
            map_zero_left := fun _ => rfl
            map_one_left := fun _ => rfl
            prop' := ?_ }⟩
  rintro t _ rfl
  exact (base t).trans (base 0).symm

theorem trace {G : StructureGroup} {n : ℕ} {K : TopCat.{0}} [CompactSpace K] [T2Space K]
    {T : Trace G n K} {A B : Cycle G n K} (hg : G ≠ .framed) (hr : 0 < T.r)
    (ha : Collar T A 0) (hb : Collar T B 1)
    {r q d : ℕ} {f g : Map G r q d K} (hf : Collapse A f) (hk : Collapse B g) :
    f.f.HomotopicRel g.f {∞} := by
  obtain ⟨_,_,_,hd,hq,hR,_⟩ := id ha
  obtain ⟨ed,er,eq⟩ : A.d = d ∧ A.r = r ∧ A.q = q := by
    obtain ⟨a,b,c,_⟩ := hf
    exact ⟨a,b,c⟩
  have D := ed.symm.trans hd
  have Q := eq.symm.trans hq
  have R := er.symm.trans hR
  clear ed er eq
  subst d r q
  exact common hg hr ha hb hf hk

theorem deformation {G : StructureGroup} {n : ℕ} {K : TopCat.{0}} [CompactSpace K] [T2Space K]
    {A B : Cycle G n K} (hg : G ≠ .framed) (hr : 0 < A.r) (D : Deformation A B)
    {r q d : ℕ} {f g : Map G r q d K} (hf : Collapse A f) (hk : Collapse B g) :
    f.f.HomotopicRel g.f {∞} := by
  obtain ⟨T,ha,hb,_⟩ := DeformationTrace.realize D
  obtain ⟨_,_,_,_,_,h,_⟩ := id ha
  exact trace hg (h ▸ hr) ha hb hf hk

end IndexGeometry.TOP05.PTTrace
