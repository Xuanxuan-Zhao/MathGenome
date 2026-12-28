import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SSeamRibbon
noncomputable section
namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
open HandleData SurgeryData SmoothManifolds Domain Set Filter Topology
open CancelData (Point Width H P Y)
open FramedFilling Radial
open scoped ContDiff
universe u
set_option maxHeartbeats 800000

namespace Repair




open RimCoordinates FirstChart StepCompare.RimAlignment
variable {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
  {C : Cobordism A L} {D : Cobordism A M}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q}
  {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}
  {B : PlaneChart p} {w : B.WidthChoice} {r : ℝ}




open Surgery.TraceCharts Surgery.TraceCharts.Prepared

namespace Far
variable {G : UnionSpace w.transition} {c : Collared C} {e : Width}


open Edge
def high (p : Prepared S.endMap N) (v : Handle k (q+1)) := (handlePoint S p v).2.1

lemma h_cont (p : Prepared S.endMap N) : Continuous (high p) := by
  change Continuous (fun v : Handle k (q+1) => (3 + (p.axes.split v.2.val).1)*(1-‖v.1.val‖^2))
  fun_prop

lemma above (x : Point k q) (h₁ : e.val < x.2.1) :
    0 ≤ H p.r e x ↔ 0 ≤ P x := by
  have f := (p.r e.val e.property).choose_spec.2.2.2.2 (-x.2.1) (P x)
  rcases le_or_gt 0 (P x) with h|h
  · exact iff_of_true (h.trans ((le_max_right _ _).trans f.1)) h
  rw [iff_false_intro h.not_ge,iff_false]
  intro hn
  let φ := (p.r e.val e.property).choose
  have he₀ : φ (-e.val) = e.val := by
    have eq : |-e.val| = e.val := by rw [abs_neg,abs_of_pos e.property]
    exact (((p.r e.val e.property).choose_spec.2.2.1 _).2.2.2 eq.ge).trans eq
  rcases le_total e.val |-x.2.1 - P x| with hh|hh
  · have hf : 0 ≤ max (-x.2.1) (P x) := (f.2.2.1 hh) ▸ hn
    exact (max_lt (by linarith [e.property]) h).not_ge hf
  have ht : dist (φ (-x.2.1-P x)) (φ (-e.val)) ≤ (↑(1 : NNReal) : ℝ) * dist (-x.2.1-P x) (-e.val) :=
    (p.r e.val e.property).choose_spec.2.1.dist_le_mul _ _
  rw [he₀,Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,abs_of_nonneg
    (show 0 ≤ -x.2.1-P x - -e.val by linarith [(abs_le.mp hh).1])] at ht
  change 0 ≤ (-x.2.1 + P x + φ (-x.2.1-P x))/2 at hn
  linarith [(abs_le.mp ht).2]

lemma edge_free (G : UnionSpace w.transition) (v : Handle k (q+1))
    (hv : e.val < high p v) :
    handleIn S p G v ∈ frontier (region G e) ↔ v ∈ freeFace k (q+1) := by
  let y : w.main := ⟨handlePoint S p v,w.patchMain ⟨(handle_mem S p v).1,
    .inl ((neg_nonpos.mpr p.w.property.le).trans (handle_mem S p v).2)⟩⟩
  change G.chart y ∈ frontier (region G e) ↔ ‖v.2.val‖ = 1
  have hv : e.val < y.val.2.1 := hv
  have hm := (above (p:=p) y.val hv).mpr (handle_mem S p v).2
  rw [mem_frontier_iff_notMem_interior ((region_chart G e _).mpr hm)]
  have hp : P y.val = 1-‖v.2.val‖^2 :=
    ((handleChart p.axes).1 (v.1.val,v.2.val) v.2.property).2.2.1
  constructor
  · intro hi
    by_contra hn
    have ht : 0 < P y.val := by rw [hp]; nlinarith [show ‖v.2.val‖ ≤ 1 from v.2.property,norm_nonneg v.2.val,lt_of_le_of_ne (show ‖v.2.val‖ ≤ 1 from v.2.property) hn]
    let U := {x : w.main | 0 < P x.val}
    have ho : IsOpen U := isOpen_lt continuous_const (smoothP.continuous.comp continuous_subtype_val)
    apply hi
    refine mem_interior.mpr ⟨_,?_,G.chartOpen.isOpenMap U ho,y,ht,rfl⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (region_chart G e x).mpr ((le_of_lt hx).trans
      ((le_max_right _ _).trans ((p.r e.val e.property).choose_spec.2.2.2.2 _ _).1))
  intro he hi
  have pp : (Y y.val-3)^2 + ‖y.val.2.2‖^2 = 1 := by
    unfold P at hp
    rw [he] at hp
    linarith
  let f (t : ℝ) : Point k q := (y.val.1,y.val.2.1 + t*(Y y.val-3),(1+t) • y.val.2.2)
  have ef : f 0 = y.val := by simp [f]
  have fc : Continuous f := by unfold f; fun_prop
  have ht : Tendsto f (𝓝 0) (𝓝 y.val) := ef ▸ fc.tendsto 0
  have ha : {x : w.main | G.chart x ∈ region G e} ∈ 𝓝 y :=
    G.chartOpen.continuous.continuousAt (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨V,hV,o,hm⟩ := mem_nhds_iff.mp ha
  have hy : V.image Subtype.val ∈ 𝓝 y.val :=
    w.mainOpen.isOpenMap_subtype_val _ o |>.mem_nhds ⟨y,hm,rfl⟩
  have hu : ∀ᶠ t in 𝓝 (0:ℝ), e.val < (f t).2.1 := ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp ht).eventually (Ioi_mem_nhds hv)
  obtain ⟨t,⟨h1,⟨b,hb,eh⟩⟩,h3⟩ := ((hu.and (ht.eventually hy)).filter_mono
    (nhdsWithin_le_nhds (s:=Ioi 0))).and self_mem_nhdsWithin |>.exists
  have hn := (region_chart G e b).mp (hV hb)
  rw [eh] at hn
  have hp := (above (p:=p) _ h1).mp hn
  have hf : Y (f t)-3 = (1+t)*(Y y.val-3) := by simp only [f,Y];ring
  change 0 < t at h3
  unfold P at hp
  rw [hf,mul_pow,show (f t).2.2 = (1+t) • y.val.2.2 from rfl,
    norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1+t),mul_pow,← sub_add_eq_sub_sub,
    ← mul_add,pp] at hp
  nlinarith







lemma h_in (G : UnionSpace w.transition) (v : Handle k (q+1)) :
    height G (handleIn S p G v) = high p v := height_chart G _

lemma in_region (G : UnionSpace w.transition) (e : Width) (v : Handle k (q+1)) :
    handleIn S p G v ∈ region G e := by
  obtain ⟨_,_,_,hf⟩ := (roundChart (k := k) (q := q) p.r e).2
  exact (region_chart G e _).mpr ((hf _).2.1 (.inr (handle_mem S p v)))

lemma all_right (R : Relative S p G c e) (h : Room w r) (ok : Ready R r h)
    (v : Handle k (q+1)) :
    matchesAt (handlePlots k (q+1)) (charts D.W.smooth) (R.put ∘ handleIn S p G) v := by
  by_cases hm : handleIn S p G v ∈ range (Subtype.val ∘ modelTube (e:=e) G h)
  · let f : Handle k (q+1) → region G e := fun y => ⟨_,in_region G e y⟩
    have hn : f v ∈ range (modelTube (e:=e) G h) := by
      obtain ⟨t,ht⟩ := hm
      exact ⟨t,Subtype.ext ht⟩
    have he₁ : ∀ᶠ y in 𝓝 (f v), y.val ∈ range (Subtype.val ∘ modelTube (e:=e) G h) := by
      filter_upwards [modelTube_open G h |>.isOpen_range.eventually_mem hn] with y hy
      obtain ⟨t,rfl⟩ := hy
      exact ⟨t,rfl⟩
    have he₂ := transfer_match R he₁ (fun t _ n s f u hu =>
      (modelTube_test G h t n s f u hu).symm.trans (ok.rim t n s f u hu))
    intro n s t z hz
    exact (handle_plots s t z G).symm.trans (he₂ n s (f ∘ t) z (congrArg f hz))
  exact ok.right v hm

lemma free_trace (R : Relative S p G c e)
    (hi : S.glue.old ∘ C.incoming.map = D.incoming.map)
    (h : Room w r) (ok : Ready R r h)
    {U : Type} [TopologicalSpace U] {Λ : Plots U} (f : U → Handle k (q+1))
    (emb : IsEmbedding f)
    (smooth : ∀ x, matchesAt Λ (handlePlots k (q+1)) f x)
    (hh : ∀ x, e.val < high p (f x))
    (op : ∃ O : Set (Handle k (q+1)), IsOpen O ∧ range f = O ∩ freeFace k (q+1)) :
    ∃ j : U → M.X, openProduct Λ (charts M.smooth) j ∧
      ∀ x, D.outgoing.map (j x) = R.put (handleIn S p G (f x)) := by
  let i : U → region G e := fun y => ⟨_,in_region G e (f y)⟩
  have hi' : IsEmbedding i := IsEmbedding.subtypeVal.of_comp_iff.mp
    ((handle_closed S p G).isEmbedding.comp emb)
  obtain ⟨O,o,ofr⟩ := op
  have hx (x : U) : f x ∈ O ∩ freeFace k (q+1) := ofr ▸ mem_range_self x
  refine trace_chart R hi i hi' (fun x => (edge_free G _ (hh x)).mpr (hx x).2) ?_ ?_
  · obtain ⟨W,wop,hW⟩ := (handle_closed S p G).isEmbedding.isInducing.isOpen_iff.mp o
    refine ⟨{z | e.val < height G z.val} ∩ Subtype.val ⁻¹' W,
      (isOpen_lt continuous_const ((height_continuous S p G).comp continuous_subtype_val)).inter
        (wop.preimage continuous_subtype_val),fun z => ?_⟩
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨⟨show e.val < height G (handleIn S p G (f x)) by rw [h_in];exact hh x,show f x ∈ handleIn S p G ⁻¹' W from hW.symm ▸ (hx x).1⟩,
        (edge_free G _ (hh x)).mpr (hx x).2⟩
    rintro ⟨⟨ht,hw⟩,hz⟩
    change e.val < height G z.val at ht
    have hh' : z.val ∈ range (handleIn S p G) := by
      rcases z.property with hp|⟨x,hx,eq⟩
      · exact False.elim ((e.property.trans ht).not_ge hp)
      rw [← eq,height_chart] at ht
      obtain ⟨v,hv⟩ := (show x.val ∈ range (fun v : Handle k (q+1) =>
        block p.axes (v.1.val,v.2.val)) by
          rw [(handleChart p.axes).2.2]
          exact ⟨(e.property.trans ht).le,(above (p:=p) _ ht).mp hx⟩)
      exact ⟨v,(congrArg G.chart (Subtype.ext hv)).trans eq⟩
    obtain ⟨v,hv⟩ := hh'
    rw [← hv,h_in] at ht
    rw [← hv] at hz
    have hm : v ∈ O := by rw [← hW];exact show handleIn S p G v ∈ W from hv.symm ▸
      (show z.val ∈ W from hw)
    obtain ⟨x,rfl⟩ := (show v ∈ range f by rw [ofr];exact ⟨hm,(edge_free G _ ht).mp hz⟩)
    exact ⟨x,Subtype.ext hv⟩
  intro x n s t z hz
  exact (smooth x n s t z hz).trans (all_right R h ok (f x) n s (f ∘ t) z (congrArg f hz))



omit [NeZero k] [NeZero q] in
lemma free_emb : IsEmbedding (@free k (q+1)) := by
  let i : HandleData.Sphere (q+1) → Disk (q+1) := fun x => ⟨x.val,x.property.le⟩
  have hi : IsEmbedding i := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  exact (Homeomorph.prodComm _ _).isEmbedding.comp (hi.prodMap IsEmbedding.id)

omit [NeZero k] [NeZero q] in
lemma insert_trace (S : Step C.outgoing D.outgoing a)
    {U : Type} [TopologicalSpace U] {Λ : Plots U} (f : U → Handle k (q+1))
    (emb : IsEmbedding f)
    (smooth : ∀ x, matchesAt Λ (handlePlots k (q+1)) f x)
    (hw : ∀ x, f x ∉ range wall)
    (op : ∃ O : Set (Handle k (q+1)), IsOpen O ∧ range f = O ∩ freeFace k (q+1)) :
    ∃ b : U → Wall (q+1) k, (∀ x, free (b x) = f x) ∧
    openProduct Λ (charts M.smooth) (S.endMap.insert ∘ b) := by
  obtain ⟨O,o,ofr⟩ := op
  have hx (x : U) : f x ∈ O ∩ freeFace k (q+1) := ofr ▸ mem_range_self x
  let b : U → Wall (q+1) k := fun x => (⟨(f x).2.val,(hx x).2⟩,(f x).1)
  have eq : free ∘ b = f := rfl
  have be : IsEmbedding b := free_emb.of_comp_iff.mp emb
  have br : range b = free ⁻¹' O := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      exact (hx x).1
    intro h
    obtain ⟨x,hx'⟩ := (show free v ∈ range f by rw [ofr]; exact ⟨h,v.1.property⟩)
    exact ⟨x,free_emb.injective hx'⟩
  refine ⟨b,fun _ => rfl,⟨S.endMap.inserted.comp be,?_⟩,?_⟩
  · rw [S.endMap.quotientMap.isOpen_preimage.symm,isOpen_sum_iff]
    constructor
    · have he : (Sum.inl ⁻¹' (Sum.elim S.endMap.keep S.endMap.insert ⁻¹'
          range (S.endMap.insert ∘ b))) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro v ⟨x,hx'⟩
        obtain ⟨z,_,hz⟩ := (S.endMap.meet v (b x)).mp hx'.symm
        apply hw x
        rw [← eq,Function.comp_apply,hz]
        exact ⟨rim z,rfl⟩
      rw [he];exact isOpen_empty
    change IsOpen (S.endMap.insert ⁻¹' range (S.endMap.insert ∘ b))
    rw [range_comp,Set.preimage_image_eq _ S.endMap.inserted.injective,br]
    exact o.preimage free_emb.continuous
  intro x n s t z hz
  refine (smooth x n s t z hz).trans (Iff.trans ?_
    (S.endMap.insertSmooth (b x) n s (b ∘ t) z (congrArg b hz)))
  constructor <;> rintro ⟨V,ov,hm,j,hj,ej⟩ <;>
    exact ⟨V,ov,hm,Prod.swap ∘ j,hj.snd.prodMk hj.fst,ej.fun_comp Prod.swap⟩



abbrev Slice (S : Step C.outgoing D.outgoing a) (b : ℝ) :=
  Shift.Zone (Rim k (q+1)) (-S.glue.rounding.radius) (-b)

variable {b : ℝ}

def ray (hb : 0 < b) (x : Slice S b) : Quarter k (q+1) S.glue.rounding.radius :=
  (x.1,⟨(x.2.val,0),by
    have h₁ := x.2.property.1
    have h₂ := x.2.property.2
    have h₃ := S.glue.rounding.pos.trans S.glue.rounding.small
    exact ⟨⟨abs_lt.mpr ⟨h₁,by linarith⟩,by simpa using h₃⟩,by dsimp;linarith,le_rfl⟩⟩)

def arc (hb : 0 < b) (x : Slice S b) := S.glue.rounding.right (ray hb x)

omit [NeZero k] [NeZero q] in
lemma arc_emb (S : Step C.outgoing D.outgoing a) (hb : 0 < b) :
    IsEmbedding (arc (S:=S) hb) := by
  refine S.glue.rounding.rightProduct.1.isEmbedding.comp ?_
  let L : Quarter k (q+1) S.glue.rounding.radius → Rim k (q+1) × ℝ :=
    fun u => (u.1,u.2.val.1)
  have hl : Continuous L := continuous_fst.prodMk continuous_snd.subtype_val.fst
  have eq : L ∘ ray (S:=S) hb = Prod.map id Subtype.val := rfl
  refine IsEmbedding.of_comp ?_ hl (eq.symm ▸ (IsEmbedding.id.prodMap IsEmbedding.subtypeVal))
  exact continuous_fst.prodMk ((continuous_snd.subtype_val.prodMk continuous_const).subtype_mk _)

omit [NeZero k] [NeZero q] in
lemma arc_test (hb : 0 < b) (x : Slice S b) :
    matchesAt (Shift.labels (carrier k q) (-S.glue.rounding.radius) (-b))
      (handlePlots k (q+1)) (arc hb) x := by
  intro n U f z hz
  refine Iff.trans ?_ (S.glue.rounding.rightProduct.2 (ray hb x) n U
    (ray hb ∘ f) z (congrArg (ray hb) hz))
  constructor
  · rintro ⟨u,t⟩
    exact germPair (germFst u) (germPair (germSnd u)
      (germMap t (fun x : ℝ => (x,(0:ℝ))) (contDiff_id.prodMk contDiff_const)))
  intro h
  exact ⟨germPair (germFst h) (germFst (germSnd h)),germFst (germSnd (germSnd h))⟩

omit [NeZero k] [NeZero q] in
lemma arc_away (hb : 0 < b) (x : Slice S b) : arc hb x ∉ range wall := by
  rw [arc,S.glue.rounding.rightWall]
  exact (show x.2.val < 0 by linarith [x.2.property.2]).ne

omit [NeZero k] [NeZero q] in
lemma arc_range (hb : 0 < b) (v : Handle k (q+1)) :
    v ∈ range (arc (S:=S) hb) ↔
    v ∈ S.glue.rounding.right '' {u | u.2.val.1 < -b} ∩ freeFace k (q+1) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨⟨ray hb x,x.2.property.2,rfl⟩,(S.glue.rounding.rightFree _).mpr rfl⟩
  rintro ⟨⟨u,hu,rfl⟩,hf⟩
  have hh : -S.glue.rounding.radius < u.2.val.1 := (abs_lt.mp u.2.property.1.1).1
  refine ⟨(u.1,⟨_,hh,hu⟩),congrArg S.glue.rounding.right (Prod.ext rfl (Subtype.ext
    (Prod.ext rfl ((S.glue.rounding.rightFree u).mp hf).symm)))⟩

omit [NeZero k] [NeZero q] in
lemma arc_open (S : Step C.outgoing D.outgoing a) (hb : 0 < b) :
    ∃ O : Set (Handle k (q+1)), IsOpen O ∧ range (arc (S:=S) hb) = O ∩ freeFace k (q+1) :=
  ⟨_,S.glue.rounding.rightProduct.1.isOpenMap _
    (isOpen_lt continuous_snd.subtype_val.fst continuous_const),Set.ext (arc_range hb)⟩



lemma h_wall (p : Prepared S.endMap N) (z : Wall k (q+1)) : high p (wall z) = 0 := by
  change _ * (1 - ‖z.1.val‖^2) = 0
  rw [z.1.property];ring

lemma h_pos (p : Prepared S.endMap N) (v : Wall (q+1) k)
    (h : free v ∉ range wall) : 0 < high p (free v) := by
  have hv : ‖v.2.val‖ < 1 := lt_of_le_of_ne v.2.property
    (fun e => h ⟨(⟨v.2.val,e⟩,(free v).2),rfl⟩)
  change 0 < den p v.1.val * (1-‖v.2.val‖^2)
  exact mul_pos (by linarith [den_ge p v.1]) (by nlinarith [norm_nonneg v.2.val])

def Band (S : Step C.outgoing D.outgoing a) (p : Prepared S.endMap N) (r b : ℝ) :=
    0 < b ∧ 2*b < S.glue.rounding.radius ∧
    ∀ u : Quarter k (q+1) S.glue.rounding.radius, -2*b ≤ u.2.val.1 → u.2.val.2 = 0 → high p (S.glue.rounding.right u) < r/2

lemma narrow (p : Prepared S.endMap N) (hr : 0 < r) :
    ∃ b, Band S p r b := by
  let J := S.glue.rounding
  have hj := J.pos.trans J.small
  have hz : (0,0) ∈ quadrant J.radius :=
    ⟨by simpa [square] using hj,le_rfl,le_rfl⟩
  obtain ⟨t,ht,hw⟩ := StepCompare.RimAlignment.uniformSquare (k:=k) (q:=q+1) hz
    (P:= fun u => high p (J.right u) < r/2) (by
      intro u hu
      refine ((h_cont p).comp J.rightProduct.1.continuous).continuousAt.eventually
        (gt_mem_nhds ?_)
      rw [Function.comp_apply,J.center u hu,h_wall]
      exact half_pos hr)
  obtain ⟨b,hb,ht',hj'⟩ : ∃ b : ℝ, 0 < b ∧ 2*b < t ∧ 2*b < J.radius :=
    ⟨min t J.radius /4,by linarith [lt_min ht hj],by linarith [min_le_left t J.radius],
      by linarith [min_le_right t J.radius,lt_min ht hj]⟩
  refine ⟨b,hb,hj',fun u hu he => hw _ ⟨abs_lt.mpr ⟨by linarith,?_⟩,?_⟩⟩
  · linarith [u.2.property.2.1]
  · rw [he];simpa using ht

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
lemma buffer (p : Prepared S.endMap N) (hb : 0 < b) :
    ∃ m : Width, ∀ x : Slice S b, m.val ≤ high p (arc hb x) := by
  let J := S.glue.rounding
  let O := J.right '' {u | -b < u.2.val.1}
  have ho : IsOpen O := J.rightProduct.1.isOpenMap _
    (isOpen_lt continuous_const continuous_snd.subtype_val.fst)
  let K : Set (Wall (q+1) k) := (free ⁻¹' O)ᶜ
  have hk : IsCompact K := (ho.preimage free_emb.continuous).isClosed_compl.isCompact
  have hp (v : Wall (q+1) k) (hv : v ∈ K) : 0 < high p (free v) := by
    apply h_pos
    rintro ⟨u,hu⟩
    have hn : ‖u.2.val‖ = 1 := by
      exact show ‖(wall u).2.val‖ = 1 from hu.symm ▸ (show ‖(free v).2.val‖ = 1 from v.1.property)
    have hj := J.pos.trans J.small
    let z : Quarter k (q+1) J.radius :=
      ((u.1,⟨u.2.val,hn⟩),⟨(0,0),by simpa [square] using hj,le_rfl,le_rfl⟩)
    exact hv ⟨z,show -b < 0 by linarith,(J.center _ rfl).trans hu⟩
  have hx (x : Slice S b) : ∃ v ∈ K, free v = arc hb x := by
    have hf := (J.rightFree (ray hb x)).mpr rfl
    refine ⟨(⟨(arc hb x).2.val,hf⟩,(arc hb x).1),?_,rfl⟩
    rintro ⟨u,hu,he⟩
    have h' : u = ray hb x := J.rightProduct.1.injective he
    rw [h'] at hu
    exact (x.2.property.2.not_ge (le_of_lt hu))
  rcases K.eq_empty_or_nonempty with hK|hK
  · refine ⟨p.w,fun x => ?_⟩
    obtain ⟨v,hv,_⟩ := hx x
    simp [hK] at hv
  obtain ⟨v,hv,m⟩ := hk.exists_isMinOn hK ((h_cont p).comp free_emb.continuous).continuousOn
  refine ⟨⟨_,hp v hv⟩,fun x => ?_⟩
  obtain ⟨u,hu,he⟩ := hx x
  rw [← he]
  exact m hu



lemma limit (p : Prepared S.endMap N) : ∃ m : Width, ∀ z : HandleData.Sphere (q+1),
    p.D z.val * m.val ≤ p.σ := by
  have hp : 0 < p.σ := by linarith [p.cut,p.w.property]
  rcases (Set.univ : Set (HandleData.Sphere (q+1))).eq_empty_or_nonempty with h|h
  · exact ⟨p.w,fun z => (h ▸ (mem_univ z) : z ∈ (∅ : Set (HandleData.Sphere (q+1)))).elim⟩
  obtain ⟨z,_,hm⟩ := isCompact_univ.exists_isMaxOn h
    (p.smooth.continuous.comp continuous_subtype_val).continuousOn
  have hz : 0 < p.D z.val := by linarith [p.large z.val]
  refine ⟨⟨p.σ / p.D z.val,div_pos hp hz⟩,fun y => ?_⟩
  change p.D y.val * (p.σ / p.D z.val) ≤ _
  exact (mul_le_mul_of_nonneg_right (show p.D y.val ≤ p.D z.val from hm (mem_univ y))
    (div_pos hp hz).le).trans_eq (mul_div_cancel₀ _ hz.ne')

lemma choice (G : UnionSpace w.transition) (c : Collared C) (hf : Sides.Foot S p B) :
    ∃ (X : ComparisonData S p G c) (b : ℝ) (hb : Band S p X.r b), X.r < p.σ ∧
      (∀ x : Slice S b, X.e.val < high p (arc hb.1 x)) ∧
      ∀ z : HandleData.Sphere (q+1), p.D z.val * X.e.val ≤ p.σ := by
  have mm (r : ℝ) : ∃ m : Width, 0 < r → ∃ b : ℝ, ∃ hb : Band S p r b,
      ∀ x : Slice S b, m.val ≤ high p (arc hb.1 x) := by
    by_cases hr : 0 < r
    · obtain ⟨b,hb⟩ := narrow p hr
      obtain ⟨m,hm⟩ := buffer p hb.1
      exact ⟨m,fun _ => ⟨b,hb,hm⟩⟩
    exact ⟨p.w,fun hh => (hr hh).elim⟩
  choose m hm using mm
  obtain ⟨l,hl⟩ := limit p
  obtain ⟨X,hs,hx⟩ := select_width G c hf (fun r => ⟨min (m r).val l.val,lt_min (m r).property l.property⟩)
  have ⟨hxm,hxl⟩ := lt_min_iff.mp (show X.e.val < min (m X.r).val l.val from hx)
  obtain ⟨b,hb,hm⟩ := hm X.r (by linarith [X.small,X.e.property])
  exact ⟨X,b,hb,hs,(fun x => hxm.trans_le (hm x)),fun z =>
    (mul_le_mul_of_nonneg_left hxl.le (by linarith [p.large z.val])).trans (hl z)⟩

lemma far_match (X : ComparisonData S p G c)
    (hi : S.glue.old ∘ C.incoming.map = D.incoming.map)
    (hb : Band S p X.r b) (hh : ∀ x : Slice S b, X.e.val < high p (arc hb.1 x)) :
    ∃ Q : EndAdjustment S, ∀ v : Wall (q+1) k, X.r/2 ≤ high p (free v) →
      Q.E (X.R.put (handleIn S p G (free v))) = D.outgoing.map (S.endMap.insert v) := by
  let J := S.glue.rounding
  obtain ⟨t,ht,ht',eq⟩ := free_agreement X
  obtain ⟨i,I,ei⟩ := free_trace X.R hi X.h X.ready (arc hb.1) (arc_emb S hb.1)
    (arc_test hb.1) hh (arc_open S hb.1)
  obtain ⟨j,ej,Jj⟩ := insert_trace S (arc hb.1) (arc_emb S hb.1)
    (arc_test hb.1) (arc_away hb.1) (arc_open S hb.1)
  obtain ⟨m,hm,hm'⟩ := exists_between (max_lt ht' hb.2.1)
  obtain ⟨hmt,hmb⟩ := max_lt_iff.mp hm
  have sm (x : Slice S b) (hx : x.2.val < -m) : i x = (S.endMap.insert ∘ j) x := by
    apply (CollarMotion.faceEmbedding D.outgoing).injective
    rw [ei,← ej]
    apply eq
    intro u hu hout
    have eu : u = ray hb.1 x := J.rightProduct.1.injective (hu.trans (ej _))
    rw [eu] at hout
    have th : -t < x.2.val := (abs_lt.mp hout.1).1
    linarith
  obtain ⟨Q,hQ,off⟩ := Shift.stretch S hi I Jj (neg_lt_neg hm') (r:=-2*b)
    (by linarith) (by linarith [hb.1]) sm
  refine ⟨Q,fun v hv => ?_⟩
  by_cases h : free v ∈ range (arc (S:=S) hb.1)
  · obtain ⟨x,hx⟩ := h
    have hj : j x = v := free_emb.injective ((ej x).trans hx)
    have ht : x.2.val ≤ -2*b := by
      by_contra! hn
      exact (hb.2.2 (ray hb.1 x) hn.le rfl).not_ge (show X.r/2 ≤ high p (arc hb.1 x) by rw [hx];exact hv)
    have ee := hQ x ht
    rw [ei,Function.comp_apply,hj,hx] at ee
    exact ee
  have hg : X.R.put (handleIn S p G (free v)) = D.outgoing.map (S.endMap.insert v) := by
    refine eq _ (fun u hu _ => ?_)
    have hf := (J.rightFree u).mp (show J.right u ∈ freeFace k (q+1) from
      hu.symm ▸ (show free v ∈ freeFace k (q+1) from v.1.property))
    have hl : u.2.val.1 < -2*b := lt_of_not_ge (fun hn =>
      (hb.2.2 u hn hf).not_ge (hu.symm ▸ hv))
    exact h ((arc_range hb.1 _).mpr ⟨⟨u,show u.2.val.1 < -b by linarith [hb.1],hu⟩,v.1.property⟩)
  rw [hg]
  apply off
  · rintro ⟨x,he⟩
    have ey := ei x
    rw [he,← hg] at ey
    have ez := X.R.emb.injective (a₁:=⟨_,in_region G X.e (free v)⟩)
      (a₂:=⟨_,in_region G X.e (arc hb.1 x)⟩) ey
    exact h ⟨x,(handle_closed S p G).injective (congrArg Subtype.val ez.symm)⟩
  · rintro ⟨x,he⟩
    exact h ⟨x,(ej x).symm.trans (congrArg free (S.endMap.inserted.injective he))⟩





open FramedExpansion Surgery.Remark RimData
lemma clock (p : Prepared S.endMap N) (v : Wall (q+1) k) :
    clk p (includeWall p.hb v) = -high p (free v) := by
  change den p v.1.val * (‖v.2.val‖^2-1) = -(den p v.1.val * (1-‖v.2.val‖^2))
  ring

structure Aligned (S : Step C.outgoing D.outgoing a) (p : Prepared S.endMap N)
    {B : PlaneChart p} {w : B.WidthChoice} (G : UnionSpace w.transition) (c : Collared C) where
  e : Width
  r : ℝ
  h : Room w r
  hr : 4*e.val < r
  hs : r ≤ p.σ
  le : e.val ≤ p.w.val
  R : Relative S p G c e
  ok : Ready R r h
  lim : ∀ z : HandleData.Sphere (q+1), p.D z.val * e.val ≤ p.σ
  far : ∀ v : Wall (q+1) k, r ≤ high p (free v) →
    R.put (handleIn S p G (free v)) = D.outgoing.map (S.endMap.insert v)
  strip : ∀ x : Strip k q r, x.2.val ≤ 2*e.val →
    R.put (modelTube G h (onTube p h.small hr x)).val =
      D.outgoing.map (p.j (extCoord p hs x))

lemma align (G : UnionSpace w.transition) (c : Collared C) (hf : Sides.Foot S p B)
    (hi : S.glue.old ∘ C.incoming.map = D.incoming.map) :
    Nonempty (Aligned S p G c) := by
  obtain ⟨X,b,hb,hs,hh,lim⟩ := choice G c hf
  obtain ⟨Q,hQ⟩ := far_match X hi hb hh
  let R := Q.adjust X.R
  have ok := Q.ready X.R X.h X.ready
  have he (x : Strip k q X.r) (hx : x.2.val ≤ 0) (ht : x.2.val < -(X.r/2)) :
      R.put (handleIn S p G (free (freeAt p x hx))) = D.outgoing.map (S.endMap.insert (freeAt p x hx)) := by
    apply hQ
    have eq := clock p (freeAt p x hx)
    have hm : clk p (includeWall p.hb (freeAt p x hx)) = x.2.val := Edge.time p hs.le x
    linarith
  obtain ⟨Q',hq,off⟩ := match_across R hi X.h X.small hs.le ok he
  refine ⟨X.e,X.r,X.h,X.small,hs.le,X.le,Q'.adjust R,Q'.ready R X.h ok,lim,?_,hq⟩
  intro v hv
  have eq : R.put (handleIn S p G (free v)) = D.outgoing.map (S.endMap.insert v) :=
    hQ _ (by linarith [X.small,X.e.property])
  change Q'.E (R.put _) = _
  rw [eq]
  refine off _ ?_ ?_
  · intro x ex
    rw [← eq] at ex
    let y := onTube p X.h.small X.small x
    have ez : handleIn S p G (free v) = (modelTube G X.h y).val :=
      congrArg Subtype.val (R.emb.injective (a₁:=⟨_,in_region G X.e (free v)⟩)
        (a₂:=modelTube G X.h y) ex)
    have hh' := congrArg (height G) ez
    rw [h_in,modelTube,height_chart] at hh'
    have hh'' : |-y.val.2.1| < X.r := y.property.1.1
    exact (abs_lt.mp hh'').1.not_ge (by linarith)
  intro x ex
  have ez := p.full.1.injective (ex.trans (p.extendsFree v).symm)
  have ht : clk p (extCoord p hs.le x) = x.2.val := Edge.time p hs.le x
  rw [ez,clock] at ht
  linarith [x.2.property.1]





open Marking

lemma negative (X : Aligned S p G c) (x : w.main) (y : markedSet p X.e)
    (eq : x.val = y.val) (t : ell y.val ≤ -X.r) :
    X.R.put (G.chart x) = D.outgoing.map (boundaryMap X.le y) := by
  have ht : ell y.val ≤ -X.e.val := by linarith [X.hr,X.e.property]
  obtain ⟨v,hv,he⟩ := free_end (S:=S) X.le y (by linarith [X.e.property])
  have h₁ : p.axes.split v.1.val = (-Real.sqrt (1-‖y.val.2.2‖^2),y.val.2.2) := by
    have hh : tag p y.val.2.2 = v.1.val := congrArg Prod.fst hv
    rw [← hh,tag_split]
  have h₂ : (Real.sqrt (base y.val.2.2))⁻¹ • y.val.1 = v.2.val := by
    have hh : (coord p X.e y.val).2 = v.2.val := congrArg Prod.snd hv
    simpa only [coord,factor_free X.e p.r _ ht] using hh
  have h₃ : 3 + (p.axes.split v.1.val).1 = base y.val.2.2 := by
    rw [h₁];simp [base,sub_eq_add_neg]
  have h₄ := normal_eq X.e y.property.2.2
  rw [normal_free X.e p.r ht] at h₄
  have h₅ : base y.val.2.2 = Y y.val := by
    have hh := sheet_eq y.property.2.1
    rw [← h₄] at hh
    simpa only [sheet,sub_zero,base] using hh
  have h₆ : ell y.val = -y.val.2.1 := by rw [ell,← h₄,sub_zero]
  have hv' : high p (free v) = y.val.2.1 := by
    have hh : Inner p X.e y.val := ⟨y.property.1.trans_lt p.margin,y.property.2.1,y.property.2.2,
      by linarith [p.w.property,p.cut,X.hr,X.e.property]⟩
    have hl := hh.length X.le
    rw [hv,h₆] at hl
    change (3 + (p.axes.split v.1.val).1) * (1-‖v.2.val‖^2) = _
    rw [h₃];dsimp only at hl;linarith
  have hm : handlePoint S p (free v) = y.val := by
    refine Prod.ext ?_ (Prod.ext hv' (show (p.axes.split v.1.val).2 = y.val.2.2 by rw [h₁]))
    change Real.sqrt (3 + (p.axes.split v.1.val).1) • v.2.val = _
    rw [h₃,← h₂,smul_inv_smul₀ (Real.sqrt_pos.mpr (by linarith [base_ge y.val.2.2])).ne']
  have hx : G.chart x = handleIn S p G (free v) := congrArg G.chart (Subtype.ext (eq.trans hm.symm))
  rw [hx,X.far v (by linarith),he,S.newEnd]

lemma covered (X : Aligned S p G c) (x : w.main) (y : markedSet p X.e)
    (eq : x.val = y.val) (t : ell y.val ≤ 2*X.e.val) :
    X.R.put (G.chart x) = D.outgoing.map (boundaryMap X.le y) := by
  rcases le_or_gt (ell y.val) (-X.r) with hl|hl
  · exact negative X x y eq hl
  have ht : |ell y.val| < X.r := abs_lt.mpr ⟨hl,by linarith [X.hr,X.e.property]⟩
  have hn : Edge.profile p.r X.e (ell y.val) = normals y.val := by
    unfold Edge.profile
    rw [normal_eq X.e y.property.2.2]
    exact Prod.ext (sub_add_cancel _ _) rfl
  let z : tube p X.e X.r := ⟨y.val,hn ▸ profile_bound _ _ X.hr ht,y.property.2.2.ge⟩
  obtain ⟨u,hu⟩ := in_onTube p X.h.small X.hr z y.property.2.2 ht
  have he : (onTube p X.h.small X.hr u).val = y.val := congrArg Subtype.val hu
  have hl := (onTube_facts p X.h.small X.hr u).2.2
  rw [he] at hl
  have hg : G.chart x = (modelTube G X.h (onTube p X.h.small X.hr u)).val :=
    congrArg G.chart (Subtype.ext (eq.trans he.symm))
  rw [hg,X.strip u (hl ▸ t),j_mark p X.hs u X.hr X.le y he]





end Far
end Repair
end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
