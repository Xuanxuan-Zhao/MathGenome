import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SSeamFar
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

namespace Plate
variable {G : UnionSpace w.transition} {c : Collared C} {e : Width}


open Edge

open Far FramedExpansion Surgery.Remark RimData Marking
variable (X : Far.Aligned S p G c)
section
variable (p : Prepared S.endMap N)
lemma surface_label (x : Strip k q r) (hs : r < 1/4) (he : 4*e.val < r)
    (y : surface p e) (eq : (onTube p hs he x).val = y.val) :
    p.axes.split x.1.2.val = (-Real.sqrt (1-‖y.val.2.2‖^2),y.val.2.2) ∧
    x.1.1.val = ‖y.val.1‖⁻¹ • y.val.1 := by
  let C₀ := cutoff p.r
  let v := transverse p.axes y.val
  have hy : normals y.val ∈ square (1/4) := square_mono hs.le
    (show normals y.val ∈ square r by rw [← eq];exact (onTube p hs he x).property.1)
  have ey : p.axes.split v = (Y y.val - 3,y.val.2.2) := p.axes.split.apply_symm_apply _
  have hz : ‖y.val.2.2‖ < 1/4 := (y.property.1).trans p.rhoSmall
  have hl : Cut.label p.axes v ≤ 1/8 := by
    unfold Cut.label
    rw [ey]
    change ‖y.val.2.2‖^2 ≤ _
    nlinarith [norm_nonneg y.val.2.2]
  have hget : C₀.get p.axes y.val = (x.1.1.val,x.1.2.val,Edge.profile p.r e x.2.val) := by
    rw [← eq]
    exact ((cutoff p.r).put_facts p.axes (valid_coords hs (toParam p he x))).2.2.2
  refine ⟨?_,(congrArg Prod.fst hget).symm⟩
  have face : x.1.2.val = C₀.back p.axes (P y.val) v :=
    (congrArg (fun a : Cut.Input k q => a.2.1) hget).symm
  have el : (p.axes.split x.1.2.val).2 = y.val.2.2 := by
    rw [face,C₀.back_label p.axes hl (show |P y.val| < 1/4 from hy.2),ey]
  have nonpos : (p.axes.split x.1.2.val).1 ≤ 0 := by
    rw [face,Cut.back,p.axes.split.apply_symm_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (by rw [ey];exact sub_nonpos.mpr y.property.2.1)
  have hn := p.axes.norm x.1.2.val
  rw [x.1.2.property,el] at hn
  refine Prod.ext ?_ el
  change (p.axes.split x.1.2.val).1 = -Real.sqrt (1-‖y.val.2.2‖^2)
  rw [show 1-‖y.val.2.2‖^2 = (p.axes.split x.1.2.val).1^2 by linarith,
    Real.sqrt_sq_eq_abs,abs_of_nonpos nonpos,neg_neg]

variable (hr : r ≤ p.σ)
lemma j_whole (x : Strip k q r) (he : 4*e.val < r) (le : e.val ≤ p.w.val)
    (y : surface p e) (eq : (onTube p (hr.trans_lt p.small) he x).val = y.val) :
    whole le y = p.j (extCoord p hr x) := by
  have hτ : ell y.val = x.2.val := by rw [← eq]; exact (onTube_facts _ _ _ _).2.2
  obtain ⟨splitX,ray⟩ := surface_label p x _ he y eq
  have hh := Join.depth p x.1.2 y.val.2.2 (y.property.1) splitX
  have hd : p.D x.1.2.val = den p x.1.2.val := by rw [hh,den,splitX];simp [sub_eq_add_neg]
  let t : patch p e := ⟨y.val,y.property.1,y.property.2.1,y.property.2.2,hτ.trans_le (x.2.property.2.le.trans hr)⟩
  rw [whole_mark le y t rfl]
  refine (mark_iff le t _).mpr
    ⟨extCoord p hr x,rfl,?_,splitX,hh,?_,?_⟩
  · change ‖radius p x • x.1.1.val‖ < _
    rw [radiusNorm];exact bound p hr x
  · have hn : 0 < ‖y.val.1‖ := by
      by_contra! h
      have heq := le_antisymm h (norm_nonneg _)
      have hu := x.1.1.property
      rw [ray,heq,inv_zero,zero_smul,norm_zero] at hu
      exact zero_ne_one hu
    exact ⟨radius p x * ‖y.val.1‖⁻¹,mul_pos (Edge.positive p hr x) (inv_pos.mpr hn),
      by rw [mul_smul,← ray];rfl⟩
  · change p.D x.1.2.val * _ = ell y.val
    rw [hd,hτ]
    exact Edge.time p hr x




end


lemma outside_free (y : surface p X.e) {u₀ : ℝ} (hu : u₀ ≤ 2*X.e.val) (hy : u₀ < ell y.val)
    (v : Wide (q+1) k p.b) (hv : whole X.le y = p.j v) :
    u₀ < clk p v := by
  rcases classify X.le y with ⟨u,hyu,eq⟩|⟨b,hb,_,eq⟩
  · obtain ⟨v',he,_,h1,h2,_,h3⟩ := (mark_iff X.le u _).mp (eq.symm.trans hv)
    obtain rfl : v = v' := p.full.1.injective he
    have hd : p.D v.1.val = den p v.1.val := by rw [h2,den,h1];simp [sub_eq_add_neg]
    rw [hyu] at hy
    unfold clk long
    rw [← hd]
    exact hy.trans_eq h3.symm
  rw [plane_long] at hb
  have hl := (p.exterior b.val).2 hb |>.2 v (eq.symm.trans hv)
  by_contra! hn
  have hd : ‖v.2.val‖^2-1 ≤ X.e.val := by
    unfold clk long at hn
    by_contra! hh
    have hm := mul_le_mul_of_nonneg_right (den_ge p v.1) (X.e.property.trans hh).le
    linarith [X.e.property]
  exact hl.not_ge ((mul_le_mul_of_nonneg_left hd (by linarith [p.large v.1.val])).trans
    (X.lim v.1))

include X in
lemma lift_out (hi : S.glue.old ∘ C.incoming.map = D.incoming.map) (z : M.X) :
    ∃ t : region G X.e, X.R.put t.val = D.outgoing.map z ∧ t.val ∈ frontier (region G X.e) := by
  have hh := (collarBlock_cover c X.R.push (D.outgoing.map z)).resolve_left
    (fun h => Set.disjoint_left.mp (Deep.outer c hi _ X.R.push.oldEmb X.R.fixed) h ⟨z,rfl⟩)
  rw [← X.R.image] at hh
  obtain ⟨t,ht,he⟩ := hh
  exact ⟨⟨t,ht⟩,he,(trace_out X.R hi ⟨t,ht⟩).mp ⟨z,he.symm⟩⟩

lemma face_eq (x : w.main) (hm : G.chart x ∈ region G e) (he : G.chart x ∈ frontier (region G e)) : H p.r e x.val = 0 := by
  have hp := (region_chart G e x).mp hm
  by_contra h
  apply (mem_frontier_iff_notMem_interior hm).mp he
  have hh : Continuous (fun z : w.main => H p.r e z.val) :=
    (p.r e.val e.property).choose_spec.2.2.2.1.continuous.comp
      (Cut.norm_smooth.continuous.comp continuous_subtype_val)
  refine mem_interior.mpr ⟨_,?_,G.chartOpen.isOpenMap _ (isOpen_lt continuous_const hh),
    x,lt_of_le_of_ne hp (Ne.symm h),rfl⟩
  rintro _ ⟨u,hu,rfl⟩
  exact (region_chart G e u).mpr (le_of_lt hu)

lemma strip_face (x : w.main) (he : H p.r X.e x.val = 0)
    (hl : |ell x.val| < X.r) :
    ∃ u : Edge.Strip k q X.r, (onTube p X.h.small X.hr u).val = x.val ∧ u.2.val = ell x.val := by
  have hn : Edge.profile p.r X.e (ell x.val) = normals x.val := by
    unfold Edge.profile
    rw [normal_eq X.e he]
    exact Prod.ext (sub_add_cancel _ _) rfl
  let z : tube p X.e X.r := ⟨x.val,hn ▸ profile_bound _ _ X.hr hl,he.ge⟩
  obtain ⟨u,hu⟩ := in_onTube p X.h.small X.hr z he hl
  exact ⟨u,congrArg Subtype.val hu,(onTube_facts p X.h.small X.hr u).2.2.symm.trans
    (congrArg (fun y : tube p X.e X.r => ell y.val) hu)⟩



lemma face_tail (x : w.main) (he : H p.r X.e x.val = 0)
    (hl : ell x.val ≤ -X.r) :
    ∃ v : Wall (q+1) k, G.chart x = handleIn S p G (free v) ∧ X.r ≤ high p (free v) := by
  have hn := normal_eq X.e he
  rw [normal_free X.e p.r (by linarith [X.hr,X.e.property])] at hn
  unfold ell at hl
  have hp : X.r ≤ x.val.2.1 := by linarith
  obtain ⟨v,hv⟩ := (show x.val ∈ range (fun v : Handle k (q+1) =>
    block p.axes (v.1.val,v.2.val)) by
      rw [(handleChart p.axes).2.2]
      exact ⟨by linarith [X.hr,X.e.property],hn.le⟩)
  have ht := ((handleChart p.axes).1 (v.1.val,v.2.val) v.2.property).2.2.1
  change block p.axes (v.1.val,v.2.val) = x.val at hv
  dsimp only at ht
  rw [hv,← hn] at ht
  have hu : ‖v.2.val‖ = 1 := by nlinarith [norm_nonneg v.2.val]
  exact ⟨(⟨v.2.val,hu⟩,v.1),congrArg G.chart (Subtype.ext hv.symm),by
    change X.r ≤ (block p.axes (v.1.val,v.2.val)).2.1
    rwa [hv]⟩

lemma over (x : w.main) (y : surface p X.e) (hy : X.e.val < ell y.val)
    (hm : G.chart x ∈ region G X.e) (hf : G.chart x ∈ frontier (region G X.e))
    (eq : X.R.put (G.chart x) = D.outgoing.map (whole X.le y)) :
    X.e.val < ell x.val ∧ x.val.2.1 = 0 := by
  have he := face_eq x hm hf
  have hx : X.e.val < ell x.val := by
    by_contra! hn
    rcases le_or_gt (ell x.val) (-X.r) with hl|hl
    · obtain ⟨v,hv,hj⟩ := face_tail X x he hl
      rw [hv,X.far _ hj] at eq
      have h := outside_free X y (by linarith [X.e.property] : X.e.val ≤ 2*X.e.val) hy (includeWall p.hb v)
        (((CollarMotion.faceEmbedding D.outgoing).injective eq).symm.trans (p.extendsFree v).symm)
      rw [clock] at h
      linarith [X.hr,X.e.property]
    obtain ⟨u,hu,ht⟩ := strip_face X x he (abs_lt.mpr ⟨hl,by linarith [X.hr,X.e.property]⟩)
    have hg : G.chart x = (modelTube G X.h (onTube p X.h.small X.hr u)).val :=
      congrArg G.chart (Subtype.ext hu.symm)
    rw [hg,X.strip u (by linarith [X.e.property])] at eq
    have h := outside_free X y (by linarith [X.e.property] : X.e.val ≤ 2*X.e.val) hy (extCoord p X.hs u)
      ((CollarMotion.faceEmbedding D.outgoing).injective eq).symm
    unfold clk at h
    rw [Edge.time] at h
    linarith
  refine ⟨hx,?_⟩
  unfold H CancelData.M at he
  rw [((p.r X.e.val X.e.property).choose_spec.2.2.2.2 _ _).2.2.1
    (hx.le.trans (le_abs_self _))] at he
  unfold ell at hx
  rw [max_eq_left (by linarith [X.e.property])] at he
  linarith





def ground (z : V k × V q) : Point k q := (z.1,0,z.2)
def gap (z : V k × V q) := -P (ground z)

lemma gap_cont : Continuous (gap (k:=k) (q:=q)) :=
  (smoothP.continuous.comp (show Continuous (@ground k q) by unfold ground;fun_prop)).neg

def basePt (G : UnionSpace w.transition) (l : L.X) :=
  G.old (l,⟨0,neg_lt_zero.mpr w.pos,w.pos⟩)
lemma base_eq (G : UnionSpace w.transition) (x : B.U) :
    basePt G (B.put x) = G.chart ⟨ground x.val,neg_lt_zero.mpr w.pos,.inr x.property⟩ :=
  (G.meet _ _).mpr ⟨⟨⟨ground x.val,neg_lt_zero.mpr w.pos,.inr x.property⟩,w.pos⟩,rfl,rfl⟩

lemma base_emb (G : UnionSpace w.transition) : IsEmbedding (basePt G) :=
  G.oldOpen.isEmbedding.comp (IsEmbedding.of_comp (continuous_id.prodMk continuous_const)
    continuous_fst IsEmbedding.id)

lemma base_mem (G : UnionSpace w.transition) (e : Width) (l : L.X) :
    basePt G l ∈ region G e := .inl (by change height G (basePt G l) ≤ 0;rw [basePt,height_old])

def Safe (B : PlaneChart p) (e : Width) (l : L.X) :=
    ∀ x : B.U, B.put x = l → e.val < gap x.val

lemma base_lift (hi : S.glue.old ∘ C.incoming.map = D.incoming.map)
    (y : surface p X.e) (hy : X.e.val < ell y.val) :
    ∃ l : L.X, Safe B X.e l ∧ X.R.put (basePt G l) = D.outgoing.map (whole X.le y) := by
  obtain ⟨z,he,hz⟩ := lift_out X hi (whole X.le y)
  have h : 0 ≤ height G z.val := by
    by_contra! hn
    apply (mem_frontier_iff_notMem_interior z.property).mp hz
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [(height_continuous S p G).continuousAt.eventually (gt_mem_nhds hn)] with t ht
    exact .inl (le_of_lt ht)
  have hb : ∃ l, basePt G l = z.val := by
    rcases z.property with hm|⟨x,_,hx⟩
    · obtain ⟨t,ht⟩ := (lower_range S p G c _).mpr hm
      have hh := le_antisymm hm h
      rw [← ht,inward,height_old] at hh
      refine ⟨t.1,Eq.trans ?_ ht⟩
      exact congrArg G.old (Prod.ext rfl (Subtype.ext hh.symm))
    have h' := over X x y hy (hx.symm ▸ z.property) (hx.symm ▸ hz) (by rw [hx];exact he)
    have hv : horizontal x.val ∈ B.U :=
      x.property.2.resolve_left (by rw [h'.2];exact w.pos.not_gt)
    refine ⟨B.put ⟨_,hv⟩,?_⟩
    rw [base_eq,← hx]
    exact congrArg G.chart (Subtype.ext (Prod.ext rfl (Prod.ext h'.2.symm rfl)))
  obtain ⟨l,hl⟩ := hb
  refine ⟨l,fun x hx => ?_,by rw [hl];exact he⟩
  rw [← hx,base_eq] at hl
  let t : w.main := ⟨ground x.val,neg_lt_zero.mpr w.pos,.inr x.property⟩
  have hv := (over X t y hy (hl.symm ▸ z.property) (hl.symm ▸ hz)
    (by rw [show G.chart t = z.val from hl];exact he)).1
  change X.e.val < -(0:ℝ) - P (ground x.val) at hv
  simpa only [gap,neg_zero,zero_sub] using hv



def cap (p : Prepared S.endMap N) (e : Width) :=
  {x : V k × V q | ‖x.2‖ < p.ρ ∧ ‖x.1‖^2 < 3 ∧ e.val < gap x}

lemma cap_open (p : Prepared S.endMap N) (e : Width) : IsOpen (cap p e) :=
  (isOpen_lt continuous_snd.norm continuous_const).inter
    ((isOpen_lt (continuous_fst.norm.pow 2) continuous_const).inter
      (isOpen_lt continuous_const gap_cont))

lemma at_gap (x : V k × V q) : ell (ground x) = gap x := by
  simp [ell,gap,ground]

def rise (p : Prepared S.endMap N) (e : Width) (x : cap p e) : surface p e :=
  ⟨ground x.val,x.property.1,by
    change ‖x.val.1‖^2 + (0 : ℝ) ≤ 3
    linarith [x.property.2.1],by
    have h := x.property.2.2
    unfold gap at h
    unfold H CancelData.M
    rw [((p.r e.val e.property).choose_spec.2.2.2.2 _ _).2.2.1
      (show e.val ≤ |ell (ground x.val)| by rw [at_gap];exact x.property.2.2.le.trans (le_abs_self _))]
    change max (-(0 : ℝ)) (P (ground x.val)) = 0
    rw [neg_zero,max_eq_left (by linarith [e.property])]⟩

def want (x : cap p X.e) := whole X.le (rise p X.e x)

lemma want_cont : Continuous (want X) :=
  (whole_continuous X.le).comp
    (((show Continuous (@ground k q) by unfold ground;fun_prop).comp continuous_subtype_val).subtype_mk _)

lemma want_inj : Function.Injective (want X) := by
  intro x y he
  exact Subtype.ext (congrArg (fun v : surface p X.e => horizontal v.val)
    (whole_injective X.le he))

lemma base_agree (x : cap p X.e) (hx : x.val ∈ B.U) (ht : gap x.val ≤ 2*X.e.val) :
    X.R.put (basePt G (B.put ⟨x.val,hx⟩)) = D.outgoing.map (want X x) := by
  rw [base_eq]
  let t : w.main := ⟨ground x.val,neg_lt_zero.mpr w.pos,.inr hx⟩
  have hl : |ell t.val| < X.r := by
    rw [show t.val = ground x.val from rfl,at_gap,abs_of_pos (X.e.property.trans x.property.2.2)]
    linarith [X.hr,X.e.property]
  obtain ⟨u,hu,he⟩ := strip_face X t (rise p X.e x).property.2.2 hl
  have he' : u.2.val ≤ 2*X.e.val := he.trans_le ((at_gap x.val).trans_le ht)
  have hg : G.chart t = (modelTube G X.h (onTube p X.h.small X.hr u)).val :=
    congrArg G.chart (Subtype.ext hu.symm)
  change X.R.put (G.chart t) = D.outgoing.map (whole X.le (rise p X.e x))
  rw [hg,X.strip u he',j_whole p X.hs u X.hr X.le _ hu]


lemma off_good (R : Relative S p G c e) (h : Room w r) (hr : 2*e.val < r) (ok : Ready R r h)
    (z : region G e) (hoff : z.val ∉ G.chart '' {x : w.main | x.val ∈ wallSet p r}) :
    matchesAt (fun s f t => plots G s (Subtype.val ∘ f) t) (charts D.W.smooth)
      ((region G e).domRestrict R.put) z := by
  by_cases hz : z.val ∈ range (Subtype.val ∘ modelTube (e:=e) G h)
  · have hm : z ∈ range (modelTube (e:=e) G h) := by
      obtain ⟨t,ht⟩ := hz
      exact ⟨t,Subtype.ext ht⟩
    have he₁ : ∀ᶠ y in 𝓝 z, y.val ∈ range (Subtype.val ∘ modelTube (e:=e) G h) := by
      filter_upwards [modelTube_open G h |>.isOpen_range.eventually_mem hm] with y hy
      obtain ⟨t,rfl⟩ := hy
      exact ⟨t,rfl⟩
    refine transfer_match R he₁ ?_
    intro t _ n s f u hu
    exact (modelTube_test G h t n s f u hu).symm.trans (ok.rim t n s f u hu)
  rcases off_or_pair (c:=c) h hr z hz hoff with hl|hb
  · refine transfer_match R hl ?_
    intro t ht n s f u hu
    exact (lower_test S p G c s f u).trans (ok.left t (ht.symm ▸ hz) n s f u hu)
  refine transfer_match R hb ?_
  intro t ht n s f u hu
  exact (handle_plots s f u G).trans (ok.right t (ht.symm ▸ hz) n s f u hu)



lemma base_test (l : L.X) (hl : Safe B X.e l) :
    matchesAt (charts L.smooth) (charts D.W.smooth) (X.R.put ∘ basePt G) l := by
  let i : L.X → region G X.e := fun x => ⟨_,base_mem G X.e x⟩
  have hoff : (i l).val ∉ G.chart '' {x : w.main | x.val ∈ wallSet p X.r} := by
    rintro ⟨x,⟨v,⟨_,hv⟩,he⟩,hx⟩
    obtain ⟨u,hu,hu'⟩ := (G.meet _ _).mp hx.symm
    have hm := hl (w.pair u).1 (congrArg Prod.fst hu)
    have hu₀ : horizontal x.val = (w.pair u).1.val := congrArg (fun z : w.main => horizontal z.val) hu'.symm
    have h0 := congrArg (height G) hx
    change height G (G.chart x) = height G (basePt G l) at h0
    rw [basePt,height_chart,height_old] at h0
    have hh : ground (w.pair u).1.val = x.val := by
      rw [← hu₀];exact Prod.ext rfl (Prod.ext h0.symm rfl)
    unfold gap at hm
    rw [hh,← he] at hm
    linarith [X.hr,X.e.property]
  intro n s f z hz
  refine Iff.trans ?_ (off_good X.R X.h (by linarith [X.hr,X.e.property]) X.ok (i l)
    hoff n s (i ∘ f) z (congrArg i hz))
  let g : s → w.Strip := fun t => (f t,⟨0,neg_lt_zero.mpr w.pos,w.pos⟩)
  refine Iff.trans ?_ (Seam.strip_test S p G s g z)
  exact ⟨fun h => ⟨h,germMap (show Good z (fun _ : s => (0:ℝ)) from
    ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,EventuallyEq.rfl⟩) id contDiff_id⟩,
    fun h => h.1⟩

open private ambientEq chartEq from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelFirstRelative
lemma whole_test {n} {s : Set (ModelData.Euclidean n)} (f : s → surface p X.e) (z : s)
    (hg : ContinuousAt f z) :
    ambient Subtype.val s f z ↔ charts M.smooth s (whole X.le ∘ f) z := by
  by_cases h : ell (f z).val < p.σ
  · obtain ⟨b,_,hb⟩ := local_mark X.le (f z) h
    have hu := hg.eventually hb
    exact (ambientEq (j := Subtype.val) (g := b ∘ f) (hu.mono fun _ ha => ha.1)).trans
      ((mark_test X.le _ n s (b ∘ f) z rfl).trans
        (chartEq (hu.mono fun _ ha => ha.2.symm)))
  obtain ⟨b,_,hb⟩ := local_plane X.le (f z) (by linarith [p.cut,p.w.property])
  have hu := hg.eventually hb
  exact (ambientEq (j := plane p) (g := b ∘ f) (hu.mono fun _ ha => ha.1)).trans
    ((plane_test (z := z) (b ∘ f)).trans (chartEq (hu.mono fun _ ha => ha.2.symm)))



omit [NeZero k] [NeZero q] in
lemma open_map (L : Closed.{u} d) (dim : k + (q+1) = d+1)
    {U : Set (V k × V q)} (hu : IsOpen U) (f : U → L.X)
    (cf : Continuous f) (inj : Function.Injective f) : IsOpenEmbedding f := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap cf inj ?_
  intro O ho
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨c,_,hc⟩ := L.smooth.smoothStructure.property.1.1 (f x)
  let e : V (d+1) ≃L[ℝ] ℝ × V k × V q :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod];omega)
  let t : (ℝ × ModelData.Euclidean d) ≃L[ℝ] V (d+1) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod, Nat.add_comm])
  let W := O ∩ f ⁻¹' c.source
  let D := (fun y => (e y).2) ⁻¹' (Subtype.val '' W)
  have od : IsOpen D := (hu.isOpenMap_subtype_val _ (ho.inter (c.open_source.preimage cf))).preimage
    e.continuous.snd
  let i : D → U := fun y => ⟨(e y.val).2,by
    obtain ⟨z,_,hz⟩ := y.property
    exact (show z.val = (e y.val).2 from hz) ▸ z.property⟩
  have hi (y : D) : i y ∈ W := by
    obtain ⟨z,hz,h⟩ := y.property
    rw [show i y = z from Subtype.ext h.symm]
    exact hz
  let g : D → V (d+1) := fun y => t ((e y.val).1,(c (f (i y))).val)
  have ci : Continuous i := (e.continuous.snd.comp continuous_subtype_val).subtype_mk _
  have cg : Continuous g := t.continuous.comp
    ((e.continuous.fst.comp continuous_subtype_val).prodMk
      (continuous_subtype_val.comp (c.continuousOn.comp_continuous (cf.comp ci) (fun y => (hi y).2))))
  have ig : Function.Injective g := by
    intro y z h
    have he := t.injective h
    have hf := inj (c.injOn (hi y).2 (hi z).2 (Subtype.ext (congrArg Prod.snd he)))
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Subtype.val hf
    exact Subtype.ext (e.injective (Prod.ext he1 he2))
  have op := (P202.InvarianceDomain.isOpenMap_injection d D od g cg ig).isOpen_range
  let j : L.X → V (d+1) := fun z => t (0,(c z).val)
  have cj : ContinuousAt j (f x) := t.continuous.continuousAt.comp
    (continuousAt_const.prodMk (continuous_subtype_val.continuousAt.comp (c.continuousAt hc)))
  have hj : j (f x) ∈ range g := by
    let y := e.symm (0,x.val)
    have ey : e y = (0,x.val) := e.apply_symm_apply _
    have hy : y ∈ D := ⟨x,⟨hx,hc⟩,(congrArg Prod.snd ey).symm⟩
    have ex : i ⟨y,hy⟩ = x := Subtype.ext (congrArg Prod.snd ey)
    refine ⟨⟨y,hy⟩,?_⟩
    change t ((e y).1,(c (f (i ⟨y,hy⟩))).val) = _
    rw [ex,ey]
  filter_upwards [cj.preimage_mem_nhds (op.mem_nhds hj),c.open_source.mem_nhds hc] with y hy hyc
  obtain ⟨z,hz⟩ := hy
  exact ⟨i z,(hi z).1,c.injOn (hi z).2 hyc (Subtype.ext (congrArg Prod.snd (t.injective hz)))⟩

lemma base_inj : Function.Injective (X.R.put ∘ basePt G) := by
  intro l l' he
  exact (base_emb G).injective (congrArg Subtype.val
    (X.R.emb.injective (a₁:=⟨_,base_mem G X.e l⟩) (a₂:=⟨_,base_mem G X.e l'⟩) he))

lemma lift_chart (hi : S.glue.old ∘ C.incoming.map = D.incoming.map) :
    ∃ i : cap p X.e → L.X, openProduct (ambient Subtype.val) (charts L.smooth) i ∧
      (∀ x, Safe B X.e (i x)) ∧ ∀ x, X.R.put (basePt G (i x)) = D.outgoing.map (want X x) := by
  have hf (x : cap p X.e) : X.e.val < ell (rise p X.e x).val :=
    x.property.2.2.trans_eq (at_gap x.val).symm
  choose i hsafe h using fun x => base_lift X hi _ (hf x)
  have eq : X.R.put ∘ basePt G ∘ i = D.outgoing.map ∘ want X := funext h
  let ib : L.X → region G X.e := fun l => ⟨_,base_mem G X.e l⟩
  have hi₀ : IsEmbedding ib := IsEmbedding.subtypeVal.of_comp_iff.mp (base_emb G)
  have hb : IsEmbedding (X.R.put ∘ basePt G) := X.R.emb.isEmbedding.comp hi₀
  have hc : Continuous i := hb.isInducing.continuous_iff.mpr (by
    rw [Function.comp_assoc,eq]
    exact (CollarMotion.faceEmbedding D.outgoing).continuous.comp (want_cont X))
  have hij : Function.Injective i := by
    intro x y hxy
    apply want_inj X
    apply (CollarMotion.faceEmbedding D.outgoing).injective
    exact (h x).symm.trans (by rw [hxy];exact h y)
  have oi := open_map L a.dim (cap_open p X.e) i hc hij
  refine ⟨i,⟨oi,?_⟩,hsafe,h⟩
  intro n m U f z hz
  refine Iff.trans ?_ (base_test X _ (hsafe n) m U (i ∘ f) z (congrArg i hz)).symm
  rw [← Function.comp_assoc _ i f,Function.comp_assoc X.R.put,eq,Function.comp_assoc]
  refine Iff.trans ?_ (CollarMotion.facePlots D.outgoing _ m U (want X ∘ f) z rfl)
  suffices ContinuousAt f z → (ambient Subtype.val U f z ↔ charts M.smooth U (want X ∘ f) z) by
    constructor
    · intro hg
      obtain ⟨V,o,l,F,dg,eg⟩ := hg
      exact (this (IsInducing.subtypeVal.continuousAt_iff.mpr
        (((dg.contDiffAt (o.mem_nhds l)).continuousAt.comp continuousAt_subtype_val).congr eg))).mp
          ⟨V,o,l,F,dg,eg⟩
    intro hg
    have ow := open_map M a.dim (cap_open p X.e) (want X) (want_cont X) (want_inj X)
    exact (this (ow.isEmbedding.isInducing.continuousAt_iff.mpr hg.1)).mpr hg
  intro hcf
  have cg : Continuous (rise p X.e) :=
    ((show Continuous (@ground k q) by unfold ground;fun_prop).comp continuous_subtype_val).subtype_mk _
  refine Iff.trans ?_ (whole_test X _ z (cg.continuousAt.comp hcf))
  exact ⟨fun u => germMap u (@ground k q) (by unfold ground;fun_prop),
    fun u => germMap u (fun x : Point k q => (x.1,x.2.2)) (by fun_prop)⟩





def patchSet (B : PlaneChart p) (e : Width) :=
  B.U ∩ ({z | gap z < 2*e.val} ∪ cap p e)

lemma patch_open (B : PlaneChart p) (e : Width) : IsOpen (patchSet B e) :=
  B.opened.inter ((isOpen_lt gap_cont continuous_const).union (cap_open p e))

lemma clear (x : cap p X.e) (ht : 2*X.e.val < gap x.val) (l : L.X) (hx : Safe B X.e l)
    (he : X.R.put (basePt G l) = D.outgoing.map (want X x)) :
    ∀ z : B.U, B.put z = l → 2*X.e.val < gap z.val := by
  intro z hz
  by_contra! hn
  have hp := hx z hz
  rw [← hz,base_eq] at he
  let t : w.main := ⟨ground z.val,neg_lt_zero.mpr w.pos,.inr z.property⟩
  have hf : H p.r X.e t.val = 0 := by
    have hh : X.e.val ≤ |ell t.val| := by
      rw [show t.val = ground z.val from rfl,at_gap]
      exact hp.le.trans (le_abs_self _)
    unfold H CancelData.M
    rw [((p.r X.e.val X.e.property).choose_spec.2.2.2.2 _ _).2.2.1 hh]
    change max (-(0:ℝ)) (P (ground z.val)) = 0
    unfold gap at hp
    rw [neg_zero,max_eq_left (by linarith [X.e.property])]
  have hl : ell t.val = gap z.val := at_gap z.val
  obtain ⟨u,hu,ht'⟩ := strip_face X t hf (by rw [hl,abs_of_pos (X.e.property.trans hp)]
                                             linarith [X.hr,X.e.property])
  have hg : G.chart t = (modelTube G X.h (onTube p X.h.small X.hr u)).val :=
    congrArg G.chart (Subtype.ext hu.symm)
  change X.R.put (G.chart t) = _ at he
  rw [hg,X.strip u (by linarith)] at he
  have hh := outside_free X (rise p X.e x) le_rfl (ht.trans_eq (at_gap x.val).symm)
    (extCoord p X.hs u) ((CollarMotion.faceEmbedding D.outgoing).injective he).symm
  unfold clk at hh
  rw [Edge.time] at hh
  linarith

def first (B : PlaneChart p) (e : Width) (x : patchSet B e) := B.put ⟨x.val,x.property.1⟩
lemma first_chart (B : PlaneChart p) (e : Width) :
    openProduct (ambient Subtype.val) (charts L.smooth) (first B e) := by
  let f : patchSet B e → B.U := fun x => ⟨x.val,x.property.1⟩
  have ho : IsOpenEmbedding f := (B.opened.isOpenEmbedding_subtypeVal.of_comp_iff f).mp
    (patch_open B e).isOpenEmbedding_subtypeVal
  exact ⟨B.product.1.comp ho,fun x n s t z hz => B.product.2 (f x) n s (f ∘ t) z (congrArg f hz)⟩

lemma combined (hi : S.glue.old ∘ C.incoming.map = D.incoming.map) :
    ∃ j : patchSet B X.e → L.X, openProduct (ambient Subtype.val) (charts L.smooth) j ∧
      (∀ x, gap x.val ≤ 2*X.e.val → j x = first B X.e x) ∧
      (∀ (x : patchSet B X.e) (hx : x.val ∈ cap p X.e),
        X.R.put (basePt G (j x)) = D.outgoing.map (want X ⟨x.val,hx⟩)) := by
  classical
  obtain ⟨i,oi,hs,he⟩ := lift_chart X hi
  let U := patchSet B X.e
  let j (x : U) := if h : x.val ∈ cap p X.e then i ⟨_,h⟩ else first B X.e x
  have ea (x : U) (hh : x.val ∈ cap p X.e) : j x = i ⟨x.val,hh⟩ := dite_eq_left hh
  have eb (x : U) (hg : gap x.val ≤ 2*X.e.val) : j x = first B X.e x := by
    unfold j
    split
    next h =>
      apply base_inj X
      exact (he ⟨x.val,h⟩).trans (base_agree X ⟨x.val,h⟩ x.property.1 hg).symm
    rfl
  have inj₁ (x y : U) (hx : 2*X.e.val < gap x.val) (h : j x = j y) : x = y := by
    have h₁ := x.property.2.resolve_left hx.not_gt
    rw [ea x h₁] at h
    by_cases h₂ : y.val ∈ cap p X.e
    · rw [ea y h₂] at h
      exact Subtype.ext (congrArg (fun v : cap p X.e => v.val) (oi.1.injective h))
    have hg : gap y.val < 2*X.e.val := y.property.2.resolve_right h₂
    rw [eb y hg.le] at h
    exact (hg.not_ge (clear X ⟨x.val,h₁⟩ hx (i ⟨x.val,h₁⟩) (hs ⟨x.val,h₁⟩) (he ⟨x.val,h₁⟩) ⟨y.val,y.property.1⟩ h.symm).le).elim
  have inj : Function.Injective j := by
    intro x y h
    rcases le_or_gt (gap x.val) (2*X.e.val) with hx|hx
    · rcases le_or_gt (gap y.val) (2*X.e.val) with hy|hy
      · rw [eb x hx,eb y hy] at h
        exact (first_chart B X.e).1.injective h
      exact (inj₁ _ _ hy h.symm).symm
    exact inj₁ _ _ hx h
  have loc (x : U) :
      ∃ W : Set (V k × V q), ∃ f : W → L.X, openProduct (ambient Subtype.val) (charts L.smooth) f ∧
        ∀ᶠ y in 𝓝 x, ∃ h : y.val ∈ W, j y = f ⟨y.val,h⟩ := by
    rcases x.property.2 with h|h
    · refine ⟨U,first B X.e,first_chart B X.e,?_⟩
      filter_upwards [(gap_cont.comp continuous_subtype_val).continuousAt.eventually
        (gt_mem_nhds (show gap x.val < 2*X.e.val from h))] with y hy
      exact ⟨y.property,eb _ (le_of_lt hy)⟩
    refine ⟨_,i,oi,?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      ((cap_open p X.e).eventually_mem h)] with y hy
    exact ⟨hy,ea _ hy⟩
  have cj : Continuous j := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨W,f,o,hh⟩ := loc x
    obtain ⟨h,eh⟩ := hh.self_of_nhds
    rw [ContinuousAt,eh]
    let b : U → W := fun u => if k : u.val ∈ W then ⟨_,k⟩ else ⟨x.val,h⟩
    have eg : ∀ᶠ y in 𝓝 x, (b y).val = y.val ∧ f (b y) = j y := by
      filter_upwards [hh] with y hy
      obtain ⟨hy,ey⟩ := hy
      simp [b,hy,ey]
    have ht : Tendsto b (𝓝 x) (𝓝 ⟨x.val,h⟩) := IsInducing.subtypeVal.tendsto_nhds_iff.mpr
      ((continuous_subtype_val.tendsto x).congr' (eg.mono fun _ h => h.1.symm))
    exact ((o.1.continuous.tendsto _).comp ht).congr' (eg.mono fun _ h => h.2)
  have oj := open_map L a.dim (patch_open B X.e) j cj inj
  refine ⟨j,⟨oj,?_⟩,eb,fun x hx => by rw [ea _ hx];exact he _⟩
  intro x n s t z hz
  obtain ⟨W,f,o,hh⟩ := loc x
  obtain ⟨h,eh⟩ := hh.self_of_nhds
  let g : s → W := fun u => if k : (t u).val ∈ W then ⟨_,k⟩ else ⟨x.val,h⟩
  suffices ContinuousAt t z → (ambient Subtype.val s t z ↔ charts L.smooth s (j ∘ t) z) by
    constructor
    · intro hg
      obtain ⟨V,op,l,F,dg,eg⟩ := hg
      exact (this (IsInducing.subtypeVal.continuousAt_iff.mpr
        (((dg.contDiffAt (op.mem_nhds l)).continuousAt.comp continuousAt_subtype_val).congr eg))).mp
          ⟨V,op,l,F,dg,eg⟩
    exact fun h => (this (oj.isEmbedding.isInducing.continuousAt_iff.mpr h.1)).mpr h
  intro ct
  have he' : ∀ᶠ y in 𝓝 z, (t y).val = (g y).val ∧ f (g y) = j (t y) := by
    rw [← hz] at hh
    filter_upwards [ct.eventually hh] with y hy
    obtain ⟨hy,ey⟩ := hy
    simp [g,hy,ey]
  exact (ambientEq (j:=Subtype.val) (g:=g) (he'.mono fun _ h => h.1)).trans
    ((o.2 _ n s g z rfl).trans (DGlue.chartsCongr _ (he'.mono fun _ h => h.2)))





end Plate
end Repair
end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
