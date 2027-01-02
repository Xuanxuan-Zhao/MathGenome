import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StructuredTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StructuredZeroCore

noncomputable section
open Set Filter Topology
open scoped unitInterval OnePoint ContDiff
namespace IndexGeometry.TOP05.StructuredTrace
open BordismSpec StructuredZeroSpec StructuredZeroCoreSpec SpaceBridge
open StructuredZeroCore (reads_unique smooth_eventually frame_smooth frame_deriv smooth_at
  slab_compact slabZeros)
open FramedCollapseSpec (SmoothNear S)
open FramedCollapse (toSlab fromSlab toSlab_cont fromSlab_cont slab_join rejoin pull_head clamp
  sheets sheet_exists locus locus_embedding sheets_smooth normal_derivative regular_graph
  normalEquiv row row_iff frame frame_cont derivative_family byDerivative coordIso)
open Collars (joinTime joinTime_smooth)
open DeformationTrace (headVec tailVal headSmooth tailSmooth headJoin tailJoin reflect reflects refSmooth twice)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData

variable {G : StructureGroup} {n d r q : ℕ} {X : TopCat.{0}}
  {f g : Map G r q d X} {K : C(I × S d,Target G r q X)}

def extK (K : C(I × S d,Target G r q X)) (z : V (d+1)) :=
  K ((toSlab z).1,↑(toSlab z).2)

lemma atJoin (K : C(I × S d,Target G r q X)) (t : I) (v : V d) :
    extK K (joinTime (v,t.val)) = K (t,↑v) := by
  unfold extK
  rw [slab_join]

def Z (K : C(I × S d,Target G r q X)) : Set (V (d+1)) :=
  {z | tailVal z ∈ I ∧ Hit (extK K z)}

lemma imageZ (K : C(I × S d,Target G r q X)) : fromSlab '' slabZeros K = Z K := by
  ext z
  constructor
  · rintro ⟨⟨t,v⟩,h,rfl⟩
    change _ ∧ Hit (extK K (joinTime (v,t.val)))
    rw [atJoin]
    exact ⟨by change tailVal (joinTime (v,t.val)) ∈ I; rw [tailJoin]; exact t.property,h⟩
  · intro h
    exact ⟨toSlab z,h.2,by
      change joinTime (headVec z,(clamp (tailVal z)).val) = z
      rw [show (clamp (tailVal z)).val = tailVal z from congrArg Subtype.val
        (projIcc_of_mem zero_le_one h.1),rejoin]⟩

def Band (K : C(I × S d,Target G r q X)) (f : Map G r q d X) (i : ℝ) :=
  ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧ ∀ z : V (d+1), tailVal z ∈ I → |tailVal z - i| < ε →
    ∀ᶠ y in 𝓝 z, extK K y = f.f ↑(headVec y)

lemma band_of {i ε : ℝ} (hp : 0 < ε)
    (h : ∀ t : I, |t.val - i| < ε → ∀ x, K (t,x) = f.f x) : Band K f i := by
  refine ⟨min ε (1/4),by positivity,lt_of_le_of_lt (min_le_right _ _) (by norm_num),?_⟩
  intro z hz hi
  have e : (toSlab z).1.val = tailVal z := congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have c : Continuous (fun y : V (d+1) => |(toSlab y).1.val - i|) :=
    (toSlab_cont.fst.subtype_val.sub continuous_const).abs
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds
    (show |(toSlab z).1.val - i| < ε by rw [e]; exact (lt_min_iff.mp hi).1))] with y hy
  exact h _ hy _

lemma atBand (hf : Regular f) (x : Z K)
    (hc : ∀ᶠ y in 𝓝 x.val, extK K y = f.f ↑(headVec y)) : RegularAt (extK K) x.val := by
  have hit := x.property.2
  rw [hc.self_of_nhds] at hit
  obtain ⟨u,b,a,s,hu,hs,hb,ca,h⟩ := hf _ hit
  refine ⟨u ∘ headVec,fun i => b i ∘ headVec,a ∘ headVec,s,(pull_head hu).1,?_,
    fun i => (pull_head (hb i)).1,ca.comp (headSmooth d).continuous.continuousAt,?_⟩
  · intro v
    obtain ⟨w,hw⟩ := hs v
    exact ⟨joinTime (w,0),by rw [(pull_head hu).2,headJoin,hw]⟩
  · filter_upwards [hc,(headSmooth d).continuous.continuousAt.eventually h] with y e hy
    rw [e]
    exact hy

lemma along (hf : Regular f) (hg : Regular g) (a : Band K f 0) (b : Band K g 1)
    (hr : RegularSlab K) (x : Z K) : RegularAt (extK K) x.val := by
  obtain ⟨l,r⟩ := x.property.1
  rcases l.eq_or_lt with l|l
  · obtain ⟨_,hp,_,h⟩ := a
    exact atBand hf x (h _ x.property.1 (by rw [← l,sub_self,abs_zero]; exact hp))
  rcases r.eq_or_lt with r|r
  · obtain ⟨_,hp,_,h⟩ := b
    exact atBand hg x (h _ x.property.1 (by rw [r,sub_self,abs_zero]; exact hp))
  obtain ⟨F,reg,he⟩ := hr (toSlab x.val) x.property.2
  have ej (z : V (d+1)) (hz : tailVal z ∈ I) : Fin.snoc (toSlab z).2 (toSlab z).1.val = z := by
    unfold toSlab clamp
    simp only [projIcc_of_mem zero_le_one hz]
    exact rejoin _
  rw [ej _ x.property.1] at reg
  obtain ⟨u,v,t,s,hu,hs,hv,ht,h⟩ := reg
  refine ⟨u,v,t,s,hu,hs,hv,ht,?_⟩
  filter_upwards [h,toSlab_cont.continuousAt.eventually he,
    (tailSmooth d).continuous.continuousAt.eventually
      (isOpen_Ioo.eventually_mem (show tailVal x.val ∈ Ioo (0:ℝ) 1 from ⟨l,r⟩))] with z hz ez iz
  rw [ej _ (Ioo_subset_Icc_self iz)] at ez
  unfold extK
  rw [ez]
  exact hz

def ChartAt (n : ℕ) (x : Z K) :=
  ∃ e ∈ sheets (Z K) (n+1) .halfSpace, x ∈ e.source ∧
    (tailVal (e x).val = 0 ↔ tailVal x.val = 0 ∨ tailVal x.val = 1)

lemma interiorChart (hd : d = n+r) (x : Z K) (hr : RegularAt (extK K) x.val)
    (hi : tailVal x.val ∈ Ioo (0:ℝ) 1) : ChartAt n x := by
  obtain ⟨u,_,_,_,sm,hs,_,_,he⟩ := hr
  have hz : ∀ᶠ y in 𝓝 x.val, y ∈ Z K ↔ u y = 0 := by
    filter_upwards [he,(tailSmooth d).continuous.continuousAt.eventually
      (isOpen_Ioo.eventually_mem hi)] with y hy hy'
    exact (and_iff_right (Ioo_subset_Icc_self hy')).trans hy.1
  obtain ⟨P,D,cD,left,right⟩ := regular_graph (n := n+1) (by omega) x u sm hs hz
  let a := P x.val - (fun _ => 1)
  let p := fun z => P z - a
  let j := fun t => t + a
  have cp : ContDiff ℝ (WithTop.some ⊤) p := P.contDiff.sub contDiff_const
  have cj : ContDiff ℝ (WithTop.some ⊤) j := contDiff_id.add contDiff_const
  have jp (y) : j (p y) = P y := sub_add_cancel _ _
  have pos : 0 < tailVal (p x.val) := by simp [p,a,tailVal]
  have cs : SmoothNear (D ∘ j) (p x.val) := by
    obtain ⟨U,o,m,c⟩ := cD
    exact ⟨_,o.preimage cj.continuous,show j (p x.val) ∈ U by rwa [jp],
      c.comp cj.contDiffOn (mapsTo_preimage _ _)⟩
  have l : ∀ᶠ y : Z K in 𝓝 x, p y.val ∈ modelSet (n+1) .halfSpace ∧
      (D ∘ j) (p y.val) = y.val := by
    have c : Continuous (fun y : Z K => tailVal (p y.val)) := ((tailSmooth n).continuous.comp (cp.continuous.comp continuous_subtype_val))
    filter_upwards [left,(c.continuousAt (x := x)).eventually (lt_mem_nhds pos)] with y hy ht
    exact ⟨le_of_lt ht,by rw [Function.comp_apply,jp,hy]⟩
  rw [← jp x.val] at right
  have u' := (cj.continuous.continuousAt (x := p x.val)).eventually right
  obtain ⟨e,em,m,eq⟩ := sheet_exists x p (D ∘ j) cp cs l
    (u'.mono fun y hy _ => ⟨hy.1,by
      change P (D (j y)) - a = y
      rw [hy.2]; exact add_sub_cancel_right _ _⟩)
  refine ⟨e,em,m,?_⟩
  rw [eq]
  exact iff_of_false pos.ne' (not_or.mpr ⟨hi.1.ne',hi.2.ne⟩)

lemma edgeChart (hd : d = n+r) (x : Z K) (hf : Regular f) (b : Bool)
    (hx : reflect b (tailVal x.val) = 0)
    (hc : ∀ᶠ z in 𝓝 x.val, extK K z = f.f ↑(headVec z)) : ChartAt n x := by
  have mem : ∀ᶠ z in 𝓝 x.val, z ∈ Z K ↔ tailVal z ∈ I ∧ headVec z ∈ zeros f := by
    filter_upwards [hc] with z hz
    change (_ ∧ Hit (extK K z)) ↔ _
    rw [hz]; rfl
  let y : zeros f := ⟨_,(mem.self_of_nhds.mp x.property).2⟩
  let c := StructuredZeroCore.formula hf y
  obtain ⟨P,D,cD,left,right⟩ := regular_graph hd y c.u c.smooth c.onto c.zero
  let p := fun z => joinTime (P (headVec z), reflect b (tailVal z))
  let j := fun t => joinTime (D (headVec t), reflect b (tailVal t))
  have ep : headVec (p x.val) = P y.val := headJoin _ _
  have et : tailVal (p x.val) = 0 := (tailJoin _ _).trans hx
  have cp : ContDiff ℝ (WithTop.some ⊤) p := (joinTime_smooth n).comp
    ((P.contDiff.comp (headSmooth d)).prodMk ((refSmooth b).comp (tailSmooth d)))
  have cj : SmoothNear j (p x.val) := by
    obtain ⟨U,o,m,c⟩ := cD
    refine ⟨_,o.preimage (headSmooth n).continuous,by rwa [mem_preimage,ep],
      (joinTime_smooth d).comp_contDiffOn
        ((c.comp (headSmooth n).contDiffOn (mapsTo_preimage _ _)).prodMk
          ((refSmooth b).comp (tailSmooth n)).contDiffOn)⟩
  have l : ∀ᶠ z : Z K in 𝓝 x, p z.val ∈ modelSet (n+1) .halfSpace ∧ j (p z.val) = z.val := by
    rw [nhds_subtype] at left
    obtain ⟨U,hU,h⟩ := left
    filter_upwards [continuous_subtype_val.continuousAt.eventually mem,
      ((headSmooth d).continuous.comp continuous_subtype_val).continuousAt.preimage_mem_nhds hU]
      with z hz hu
    have w : headVec z.val ∈ zeros f := (hz.mp z.property).2
    have e : D (P (headVec z.val)) = headVec z.val := h (a := ⟨_,w⟩) hu
    exact ⟨show 0 ≤ tailVal (p z.val) by
      unfold p; rw [tailJoin]; exact (reflects b z.property.1).1,
      by simp only [j,p,headJoin,tailJoin,e,twice,rejoin]⟩
  have inv := l.self_of_nhds.2
  rw [← inv] at mem
  rw [← ep] at right
  have r' : ∀ᶠ t in 𝓝 (p x.val), t ∈ modelSet (n+1) .halfSpace →
      j t ∈ Z K ∧ p (j t) = t := by
    filter_upwards [(smooth_at cj).continuousAt.eventually mem,
      (headSmooth n).continuous.continuousAt.eventually right,
      (tailSmooth n).continuous.continuousAt.eventually
        (gt_mem_nhds (show tailVal (p x.val) < 1 by rw [et]; norm_num))] with t ht hD lt
    intro htm
    rw [ht]
    refine ⟨⟨?_,?_⟩,?_⟩
    · unfold j; rw [tailJoin]; exact reflects b ⟨htm,lt.le⟩
    · unfold j; rw [headJoin]; exact hD.1
    · simp only [p,j,headJoin,tailJoin,hD.2,twice,rejoin]
  obtain ⟨e,em,m,eq⟩ := sheet_exists x p j cp cj l r'
  refine ⟨e,em,m,?_⟩
  rw [eq,et]
  simp only [true_iff]
  cases b <;> simp [reflect] at hx <;> [left;right] <;> linarith

abbrev Good (K : C(I × S d,Target G r q X)) := ∀ x : Z K, RegularAt (extK K) x.val

lemma charts (hd : d = n+r) (hf : Regular f) (hg : Regular g)
    (a : Band K f 0) (b : Band K g 1) (h : Good K) (x : Z K) : ChartAt n x := by
  obtain ⟨l,r⟩ := x.property.1
  rcases l.eq_or_lt with l|l
  · obtain ⟨_,hp,_,e⟩ := a
    exact edgeChart hd x hf false l.symm (e _ x.property.1 (by rw [← l,sub_self,abs_zero]; exact hp))
  rcases r.eq_or_lt with r|r
  · obtain ⟨_,hp,_,e⟩ := b
    exact edgeChart hd x hg true (by simp [reflect,r])
      (e _ x.property.1 (by rw [r,sub_self,abs_zero]; exact hp))
  exact interiorChart hd x (h x) ⟨l,r⟩

structure Fiber (x : Z K) where
  plane : Grass G r q
  label : X
  read : Reads (extK K x.val) plane 0 label
  u : V (d+1) → V r
  basis : Module.Basis (Fin r) ℝ plane.space
  sm : SmoothNear u x.val
  sur : Function.Surjective (fderiv ℝ u x.val)
  localZero : ∀ᶠ y in 𝓝 x.val, Hit (extK K y) ↔ u y = 0
  v : V (d+1) → V q
  smooth : SmoothNear v x.val
  germ : ∀ᶠ y in 𝓝 x.val, ∃ P a, Reads (extK K y) P (v y) a
  diff : ∀ w, fderiv ℝ v x.val w = (basis.equivFun.symm (fderiv ℝ u x.val w)).val

def fiber (h : Good K) (x : Z K) : Fiber x := Classical.choice (by
  obtain ⟨u,b,a,s,hu,su,hb,_,e⟩ := h x
  obtain ⟨hz,P,E,eb,_,hr⟩ := e.self_of_nhds
  have zero := hz.mp x.property.2
  refine ⟨⟨P,a x.val,by simpa [zero] using hr,u,E,hu,su,e.mono fun _ hy => hy.1,
    _,frame_smooth hu hb,?_,?_⟩⟩
  · filter_upwards [e] with y hy
    obtain ⟨_,Q,_,_,_,read⟩ := hy
    exact ⟨Q,a y,read⟩
  · intro w
    rw [frame_deriv hu hb zero,Module.Basis.equivFun_symm_apply]
    simp [eb])

variable {x : Z K}

abbrev Fiber.data (c : Fiber x) : Datum G r (d+1) q :=
  ⟨(row (fderiv ℝ c.u x.val)).range,c.plane,
    (normalEquiv _ c.sur).trans c.basis.equivFun.symm⟩

lemma Fiber.iso (c : Fiber x) (w : c.data.normal) :
    (c.data.iso w).val = fderiv ℝ c.v x.val w.val := (c.diff _).symm

lemma Fiber.kernel (c : Fiber x) (w : V (d+1)) :
    fderiv ℝ c.v x.val w = 0 ↔ fderiv ℝ c.u x.val w = 0 := by
  rw [c.diff]
  constructor
  · intro e
    exact c.basis.equivFun.symm.injective ((Subtype.ext e :
      c.basis.equivFun.symm _ = 0).trans (map_zero _).symm)
  · intro e
    rw [e,map_zero]; rfl

lemma labelContinuous (h : Good K) : Continuous (fun x => (fiber h x).label) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨_,_,a,_,_,_,_,ca,he⟩ := h x
  apply (ca.comp (continuous_subtype_val.continuousAt (x := x))).congr
  filter_upwards [continuous_subtype_val.continuousAt.eventually he] with y hy
  obtain ⟨_,_,_,_,_,hr⟩ := hy
  exact (reads_unique hr (fiber h y).read).2.2

def Compatible (c : Fiber x) (u : V (d+1) → V r)
    (e : Module.Basis (Fin r) ℝ c.plane.space) :=
  ∀ w, fderiv ℝ c.v x.val w = (e.equivFun.symm (fderiv ℝ u x.val w)).val

variable {c : Fiber x} {u : V (d+1) → V r} {e : Module.Basis (Fin r) ℝ c.plane.space}

lemma Compatible.onNormal (h : Compatible c u e) (w : c.data.normal) :
    fderiv ℝ u x.val w.val = e.equivFun (c.data.iso w) := by
  apply e.equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact Subtype.ext ((h _).symm.trans (c.iso w).symm)

lemma Compatible.surj (h : Compatible c u e) : Function.Surjective (fderiv ℝ u x.val) := by
  intro z
  let w := c.data.iso.symm (e.equivFun.symm z)
  exact ⟨w.val,by rw [h.onNormal]; simp only [w,LinearEquiv.apply_symm_apply]⟩

lemma Compatible.inverse (h : Compatible c u e) (i : Fin r) :
    frame (byDerivative _ h.surj) rfl (Pi.single i 1) = (c.data.iso.symm (e i)).val := by
  let w := c.data.iso.symm (e i)
  have hw : w.val ∈ (row (fderiv ℝ u x.val)).range := by
    apply (row_iff _ h.surj _).mpr
    intro z hz
    apply (row_iff _ c.sur _).mp w.property z
    apply (c.kernel z).mp
    rw [h z,hz,map_zero]; rfl
  let v : (byDerivative _ h.surj).normal := ⟨w.val,hw⟩
  have eq : coordIso (byDerivative _ h.surj) rfl v = Pi.single i 1 := by
    change fderiv ℝ u x.val w.val = _
    rw [h.onNormal]
    simp [w,Module.Basis.equivFun_apply]
    ext j; simp [Finsupp.single_apply,Pi.single_apply,eq_comm]
  rw [← eq]
  exact congrArg Subtype.val ((coordIso _ rfl).symm_apply_apply v)

lemma compatibleNear (h : Good K) (x : Z K) :
    ∃ (u : V (d+1) → V r) (b : Fin r → V (d+1) → V q) (s : ℝ),
      ∀ᶠ y in 𝓝 x, SmoothNear u y.val ∧ (∀ i, SmoothNear (b i) y.val) ∧
        ∃ E : Module.Basis (Fin r) ℝ (fiber h y).plane.space,
          (∀ i, (E i).val = b i y.val) ∧ (fiber h y).plane.sign E = s ∧
          Compatible (fiber h y) u E := by
  obtain ⟨u,b,a,s,hu,_,hb,_,he⟩ := h x
  refine ⟨u,b,s,?_⟩
  have cb : ∀ᶠ y in 𝓝 x.val, ∀ i, SmoothNear (b i) y :=
    eventually_all.mpr fun i => smooth_eventually (hb i)
  have ev := (smooth_eventually hu).and (cb.and he.eventually_nhds)
  filter_upwards [continuous_subtype_val.continuousAt.eventually ev] with y hy
  obtain ⟨su,sb,ne⟩ := hy
  obtain ⟨hz,P,E,eb,sg,read⟩ := ne.self_of_nhds
  have eq := (reads_unique read (fiber h y).read).1
  subst P
  refine ⟨su,sb,E,eb,sg,?_⟩
  have eg : (fiber h y).v =ᶠ[𝓝 y.val] fun t => ∑ i, u t i • b i t := by
    filter_upwards [ne,(fiber h y).germ] with t ht hv
    obtain ⟨_,_,_,_,_,hr⟩ := ht
    obtain ⟨_,_,hv⟩ := hv
    exact (reads_unique hv hr).2.1
  intro w
  rw [eg.fderiv_eq,frame_deriv su sb (hz.mp y.property.2),Module.Basis.equivFun_symm_apply]
  simp [eb]

lemma family (h : Good K) : Family (fun y => (fiber h y).data) := by
  intro x
  obtain ⟨u,b,s,he⟩ := compatibleNear h x
  obtain ⟨U,hU,o,m⟩ := mem_nhds_iff.mp he
  choose E H using fun y : U => (hU y.property).2.2
  let L := fun y : U => fderiv ℝ u y.val.val
  have cl : Continuous L := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact ((smooth_at (hU y.property).1).continuousAt_fderiv (by simp)).comp
      (f := fun z : U => z.val.val)
      (show ContinuousAt (fun z : U => z.val.val) y from
        (continuous_subtype_val.comp continuous_subtype_val).continuousAt)
  have hs : ∀ y, Function.Surjective (L y) := fun y => (H y).2.2.surj
  let B (y : U) := (E y).map (fiber h y.val).data.iso.symm
  have mapB (y : U) : (B y).map (fiber h y.val).data.iso = E y := by
    ext i
    simp [B]
  refine ⟨U,o,m,B,?_,?_,?_⟩
  · intro i
    have cf := frame_cont rfl (derivative_family cl hs)
    exact (cf.clm_apply (continuous_const (y := (Pi.single i (1 : ℝ) : V r)))).congr
      (fun y => (H y).2.2.inverse i)
  · intro i
    have cb : Continuous (fun y : U => b i y.val.val) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      exact (smooth_at ((hU y.property).2.1 i)).continuousAt.comp (f := fun z : U => z.val.val)
        (show ContinuousAt (fun z : U => z.val.val) y from
          (continuous_subtype_val.comp continuous_subtype_val).continuousAt)
    apply cb.congr
    intro y
    rw [← (H y).1 i,← mapB y]
    rfl
  · intro y
    rw [mapB,mapB]
    exact (H y).2.1.trans (H ⟨x,m⟩).2.1.symm

variable (hd : d = n+r) (cv : ∀ x : Z K, ChartAt n x) (h : Good K)
  (ad : Admissible G r q) (compact : IsCompact (Z K))

include cv in
lemma atlas : IsAtlas (sheets (Z K) (n+1) .halfSpace) := by
  intro x
  obtain ⟨e,em,m,_⟩ := cv x
  exact ⟨e,em,m⟩

abbrev manifold := locus (Collars.lastModel n) (Collars.lastModel_val n) (atlas cv)

lemma boundary (x : Z K) :
    x ∈ (manifold cv).model.boundary (manifold cv).carrier ↔
      tailVal x.val = 0 ∨ tailVal x.val = 1 := by
  obtain ⟨e,a,m,t⟩ := cv x
  exact (TraceGlue.boundary_eq (manifold cv) x).symm.trans ((Collars.fromAtlas_boundary
    (Collars.lastModel n) (Collars.lastModel_val n) _ (sheets_smooth (atlas cv))
      a m).trans t)

def makeTrace : Trace G n X :=
  let W := manifold cv
  let j : W → V (d+1) := fun x : Z K => x.val
  have hj : Embedded W j := locus_embedding _ _ _
  have ej : (fun x : W => Fin.snoc (headVec (j x)) (tailVal (j x))) = j :=
    funext fun x => rejoin (j x)
  { W := W
    dim := rfl
    compact := isCompact_iff_compactSpace.mp compact
    label := ⟨_,labelContinuous h⟩
    r := r
    d := d
    q := q
    size := hd
    fits := ad.2.1
    unitaryStage := ad.2.2
    framedStage := fun e => (ad.1 e).elim
    space := fun x => headVec (j x)
    height := fun x => tailVal (j x)
    interval := fun x => x.property.1
    boundary := boundary cv
    embedded := ej.symm ▸ hj
    data := fun x => (fiber h x).data
    normal := by
      intro x
      rw [ej]
      let c := fiber h x
      exact normal_derivative hj (show d+1 = (n+1)+r by omega) x c.u c.sm c.sur
        ((hj.2.1.continuous.continuousAt.eventually c.localZero).mono fun y hy =>
          hy.mp y.property.2)
    regular := family h }

lemma traces : Traces K (makeTrace hd cv h ad compact) := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · ext ⟨t,v⟩
    constructor
    · intro hv
      let w : Z K := ⟨joinTime (v,t.val),by
        refine ⟨by rw [tailJoin]; exact t.property,?_⟩
        rw [atJoin]; exact hv⟩
      exact ⟨w,Prod.ext (Subtype.ext (tailJoin _ _)) (headJoin _ _)⟩
    · rintro ⟨w,hw⟩
      have mt := congrArg (fun p : I × V d => p.1.val) hw
      have mx := congrArg Prod.snd hw
      change tailVal w.val = t.val at mt
      change headVec w.val = v at mx
      change Hit (K (t,↑v))
      rw [← atJoin,← mt,← mx,rejoin]
      exact w.property.2
  · intro w
    let c := fiber h w
    refine ⟨c.plane,c.v,extK K,HEq.rfl,?_,?_,Eventually.of_forall (fun y => (atJoin K y.1 y.2).symm),
      ?_,?_,?_⟩
    · let t : I := ⟨tailVal w.val,w.property.1⟩
      change Reads (K (t,↑(headVec w.val))) c.plane 0 c.label
      rw [← atJoin,show joinTime (headVec w.val,t.val) = w.val from rejoin _]
      exact c.read
    · change RegularAt (extK K) (joinTime (headVec w.val,tailVal w.val))
      rw [rejoin]; exact h w
    · change SmoothNear c.v (joinTime (headVec w.val,tailVal w.val))
      rw [rejoin]; exact c.smooth
    · change ∀ᶠ y in 𝓝 (joinTime (headVec w.val,tailVal w.val)), ∃ P a, Reads (extK K y) P (c.v y) a
      rw [rejoin]; exact c.germ
    · intro u
      change fderiv ℝ c.v (joinTime (headVec w.val,tailVal w.val)) u.val = (c.data.iso u).val
      rw [rejoin]; exact (c.iso u).symm

lemma samePlane {a : Datum G r d q} {b : Datum G r (d+1) q} (p : a.plane = b.plane)
    (m : ∀ v : a.normal, ∃ w : b.normal, w.val = Fin.snoc v.val 0 ∧
      (b.iso w).val = (a.iso v).val) :
    Carries a b (fun v => Fin.snoc v 0) id := by
  rcases a with ⟨N,P,A⟩
  rcases b with ⟨M,Q,B⟩
  change P = Q at p
  subst Q
  refine ⟨rfl,m,?_⟩
  intro u
  let v := (u.map A).map B.symm
  have ev : v.map B = u.map A := by ext i; simp [v]
  refine ⟨v,congrArg P.sign ev,rfl,?_⟩
  intro i
  obtain ⟨w,ew,ei⟩ := m (u i)
  have eq : B w = A (u i) := Subtype.ext ei
  have vw : v i = w := by
    apply B.injective
    simp [v,eq]
  rw [vw]
  exact ew

lemma orthogonal {A : Cycle G n X} {p : Map G A.r A.q A.d X}
    (hp : Regular p) (ha : Extracts p A) (x : A.M) (u : (A.data x).normal)
    (w : V A.d) (hw : fderiv ℝ (StructuredZeroCore.vectorAt p) (A.emb x) w = 0) :
    u.val ⬝ᵥ w = 0 := by
  obtain ⟨_,_,_,eq,_⟩ := ha
  have m (y : A.M) : A.emb y ∈ zeros p := by
    rw [eq]
    exact ⟨y,rfl⟩
  let z : zeros p := ⟨_,m x⟩
  let c := StructuredZeroCore.formula hp z
  have hv : ∀ᶠ y in 𝓝 x, c.u (A.emb y) = 0 :=
    (A.embedded.2.1.continuous.continuousAt.eventually c.zero).mono fun y hy => hy.mp (m y)
  have dim : A.d = A.M.dim + A.r := by rw [A.dim,A.size]
  have hn := normal_derivative A.embedded dim x c.u c.smooth c.onto hv
  have mu := (hn u.val).mpr ((A.normal x u.val).mp u.property)
  exact (row_iff _ c.onto _).mp mu w ((StructuredZeroCore.factor_kernel c.factor w).mp hw)

lemma onBand {A : Cycle G n X} {p : Map G r q d X}
    (hp : Regular p) (ha : Extracts p A) (ed : A.d = d) (er : A.r = r) (eq : A.q = q)
    (x : A.M) (z : Z K) (c : Fiber z) (hz : headVec z.val = resize ed (A.emb x))
    (hc : ∀ᶠ y in 𝓝 z.val, extK K y = p.f ↑(headVec y)) :
    c.label = A.label x ∧ Carries (A.data x) c.data (fun v => Fin.snoc (resize ed v) 0)
      (resize eq) := by
  subst d r q
  have ha' := ha
  obtain ⟨_,_,_,_,he⟩ := ha
  obtain ⟨P,v,ep,read,sm,ev,der⟩ := he x
  change headVec z.val = A.emb x at hz
  change Reads (p.f ↑(A.emb x)) P 0 (A.label x) at read
  have cr := c.read
  rw [hc.self_of_nhds,hz] at cr
  obtain ⟨planes,_,labels⟩ := reads_unique cr read
  have eg : StructuredZeroCore.vectorAt p =ᶠ[𝓝 (A.emb x)] v := by
    filter_upwards [ev] with y hy
    obtain ⟨_,_,hr⟩ := hy
    exact StructuredZeroCore.vector_eq hr
  have ev' : ∀ᶠ y : V A.d in 𝓝 (headVec z.val), ∃ Q a, Reads (p.f ↑y) Q (v y) a := by
    rw [hz]; exact ev
  have cg : c.v =ᶠ[𝓝 z.val] v ∘ headVec := by
    filter_upwards [hc,c.germ,(headSmooth A.d).continuous.continuousAt.eventually ev']
      with y hy hy' he'
    obtain ⟨_,_,r₁⟩ := hy'
    obtain ⟨_,_,r₂⟩ := he'
    rw [hy] at r₁
    exact (reads_unique r₁ r₂).2.1
  have sv : SmoothNear v (headVec z.val) := by rw [hz]; exact sm
  have dv (w : V (A.d+1)) : fderiv ℝ c.v z.val w =
      fderiv ℝ v (A.emb x) (headVec w) := by
    rw [cg.fderiv_eq,(pull_head sv).2,hz]
  refine ⟨labels,samePlane ((eq_of_heq ep).trans planes.symm) ?_⟩
  intro u
  have mem : joinTime (u.val,0) ∈ c.data.normal := by
    apply (row_iff _ c.sur _).mpr
    intro w hw
    have hv := (c.kernel w).mpr hw
    rw [dv,← eg.fderiv_eq] at hv
    unfold dotProduct
    rw [Fin.sum_univ_castSucc]
    simp only [joinTime,Fin.snoc_last,zero_mul,add_zero,Fin.snoc_castSucc]
    exact orthogonal hp ha' x u _ hv
  refine ⟨⟨_,mem⟩,rfl,?_⟩
  rw [c.iso,dv]
  change fderiv ℝ v (A.emb x) (headVec (joinTime (u.val,0))) = _
  rw [headJoin]
  exact der u

lemma collar {A : Cycle G n X} {p : Map G r q d X}
    (hp : Regular p) (ha : Extracts p A) {i : ℝ} (band : Band K p i) :
    Collar (makeTrace hd cv h ad compact) A i := by
  obtain ⟨ε,pos,small,hc⟩ := band
  have ha' := ha
  obtain ⟨ed,er,eq,ran,_⟩ := ha
  refine ⟨ε,pos,small,ed,eq,er,?_⟩
  intro t ht hti
  constructor
  · intro w hw
    change tailVal w.val = t at hw
    have e := (hc w.val w.property.1 (by rwa [hw])).self_of_nhds
    have hit := w.property.2
    rw [e] at hit
    have m : headVec w.val ∈ zeros p := hit
    rw [ran] at m
    obtain ⟨x,hx⟩ := m
    exact ⟨x,hx.symm⟩
  · intro x
    let z := joinTime (resize ed (A.emb x),t)
    have tz : tailVal z ∈ I := by unfold z; rwa [tailJoin]
    have m := hc z tz (by unfold z; rwa [tailJoin])
    have hit : Hit (extK K z) := by
      rw [m.self_of_nhds]
      change headVec z ∈ zeros p
      unfold z
      rw [ran,headJoin]
      exact ⟨x,rfl⟩
    let w : Z K := ⟨z,tz,hit⟩
    exact ⟨w,tailJoin _ _,headJoin _ _,onBand hp ha' ed er eq x w (fiber h w) (headJoin _ _) m⟩

theorem traceOfRegularSlab : StructuredTraceSpec.traceOfRegularSlab := by
  intro G r q ad X _ _ n d f g A B hf hg ha hb K hom bands reg
  obtain ⟨ε,pos,ends⟩ := bands
  have a : Band K f 0 := band_of pos fun t ht x =>
    (ends t x).1 (by rw [sub_zero] at ht; exact (le_abs_self _).trans_lt ht)
  have b : Band K g 1 := band_of pos fun t ht x =>
    (ends t x).2 (by have := (abs_lt.mp ht).1; linarith)
  have hd : d = n+r := by
    obtain ⟨e,k,_⟩ := ha
    exact e.symm.trans (A.size.trans (congrArg (n + ·) k))
  have compact : IsCompact (Z K) := by
    rw [← imageZ]
    exact (slab_compact ad hom).image fromSlab_cont
  have h := along hf hg a b reg
  have cv := charts hd hf hg a b h
  exact ⟨makeTrace hd cv h ad compact,traces hd cv h ad compact,
    collar hd cv h ad compact hf ha a,collar hd cv h ad compact hg hb b⟩

end IndexGeometry.TOP05.StructuredTrace
