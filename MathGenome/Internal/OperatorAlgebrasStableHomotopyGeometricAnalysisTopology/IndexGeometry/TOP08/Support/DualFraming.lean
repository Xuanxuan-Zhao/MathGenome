import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DualFraming
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Rounding

noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Topology JointTopology.HandleData SmoothManifolds.ModelData
open IndexGeometry.TOP08.Geometry IndexGeometry.TOP08.Surgery
open IndexGeometry.TOP08.Rounding IndexGeometry.TOP08.Atlas
namespace IndexGeometry.TOP08.Reverse
set_option maxHeartbeats 1200000
variable {M : Space} {p q d : ℕ} {A : Datum M p q} {G : Germs A}
  {s : Set (Euclidean d)} {x : s}

def face (A : Datum M p q) (z : domain q p) : Outgoing A :=
  insertFace A ((if h : ‖z.2‖ ≤ 1 then ⟨z.2,h⟩ else center p),z.1)

lemma face_eq (z : domain q p) (hz : z ∈ cut q p) :
    face A z = insertFace A (⟨z.2,hz⟩,z.1) := by
  simp [face,show ‖z.2‖ ≤ 1 from hz]

/-- Near radius one, any second preimage must be in the radial chart by the
embedding property. Its signed radius then contradicts positivity. -/
lemma free_near (G : Germs A) (b : Band q p G.width) (h : b.2.val = 0) :
    ∀ᶠ c in 𝓝 b, 0 < c.2.val → G.radial (c.1.swap,c.2) ∈ exterior A := by
  let z : Foot p q := (b.1.2,edge b.1.1)
  have hn : ∀ᶠ y in 𝓝 z, 1-G.width < ‖y.2.val‖ :=
    (continuous_subtype_val.comp continuous_snd).norm.continuousAt.eventually
      (lt_mem_nhds (by change 1-G.width < ‖b.1.1.val‖
                       rw [mem_sphere_zero_iff_norm.mp b.1.1.property]
                       linarith [G.small.1]))
  rw [A.embedding.nhds_eq_comap] at hn
  obtain ⟨U,hU,hu⟩ := hn
  have hc : Continuous (fun c : Band q p G.width => G.radial (c.1.swap,c.2)) :=
    G.patch.1.continuous.comp (((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_fst)).prodMk continuous_snd)
  have he : G.radial (b.1.swap,b.2) = A.a z :=
    G.agrees _ _ (by simp [h,edge])
  rw [← he] at hU
  filter_upwards [hc.continuousAt.preimage_mem_nhds hU] with c hc'
  rintro hp ⟨w,hw,ew⟩
  have hl : 1-G.width < ‖w.2.val‖ := hu (a := w) (by
    change A.a w ∈ U
    rw [ew]; exact hc')
  change ‖w.2.val‖ < 1 at hw
  obtain ⟨v,hv⟩ := disk_angular w.2 (by linarith [G.small.2])
  let t : Ioo (-G.width) G.width := ⟨‖w.2.val‖-1,by constructor <;> linarith [G.small.1]⟩
  have e := G.patch.1.injective ((G.agrees ((w.1,v),t) w.2 hv).trans ew)
  have : ‖w.2.val‖-1 = c.2.val := congrArg (fun a => a.2.val) e
  linarith

lemma across (G : Germs A) (b : Band q p G.width)
    (hm : 0 < b.2.val → G.radial (b.1.swap,b.2) ∈ exterior A) :
    ∃ u : Outgoing A, corner A G b.1.swap (LevelCharts.bend b.2.val) (outgoingMap A u) ∧
      (radialPoint b ∈ cut q p → u = face A (radialPoint b)) := by
  have hn : ‖(radialPoint b).2‖ = 1+b.2.val :=
    scaled_norm b.1.2 (by linarith [G.small.2,b.2.property.1])
  rcases le_or_gt b.2.val 0 with h|h
  · have hc : radialPoint b ∈ cut q p := hn.le.trans (by linarith)
    refine ⟨face A (radialPoint b),?_,fun _ => rfl⟩
    rw [face_eq _ hc]
    right
    refine ⟨(⟨(radialPoint b).2,hc⟩,edge b.1.1),?_,?_,rfl⟩
    · simp [LevelCharts.bend,min_eq_left h,radialPoint,polar]
    · simp [LevelCharts.bend,max_eq_right h,edge]
  · refine ⟨keep A ⟨_,hm h⟩,Or.inl ⟨b.2,1,?_,?_,rfl⟩,?_⟩
    · simp [LevelCharts.bend,max_eq_left h.le]
    · simp [LevelCharts.bend,min_eq_right h.le]
    · intro hc
      exact False.elim ((show 1 < ‖(radialPoint b).2‖ by linarith).not_ge hc)

/-- Extend a test plot through the rim. The signed radius is the horizontal
coordinate in the half-plane test, even when its absolute value is nonsmooth. -/
lemma forward (G : Germs A) (g : s → domain q p) (hg : Plot (inc ∘ g) x)
    (hx : g x ∈ cut q p) :
    ∃ f : s → Outgoing A, outgoingPlots A G s f x ∧
      ∀ᶠ y in 𝓝 x, g y ∈ cut q p → f y = face A (g y) := by
  classical
  rcases (show ‖(g x).2‖ ≤ 1 from hx).lt_or_eq with h|h
  · let k := fun y => if hy : g y ∈ cut q p then (⟨(g y).2,hy⟩ : D p) else center p
    have he : ∀ᶠ y in 𝓝 x, (k y).val = (g y).2 := by
      filter_upwards [(domain_cont hg).snd.norm.eventually (gt_mem_nhds h)] with y hy
      simp [k,show g y ∈ cut q p from le_of_lt hy]
    refine ⟨face A ∘ g,Or.inr (Or.inl ⟨fun y => (k y,edge (g y).1),?_,?_,?_⟩),
      Eventually.of_forall fun _ _ => rfl⟩
    · change ‖(k x).val‖ < 1
      rwa [he.self_of_nhds]
    · exact hg.comp isOpen_univ trivial (H := fun w => (w.2,w.1)) (by fun_prop)
        (he.mono fun y hy => Prod.ext hy.symm rfl)
    · filter_upwards [(domain_cont hg).snd.norm.eventually (gt_mem_nhds h)] with y hy
      change outgoingMap A (face A (g y)) = block A (k y,edge (g y).1)
      rw [face_eq _ (le_of_lt hy)]
      simp [k,show g y ∈ cut q p from le_of_lt hy,outgoingMap,insertFace,block]
  let b : Band q p G.width := (((g x).1,⟨(g x).2,mem_sphere_zero_iff_norm.mpr h⟩),
    ⟨0,by simp [G.small.1]⟩)
  have hb : radialPoint b = g x := by simp [b,radialPoint,polar]
  let : Nonempty (Band q p G.width) := ⟨b⟩
  let c := Function.invFun (@radialPoint q p G.width) ∘ g
  have hr := radial_open (p := q) (q := p) G.small.2
  have ec : radialPoint ∘ c =ᶠ[𝓝 x] g := by
    filter_upwards [(domain_cont hg).eventually (hr.isOpen_range.eventually_mem ⟨b,hb⟩)]
      with y hy using Function.invFun_eq hy
  have cx : c x = b := hr.injective (ec.eq_of_nhds.trans hb.symm)
  have cc : ContinuousAt c x := hr.isInducing.continuousAt_iff.mpr
    ((domain_cont hg).congr ec.symm)
  have hc : Plot (bandInc ∘ c) x := (radial_plot G.small.2 c).mpr
    (hg.comp isOpen_univ trivial contDiff_id.contDiffOn (ec.symm.fun_comp inc))
  have he : ∀ᶠ y in 𝓝 x, ∃ u : Outgoing A,
      corner A G (c y).1.swap (LevelCharts.bend (c y).2.val) (outgoingMap A u) ∧
      (g y ∈ cut q p → u = face A (g y)) := by
    filter_upwards [cc.eventually (free_near G (c x) (by rw [cx])),ec] with y hy ey
    rw [← show radialPoint (c y) = g y from ey]
    exact across G _ hy
  let : Nonempty (Outgoing A) := ⟨face A (g x)⟩
  obtain ⟨U,hU,hu⟩ := Filter.eventually_iff_exists_mem.mp he
  choose! f hf using hu
  let v := fun y => (c y).2.val
  let t := fun y => if 0 ≤ v y then (0:ℝ) else Real.pi
  have eq (y) : ray |v y| (t y) = (v y,0) ∧ ray |v y| (3/2*t y) = LevelCharts.bend (v y) ∧
      t y ∈ Icc 0 Real.pi := by
    by_cases a : 0 ≤ v y
    · simp [t,a,ray,LevelCharts.bend,Real.pi_pos.le]
    · have l := le_of_not_ge a
      rw [show t y = Real.pi from ite_eq_right a,LevelCharts.ray_end]
      simp [ray,LevelCharts.bend,max_eq_right l,min_eq_left l,abs_of_nonpos l,Real.pi_pos.le]
  refine ⟨f,Or.inr (Or.inr (Or.inr (Or.inl ⟨fun y => (c y).1.swap,fun y => |v y|,t,
    ?_,?_,?_,?_⟩))),eventually_of_mem hU fun y hy => (hf y hy).2⟩
  · exact hc.comp isOpen_univ trivial (H := fun w => (w.2.1,w.1)) (by fun_prop) EventuallyEq.rfl
  · simp [v,cx,b]
  · exact hc.comp isOpen_univ trivial (H := fun w => (w.2.2,(0:ℝ))) (by fun_prop)
      (Eventually.of_forall fun y => (eq y).1.symm)
  · filter_upwards [hU] with y hy
    refine ⟨⟨abs_nonneg _,abs_lt.mpr (c y).2.property⟩,(eq y).2.2,?_⟩
    rw [(eq y).2.1]
    exact (hf y hy).1

lemma corner_read (G : Germs A) (z : RingFace p q) (u : Plane) (hu : box G u)
    (w : D p) (v : S q) (h : corner A G z u (block A (w,edge v))) :
    u.1 = 0 ∧ u.2 ≤ 0 ∧ v = z.2 ∧ w.val = (1+u.2) • z.1.val := by
  rcases h with ⟨r,t,hr,ht,e⟩|⟨a,ha,hb,e⟩
  · obtain ⟨k,_,hk⟩ := (leg_intersection A _ _).mp e.symm
    have hw : w = edge k.1 := congrArg Prod.fst hk
    have h0 : box G (0,0) := by simp [box,G.small.1]
    obtain ⟨hz,he⟩ := corner_cross G (w := (k.1,v)) (u := u) h0 r t (w,edge v) hr ht
      (by simp [hw,edge]) (by simp [edge]) e.symm
    subst u z
    simp [hw,edge]
  · have he := (trace_legs A).2.injective e
    subst a
    have h1 : -1 < u.1 := by linarith [hu.1.1,G.small.2]
    have h2 : -1 < u.2 := by linarith [hu.2.1,G.small.2]
    obtain ⟨e1,ev⟩ := scaled_inj (x := v) (y := z.2) (s := 0) (by norm_num) h1
      (by simpa [edge] using hb)
    have hn := w.property
    change w.val = _ at ha
    rw [ha,scaled_norm _ h2] at hn
    exact ⟨e1.symm,by linarith,ev,ha⟩

/-- Read the ambient disk and sphere coordinates from an outgoing test plot.
The extension only has to recover these coordinates on the inserted face. -/
lemma backward (G : Germs A) (f : s → Outgoing A) (hf : outgoingPlots A G s f x)
    (a : domain q p) (ha : a ∈ cut q p) (ea : f x = face A a) :
    ∃ k : s → ambientSpace q p, Plot k x ∧
      ∀ᶠ y in 𝓝 x, ∀ z ∈ cut q p, f y = face A z → k y = inc z := by
  have ex : (outgoingMap A ∘ f) x = block A (⟨a.2,ha⟩,edge a.1) := by
    rw [Function.comp_apply,ea,face_eq _ ha]; rfl
  rcases hf with ⟨g,safe,_,_,eg⟩|⟨g,_,hg,eg⟩|⟨g,u,hg,_,_,he⟩|⟨g,r,t,hg,_,hp,he⟩|
    ⟨top,g,r,t,_,h0,_,he⟩
  · obtain ⟨w,hw,_⟩ := (leg_intersection A _ _).mp (eg.eq_of_nhds.symm.trans ex)
    exact False.elim (safe (congrArg Prod.snd hw) ⟨w,(congrArg Prod.fst hw).symm⟩)
  · have h : Plot (fun y => ((g y).1.val,(g y).2.val)) x := hg
    refine ⟨fun y => ((g y).2.val,(g y).1.val),
      h.comp isOpen_univ trivial (H := fun w => (w.2,w.1)) (by fun_prop) EventuallyEq.rfl,?_⟩
    filter_upwards [eg] with y hy z hz ey
    rw [Function.comp_apply,ey,face_eq _ hz] at hy
    have e : g y = (⟨z.2,hz⟩,edge z.1) := (trace_legs A).2.injective hy.symm
    rw [e]; rfl
  · exfalso
    have e : edge a.1 = (g x).2 := by
      rcases he.self_of_nhds with ⟨v,_,ev⟩|⟨w,_,ew⟩
      · obtain ⟨b,hb,hb'⟩ := (leg_intersection A _ _).mp (ev.symm.trans ex)
        have eb : g x = b := A.embedding.injective (congrArg Prod.fst hb)
        rw [eb]; exact congrArg Prod.snd hb'
      · exact congrArg Prod.snd ((trace_legs A).2.injective (ex.symm.trans ew))
    rw [← e] at hg
    exact (mem_sphere_zero_iff_norm.mp a.1.property).not_lt hg
  · have h : Plot (fun y => ((g y).1.val,(g y).2.val)) x := hg
    have k : Plot (fun y => ray (r y) (t y)) x := hp
    refine ⟨fun y => ((g y).2.val,(1+(ray (r y) (t y)).1) • (g y).1.val),
      (h.pair k).comp isOpen_univ trivial (H := fun w => (w.1.2,(1+w.2.1) • w.1.1))
        (by fun_prop) EventuallyEq.rfl,?_⟩
    filter_upwards [he] with y hy z hz ey
    have hc := hy.2.2
    rw [Function.comp_apply,ey,face_eq _ hz] at hc
    have bd (b : ℝ) (hb : |b| ≤ 1) : r y * b ∈ Ioo (-G.width) G.width := by
      apply abs_lt.mp
      rw [abs_mul,abs_of_nonneg hy.1.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hy.1.1 hb) hy.1.2
    obtain ⟨e1,e2,ev,ew⟩ := corner_read G (g y) (ray (r y) (3/2*t y))
      ⟨bd _ (Real.abs_cos_le_one _),bd _ (Real.abs_sin_le_one _)⟩ ⟨z.2,hz⟩ z.1 hc
    have e := LevelCharts.signed_ray hy.1.1 hy.2.1 (by simp [e1,abs_of_nonpos e2])
    have es := congrArg (fun w : Plane => w.1+w.2) e
    simp only [LevelCharts.bend,max_add_min,e1,zero_add,add_zero] at es
    exact Prod.ext (congrArg Subtype.val ev.symm) (by rw [es]; exact ew.symm)
  · obtain ⟨v,_,ev⟩ := he.self_of_nhds.2.2
    obtain ⟨w,hw,_⟩ := (leg_intersection A _ _).mp (ev.symm.trans ex)
    have e : G.product.enter (g x,(ray (r x) (1/2*t x)).1) = A.a w :=
      congrArg Prod.fst hw
    simp only [h0,ray,zero_mul,G.product.zero] at e
    exact False.elim ((M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp (A.inside ⟨w,rfl⟩)
      (show A.a w ∈ M.model.boundary M by rw [← G.full,← e]; exact mem_range_self _))

variable (P : Presentation A G)

/-- Test on a full Euclidean neighborhood using normalization in the sphere factor. -/
lemma smooth_extension_at (a : domain q p) (ha : a ∈ cut q p) :
    ∃ F : domain q p → P.N, ContMDiffAt (model q p) P.N.model ∞ F a ∧
      F =ᶠ[𝓝[cut q p] a] P.level ∘ face A := by
  let n := Module.finrank ℝ (ambientSpace q p)
  let J : Euclidean n ≃L[ℝ] ambientSpace q p := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Euclidean,n])
  let S₀ := (univ : Set (Euclidean n))
  let i : domain q p → S₀ := fun w => ⟨J.symm (inc w),trivial⟩
  let g : S₀ → domain q p := normalizeFirst a.1 ∘ J ∘ Subtype.val
  have ei (w) : g (i w) = w := by simp [g,i,normalize_inc]
  have hi : ContMDiffAt (model q p) 𝓘(ℝ,Euclidean n) ∞ (Subtype.val ∘ i) a :=
    J.symm.contDiff.contMDiff.contMDiffAt.comp a (smooth_inc q p a)
  have ci : ContinuousAt i a := IsInducing.subtypeVal.continuousAt_iff.mpr hi.continuousAt
  have hj : Plot (J ∘ Subtype.val) (i a) :=
    ⟨univ,isOpen_univ,trivial,J,J.contDiff.contDiffOn,EventuallyEq.rfl⟩
  have hg : Plot (inc ∘ g) (i a) := by
    apply plot_comp_near hj (H := inc ∘ normalizeFirst (q := p) a.1) _ EventuallyEq.rfl
    have hn : (J (i a).val).1 ≠ 0 := by simp only [i,J.apply_symm_apply]; exact inc_ne _
    filter_upwards [continuous_fst.continuousAt.eventually_ne hn] with w hw
    exact ((smooth_inc q p _).comp w (smooth_normalize a.1 hw)).contDiffAt
  obtain ⟨f,hf,ef⟩ := forward G g hg (by rwa [ei])
  have hc := (P.levelAtlas _ n S₀ f (i a) rfl).mp hf
  refine ⟨P.level ∘ f ∘ i,contMDiffAt_iff_target.mpr ⟨hc.1.comp ci,?_⟩,?_⟩
  · obtain ⟨U,ho,hu,H,hd,he⟩ := plotChart hc
    apply ((hd.contDiffAt (ho.mem_nhds hu)).contMDiffAt.comp a hi).congr_of_eventuallyEq
    exact (ci.eventually he).mono fun _ h => h.symm
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (ci.eventually ef),self_mem_nhdsWithin] with w hw h
    change g (i w) ∈ cut q p → f (i w) = face A (g (i w)) at hw
    rw [ei] at hw
    exact congrArg P.level (hw h)

/-- Apply the coordinate recovery to the inverse chart of the actual outgoing
manifold, then normalize to obtain a smooth left inverse along the cut. -/
lemma left_inverse_at (a : domain q p) (ha : a ∈ cut q p)
    (F : domain q p → P.N) (hf : ContMDiffAt (model q p) P.N.model ∞ F a)
    (he : F =ᶠ[𝓝[cut q p] a] P.level ∘ face A) :
    ∃ L : P.N → domain q p, ContMDiffAt P.N.model (model q p) ∞ L (F a) ∧
      L ∘ F =ᶠ[𝓝[cut q p] a] id := by
  let e := extChartAt P.N.model (F a)
  let T := range P.N.model
  let j : P.N → T := fun y => ⟨e y,mem_range_self _⟩
  let x := j (F a)
  let g : T → P.N := e.symm ∘ Subtype.val
  have ex : g x = F a := e.left_inv (mem_extChartAt_source _)
  have cg : ContinuousAt g x :=
    (continuousAt_extChartAt_symm (I := P.N.model) (F a)).comp (x := x)
      continuous_subtype_val.continuousAt
  have hg : charts P.N.presentation T g x := by
    apply chartPlot cg
    rw [ex]
    refine ⟨univ,isOpen_univ,trivial,id,contDiff_id.contDiffOn,?_⟩
    have ht : ∀ᶠ y in 𝓝 x, y.val ∈ e.target :=
      (tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
        Eventually.of_forall fun y : T => y.property⟩ : Tendsto Subtype.val (𝓝 x) (𝓝[T] x.val))
        (extChartAt_target_mem_nhdsWithin (F a))
    filter_upwards [ht] with y hy using (e.right_inv hy).symm
  let f := P.level.symm ∘ g
  have h : outgoingPlots A G T f x := by
    apply (P.levelAtlas _ _ T f x rfl).mpr
    simpa [f,Function.comp_def] using hg
  have ea : f x = face A a := by
    simp only [f,Function.comp_apply,ex,he.eq_of_nhdsWithin ha,P.level.symm_apply_apply]
  obtain ⟨k,⟨U,ho,hu,H,hd,ek⟩,hk⟩ := backward G f h a ha ea
  have h0 : H (e (F a)) = inc a := (show H x.val = k x from ek.eq_of_nhds).trans
    (hk.self_of_nhds a ha ea)
  refine ⟨normalizeFirst a.1 ∘ H ∘ e,?_,?_⟩
  · have hn : (H (e (F a))).1 ≠ 0 := by rw [h0]; exact inc_ne _
    have hh : ContDiffAt ℝ ∞ H (e (F a)) := hd.contDiffAt (ho.mem_nhds hu)
    have hc : ContMDiffAt P.N.model 𝓘(ℝ,ambientSpace q p) ∞ (H ∘ e) (F a) :=
      hh.contMDiffAt.comp (F a) (contMDiffAt_extChartAt (I := P.N.model) (x := F a))
    exact (smooth_normalize a.1 hn).comp (F a) hc
  · have cj : ContinuousAt j (F a) :=
      IsInducing.subtypeVal.continuousAt_iff.mpr (continuousAt_extChartAt _)
    have ht : Tendsto (j ∘ F) (𝓝[cut q p] a) (𝓝 x) :=
      (cj.comp hf.continuousAt).continuousWithinAt
    have hs : ∀ᶠ w in 𝓝 a, F w ∈ e.source :=
      hf.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (F a))
    filter_upwards [ht.eventually ek,ht.eventually hk,he,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds hs] with w ew hw hw' hwc hs'
    have fw : f (j (F w)) = face A w := by
      change P.level.symm (e.symm (e (F w))) = _
      rw [e.left_inv hs',hw',Function.comp_apply,P.level.symm_apply_apply]
    have eH : H (e (F w)) = inc w :=
      (show H (e (F w)) = k (j (F w)) from ew).trans (hw w hwc fw)
    exact (congrArg (normalizeFirst a.1) eH).trans (normalize_inc _ _)

/-- Differentiate the left inverse identity within the closed disk. Uniqueness
of the derivative there recovers the full derivative of the extension. -/
lemma full_rank (a : domain q p) (ha : a ∈ cut q p)
    (F : domain q p → P.N) (hf : ContMDiffAt (model q p) P.N.model ∞ F a)
    (he : F =ᶠ[𝓝[cut q p] a] P.level ∘ face A) :
    Function.Bijective (mfderiv (model q p) P.N.model F a) := by
  obtain ⟨L,hl,el⟩ := left_inverse_at P a ha F hf he
  have hu := cut_unique q p a ha
  have eq := el.mfderivWithin_eq_of_mem (I := model q p) (I' := model q p) ha
  rw [mfderivWithin_eq_mfderiv hu ((hl.comp a hf).mdifferentiableAt (by simp)),
    mfderivWithin_eq_mfderiv hu mdifferentiableAt_id,mfderiv_id,
    mfderiv_comp a (hl.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))] at eq
  have hin : Function.Injective (mfderiv (model q p) P.N.model F a) := by
    intro u v e
    apply (tangentSpaceCast (model q p) (id a) ((L ∘ F) a)).injective
    have hu' := DFunLike.congr_fun eq u
    have hv' := DFunLike.congr_fun eq v
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hu' hv'
    rw [e] at hu'
    exact hu'.symm.trans hv'
  refine ⟨hin,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv (model q p) P.N.model F a).toLinearMap) ?_).mp hin⟩
  change Module.finrank ℝ (V q × V (p+1)) = Module.finrank ℝ (Euclidean P.N.dim)
  simp [V,Euclidean,Module.finrank_prod,P.levelDim,A.dim]
  omega

def foot (z : Foot q p) := P.level (insertFace A z.swap)

lemma regular (z : domain q p) (hz : z ∈ cut q p) :
    let f := Surgery.extend (M := P.N) (foot P)
    P.N.model.IsInteriorPoint (f z) ∧
    ContMDiffWithinAt (model q p) P.N.model ∞ f (cut q p) z ∧
    Function.Bijective (differential (M := P.N) (foot P) z) := by
  obtain ⟨F,hF,e⟩ := smooth_extension_at P z hz
  have hr := full_rank P z hz F hF e
  have hd := hF.mdifferentiableAt (by simp)
  let f := Surgery.extend (M := P.N) (foot P)
  have he : f =ᶠ[𝓝[cut q p] z] F := e.symm
  refine ⟨?_,hF.contMDiffWithinAt.congr_of_eventuallyEq_of_mem he hz,?_⟩
  · change P.N.model.IsInteriorPoint (f z)
    rw [he.eq_of_nhdsWithin hz]
    exact hd.isInteriorPoint_of_surjective_mfderiv hr.2 BoundarylessManifold.isInteriorPoint
  · change Function.Bijective (mfderivWithin (model q p) P.N.model f (cut q p) z)
    rw [he.mfderivWithin_eq_of_mem hz,mfderivWithin_eq_mfderiv (cut_unique q p z hz) hd]
    exact (tangentSpaceCast P.N.model (F z) (f z)).bijective.comp hr

end IndexGeometry.TOP08.Reverse

namespace IndexGeometry.TOP08.Surgery
open Reverse

theorem dualFraming : dualFramingType := by
  intro M p q A G P
  have ins : IsClosedEmbedding (insertFace A) :=
    IsClosedEmbedding.of_comp (outgoing_closed A).isEmbedding
      ((trace_legs A).2.comp (IsClosedEmbedding.id.prodMap (edge_closed q)))
  refine ⟨⟨by rw [P.levelDim,A.dim]; omega,foot P,?_,
    P.level.isEmbedding.comp (ins.isEmbedding.comp (Homeomorph.prodComm _ _).isEmbedding),
    fun z hz => (regular P z hz).2.1,fun z hz => (regular P z hz).2.2⟩,rfl⟩
  rintro _ ⟨z,rfl⟩
  have h := (regular P (z.1,z.2.val) z.2.property).1
  simp only [Surgery.extend,dite_eq_left z.2.property] at h
  exact h

end IndexGeometry.TOP08.Surgery
