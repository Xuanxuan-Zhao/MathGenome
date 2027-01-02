import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.RoundingLevelCharts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RoundingCollarTransfer
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceAtlas

noncomputable section
open scoped Manifold ContDiff Topology
open Set Topology Filter JointTopology.HandleData SmoothManifolds.ModelData
open SmoothManifolds.BoundaryData JointTopology.DGlue
open JointTopology.Surgery.TraceCharts.Prepared
open IndexGeometry.TOP08.Geometry IndexGeometry.TOP08.Surgery
namespace IndexGeometry.TOP08.LevelCharts
variable {M : Space} {p q d : ℕ} {A : Datum M p q} (G : Germs A)
variable {s : Set (Euclidean d)} {x : s}
set_option maxHeartbeats 1000000
open JointTopology.Surgery.TraceCharts (Good)
open JointTopology.Surgery.TraceCharts (goodPair)

def boundarySet : Set (Outgoing A) :=
  {b | ∃ y : G.B, outgoingMap A b = cylinder A (G.side.incl y,1)}

structure Facts : Prop where
  free : ∀ z, 0 < z.2.val → G.radial z ∉ range A.a
  inside : ∀ z, G.radial z ∈ M.model.interior M
  cyl : IsClosedEmbedding (cylinder A)
  blk : IsClosedEmbedding (block A)
  out : IsClosedEmbedding (outgoingMap A)
  meet : ∀ x y, cylinder A x = block A y ↔
    ∃ z : Foot p q, x = (A.a z,1) ∧ y = (edge z.1,z.2)
  cs : CollarTransfer.CylinderCases G
  single : ∀ {z u b c}, corner A G z u b → corner A G z u c → b = c
  graph : ∀ z (u : Plane), (u.1 ∈ Ioo (-G.width) G.width ∧ u.2 ∈ Ioo (-G.width) G.width) →
      ∀ b, corner A G z u b → (b ∈ range (outgoingMap A) ↔ u.1-u.2 = |u.1+u.2|)

def bend (a : ℝ) : Plane := (max a 0,min a 0)

lemma on_graph (u : Plane) (h : u.1-u.2 = |u.1+u.2|) :
    bend (u.1+u.2) = u := by
  rcases le_total 0 (u.1+u.2) with e|e
  · rw [abs_of_nonneg e] at h
    exact Prod.ext (by simp only [bend,max_eq_left e]; linarith)
      (by simp only [bend,min_eq_right e]; linarith)
  · rw [abs_of_nonpos e] at h
    exact Prod.ext (by simp only [bend,max_eq_right e]; linarith)
      (by simp only [bend,min_eq_left e]; linarith)

abbrev Band (p q : ℕ) (r : ℝ) := RingFace p q × Ioo (-r) r
variable {G} {r : ℝ}

lemma band_open (H : Facts G) (hr : 0 < r) (hw : r < G.width)
    (j : RingFace p q × Region r → Trace A) (hj : IsOpenEmbedding j)
    (hj' : ∀ x, corner A G x.1 x.2.val (j x)) :
    ∃ i : Band p q r → Outgoing A, IsOpenEmbedding i ∧
      ∀ z, corner A G z.1 (bend z.2.val) (outgoingMap A (i z)) := by
  let b : Ioo (-r) r → Region r := fun t => ⟨bend t.val,by
    rcases le_total 0 t.val with h|h
    · simp [bend,max_eq_left h,min_eq_right h,abs_of_nonneg h,t.property.2,hr]
    · simp [bend,max_eq_right h,min_eq_left h,abs_of_nonpos h,neg_lt.mpr t.property.1,hr]⟩
  have hb : IsEmbedding b := by
    apply (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    apply IsEmbedding.of_comp (g := fun u : Plane => u.1+u.2)
    · change Continuous (fun t : Ioo (-r) r => bend t.val)
      unfold bend
      fun_prop
    · fun_prop
    · convert (IsEmbedding.subtypeVal (p := fun a : ℝ => a ∈ Ioo (-r) r)) using 1
      funext t
      exact (max_add_min t.val 0).trans (add_zero _)
  let k := Prod.map (id : RingFace p q → _) b
  have box (u : Region r) : u.val.1 ∈ Ioo (-G.width) G.width ∧ u.val.2 ∈ Ioo (-G.width) G.width :=
    ⟨abs_lt.mp (u.property.1.trans hw),abs_lt.mp (u.property.2.1.trans hw)⟩
  have hit (z : Band p q r) : j (k z) ∈ range (outgoingMap A) := by
    apply (H.graph _ _ (box _) _ (hj' (k z))).mpr
    change max z.2.val 0 - min z.2.val 0 = |max z.2.val 0 + min z.2.val 0|
    rcases le_total 0 z.2.val with h|h
    · simp [max_eq_left h,min_eq_right h,abs_of_nonneg h]
    · simp [max_eq_right h,min_eq_left h,abs_of_nonpos h]
  choose i hi using hit
  refine ⟨i,⟨H.out.isEmbedding.of_comp_iff.mp ?_,?_⟩,fun z => ?_⟩
  · rw [show outgoingMap A ∘ i = j ∘ k from funext hi]
    exact hj.isEmbedding.comp (IsEmbedding.id.prodMap hb)
  · have eq : range i = outgoingMap A ⁻¹' range j := by
      ext y
      constructor
      · rintro ⟨z,rfl⟩
        exact ⟨_,(hi z).symm⟩
      rintro ⟨⟨z,u⟩,e⟩
      have h := (H.graph _ _ (box u) _ (hj' (z,u))).mp ⟨y,e.symm⟩
      have hu := on_graph u.val h
      have hv : u.val.1+u.val.2 ∈ Ioo (-r) r := by
        have a := (abs_lt.mp u.property.1).2
        have c := (abs_lt.mp u.property.2.1).1
        have l := congrArg Prod.fst hu
        have m := congrArg Prod.snd hu
        change max _ _ = _ at l
        change min _ _ = _ at m
        exact ⟨lt_of_lt_of_le c (m.symm.trans_le (min_le_left _ _)),
          lt_of_le_of_lt ((le_max_left _ _).trans_eq l) a⟩
      let w : Band p q r := (z,⟨_,hv⟩)
      refine ⟨w,H.out.injective ((hi w).trans ?_)⟩
      exact (congrArg j (show k w = (z,u) from Prod.ext rfl (Subtype.ext hu))).trans e
    rw [eq]
    exact hj.isOpen_range.preimage H.out.continuous
  · rw [hi]
    exact hj' (k z)

lemma ray_end (a : ℝ) :
    ray a (3/2 * Real.pi) = (0,-a) := by
  rw [show (3:ℝ)/2 * Real.pi = Real.pi + Real.pi/2 by ring]
  simp [ray,Real.cos_add,Real.sin_add]

lemma signed_ray {a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc 0 Real.pi)
    (he : (ray a (3/2*t)).1 - (ray a (3/2*t)).2 =
      |(ray a (3/2*t)).1 + (ray a (3/2*t)).2|) :
    bend (ray a t).1 = ray a (3/2*t) := by
  rcases ha.eq_or_lt with h|h
  · simp [← h,ray,bend]
  rcases ht.1.eq_or_lt with e|e
  · simp [← e,ray,bend,max_eq_left ha,min_eq_right ha]
  rcases ht.2.eq_or_lt with l|l
  · rw [l,ray_end]
    simp [ray,bend,max_eq_right (neg_nonpos.mpr ha),min_eq_left (neg_nonpos.mpr ha)]
  exfalso
  have hb := on_graph _ he
  have c := congrArg Prod.fst hb
  have s := congrArg Prod.snd hb
  simp only [bend,ray] at c s
  rcases lt_or_ge (3/2*t) Real.pi with m|m
  · exact (mul_pos h (Real.sin_pos_of_pos_of_lt_pi (by linarith) m)).not_ge
      (s ▸ min_le_right _ _ : a * Real.sin (3/2*t) ≤ 0)
  · exact (mul_neg_of_pos_of_neg h (Real.cos_neg_of_pi_div_two_lt_of_lt
      (by linarith [Real.pi_pos]) (by linarith))).not_ge
      (c ▸ le_max_right _ _ : 0 ≤ a * Real.cos (3/2*t))

structure Ribbon (G : Germs A) (r : ℝ) where
  pos : 0 < r
  small : r < G.width
  i : Band p q r → Outgoing A
  emb : IsOpenEmbedding i
  relation : ∀ z, corner A G z.1 (bend z.2.val) (outgoingMap A (i z))

def coords (z : Band p q r) := (z.1.1.val,z.1.2.val,z.2.val)
variable (H : Facts G) (R : Ribbon G r)

include H in
lemma read_sector {f : s → Outgoing A}
    (h : sector (ambient (fun z => (z.1.val,z.2.val))) (3/2) G.width (corner A G)
      s (outgoingMap A ∘ f) x) :
    ∃ g : s → Band p q r, (g x).2.val = 0 ∧ Good x (coords ∘ g) ∧
      f =ᶠ[𝓝 x] R.i ∘ g := by
  classical
  obtain ⟨z,a,t,hz,ha,hp,he⟩ := h
  let v := fun y => (ray (a y) (t y)).1
  have hv : Good x v := germFst (f := fun y => ray (a y) (t y)) hp
  have h0 : v x = 0 := by simp [v,ray,ha]
  have hx : v x ∈ Ioo (-r) r := by simp [h0,R.pos]
  let w := fun y => if h : v y ∈ Ioo (-r) r then (⟨v y,h⟩ : Ioo (-r) r) else ⟨v x,hx⟩
  have ew : ∀ᶠ y in 𝓝 x, (w y).val = v y := by
    filter_upwards [(germContinuous hv).eventually (isOpen_Ioo.eventually_mem hx)] with y hy
    simp only [w,dite_eq_left hy]
  have hw : Good x (fun y => (w y).val) := germChange (EventuallyEq.symm ew) hv
  have hpair : Good x (fun y => ((z y).1.val,(z y).2.val)) := hz
  refine ⟨fun y => (z y,w y),ew.self_of_nhds.trans h0,
    germPair (germFst hpair) (germPair (germSnd hpair) hw),?_⟩
  filter_upwards [ew,he] with y hy h
  have bd (b : ℝ) (hb : |b| ≤ 1) : a y * b ∈ Ioo (-G.width) G.width := by
    apply abs_lt.mp
    rw [abs_mul,abs_of_nonneg h.1.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_right h.1.1 hb) h.1.2
  have hg := (H.graph _ _ ⟨bd _ (Real.abs_cos_le_one _),bd _ (Real.abs_sin_le_one _)⟩
    _ h.2.2).mp ⟨f y,rfl⟩
  apply H.out.injective
  apply H.single h.2.2
  rw [← signed_ray h.1.1 h.2.1 hg,← show (w y).val = (ray (a y) (t y)).1 from hy]
  exact R.relation (z y,w y)

lemma write_sector (g : s → Band p q r) (h0 : (g x).2.val = 0)
    (h : Good x (coords ∘ g)) : outgoingPlots A G s (R.i ∘ g) x := by
  let v := fun y => (g y).2.val
  let t := fun y => if 0 ≤ v y then (0:ℝ) else Real.pi
  have eq (y) : ray |v y| (t y) = (v y,0) ∧ ray |v y| (3/2*t y) = bend (v y) ∧
      t y ∈ Icc 0 Real.pi := by
    by_cases a : 0 ≤ v y
    · simp [t,a,ray,bend,Real.pi_pos.le]
    · have b := le_of_not_ge a
      rw [show t y = Real.pi from ite_eq_right a,ray_end]
      simp [ray,bend,max_eq_right b,min_eq_left b,abs_of_nonpos b,Real.pi_pos.le]
  have hv : Good x v := germSnd (germSnd h)
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨Prod.fst ∘ g,fun y => |v y|,t,
    germPair (germFst h) (germFst (germSnd h)),abs_eq_zero.mpr h0,?_,?_⟩)))
  · exact germChange (Eventually.of_forall fun y => (eq y).1.symm)
      (germMap hv (fun a => (a,(0:ℝ))) (by fun_prop))
  · filter_upwards with y
    refine ⟨⟨abs_nonneg _,(abs_lt.mpr (g y).2.property).trans R.small⟩,(eq y).2.2,?_⟩
    rw [(eq y).2.1]
    exact R.relation _

lemma band_cont {g : s → Band p q r} (h : Good x (coords ∘ g)) : ContinuousAt g x :=
  ((IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous (germFst h))).prodMk_nhds
    (IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous (germFst (germSnd h))))).prodMk_nhds
    (IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous (germSnd (germSnd h))))

include H in
lemma top_info {b : Outgoing A} {u : M × unitInterval}
    (e : outgoingMap A b = cylinder A u) : u.2 = 1 ∧ u.1 ∈ exterior A := by
  induction b using Quot.inductionOn with
  | h b =>
    rcases b with y|⟨v,w⟩
    · rw [← H.cyl.injective (show cylinder A (y.val,1) = cylinder A u from e)]
      exact ⟨rfl,y.property⟩
    · obtain ⟨z,hu,hz⟩ := (H.meet u (v,edge w)).mp e.symm
      subst u
      refine ⟨rfl,?_⟩
      rintro ⟨a,ha,ea⟩
      have az := A.embedding.injective ea
      subst a
      have h : edge w = z.2 := congrArg Prod.snd hz
      change ‖z.2.val‖ < 1 at ha
      rw [← h] at ha
      exact (mem_sphere_zero_iff_norm.mp w.property).not_lt ha

include H in
lemma no_meet {u : M × unitInterval} {v : D p × D q}
    (hv : ‖v.1.val‖ < 1) (e : cylinder A u = block A v) : False := by
  obtain ⟨z,_,rfl⟩ := (H.meet _ _).mp e
  exact (mem_sphere_zero_iff_norm.mp z.1.property).not_lt hv

include H in
lemma vertex (z : RingFace p q) {b : Trace A} (h : corner A G z (0,0) b) :
    b = cylinder A (A.a (z.1,edge z.2),1) := by
  apply H.single h
  apply Or.inr
  refine ⟨(edge z.1,edge z.2),by simp [edge],by simp [edge],?_⟩
  exact (H.meet _ _).mpr ⟨(z.1,edge z.2),rfl,rfl⟩

include H R in
lemma split_plot {f : s → Outgoing A} (h : outgoingPlots A G s f x) :
    (ContinuousAt f x ∧ ∃ m : M, m ∉ range A.a ∧ outgoingMap A (f x) = cylinder A (m,1)) ∨
    newSmooth A s (outgoingMap A ∘ f) x ∨
    ∃ g : s → Band p q r, (g x).2.val = 0 ∧ Good x (coords ∘ g) ∧ f =ᶠ[𝓝 x] R.i ∘ g := by
  rcases h with ⟨g,safe,_,hg,eg⟩|h|⟨g,u,hg,hu,_,he⟩|h|⟨top,g,a,t,hg,h0,hp,he⟩
  · have ht := (top_info H (b := f x) (u := g x) eg.eq_of_nhds).1
    have hc : ContinuousAt (Prod.snd ∘ g) x :=
      IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous (f := fun y => (g y).2.val) hg.2)
    exact Or.inl ⟨H.out.isInducing.continuousAt_iff.mpr
      ((H.cyl.continuous.continuousAt.comp (hg.1.1.prodMk_nhds hc)).congr eg.symm),
      (g x).1,safe ht,by rw [← ht]; exact eg.eq_of_nhds⟩
  · exact Or.inr (Or.inl h)
  · have e : outgoingMap A (f x) = cylinder A (A.a (g x),1) := by
      rcases he.self_of_nhds with ⟨v,_,e⟩|⟨w,hw,e⟩
      · rw [show v = 1 from (top_info H (b := f x) (u := (A.a (g x),v)) e).1] at e
        exact e
      · have ew : w = edge (g x).1 := Subtype.ext (by simpa [hu,edge] using hw)
        exact e.trans ((H.meet _ (w,(g x).2)).mpr ⟨g x,rfl,Prod.ext ew rfl⟩).symm
    exact False.elim ((top_info H e).2 ⟨g x,hg,rfl⟩)
  · exact Or.inr (Or.inr (read_sector H R h))
  · have eq : ∀ᶠ y in 𝓝 x, a y ∈ Ico 0 G.product.width ∧
        (ray (a y) (t y)).1 = a y ∧
        outgoingMap A (f y) = cylinder A (G.product.enter (g y,a y),1) := by
      obtain ⟨v,hv,ev⟩ := he.self_of_nhds.2.2
      have ev1 : v = 1 := (top_info H (b := f x) (u := (_,v)) ev).1
      cases top
      · simp [ev1,ray,h0] at hv
      filter_upwards [he] with y hy
      obtain ⟨w,hw,ew⟩ := hy.2.2
      have ew1 : w = 1 := (top_info H (b := f y) (u := (_,w)) ew).1
      rw [ew1] at hw ew
      have hh := CollarTransfer.half_ray_horizontal hy.2.1
        (show (ray (a y) (1/2*t y)).2 = 0 from sub_eq_self.mp hw.symm)
      rw [hh.1.trans hh.2] at ew
      exact ⟨⟨hy.1.1,(lt_min_iff.mp hy.1.2).1⟩,hh.2,ew⟩
    have ca : ContinuousAt a x := (germContinuous (germFst
      (f := fun y => ray (a y) (t y)) hp)).congr (eq.mono fun _ h => h.2.1)
    have ce : ContinuousAt (fun y => G.product.enter (g y,a y)) x :=
      (G.product.smooth.continuousOn _ eq.self_of_nhds.1).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hg.1.prodMk_nhds ca,eq.mono fun _ h => h.1⟩)
    have ex := eq.self_of_nhds.2.2
    rw [h0,G.product.zero] at ex
    refine Or.inl ⟨H.out.isInducing.continuousAt_iff.mpr
      ((H.cyl.continuous.continuousAt.comp (ce.prodMk_nhds continuousAt_const)).congr
        (eq.mono fun _ h => h.2.2.symm)),_,?_,ex⟩
    intro ha
    exact (M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp (A.inside ha)
      (show G.side.incl (g x) ∈ M.model.boundary M by rw [← G.full]; exact mem_range_self _)

include H R in
lemma plot_cont {f : s → Outgoing A} (h : outgoingPlots A G s f x) : ContinuousAt f x := by
  rcases split_plot H R h with h|⟨g,_,hg,eg⟩|⟨g,_,hg,eg⟩
  · exact h.1
  · change Good x (fun y => ((g y).1.val,(g y).2.val)) at hg
    have hc : ContinuousAt g x :=
      (IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous (germFst hg))).prodMk_nhds
        (IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous (germSnd hg)))
    exact H.out.isInducing.continuousAt_iff.mpr
      ((H.blk.continuous.continuousAt.comp hc).congr eg.symm)
  · exact (R.emb.continuous.continuousAt.comp (band_cont hg)).congr eg.symm

lemma plot_congr {f g : s → Trace A} (e : f =ᶠ[𝓝 x] g) (h : tracePlots A G s f x) :
    tracePlots A G s g x := by
  rcases h with ⟨u,a,b,c,h⟩|⟨u,a,b,h⟩|⟨u,v,a,b,c,h⟩|⟨z,u,v,a,b,c,h⟩|⟨t,z,u,v,a,b,c,h⟩
  · exact Or.inl ⟨u,a,b,c,e.symm.trans h⟩
  · exact Or.inr (Or.inl ⟨u,a,b,e.symm.trans h⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨u,v,a,b,c,?_⟩))
    filter_upwards [h,e] with y hy ey using ey ▸ hy
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨z,u,v,a,b,c,?_⟩)))
    filter_upwards [h,e] with y hy ey using ey ▸ hy
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨t,z,u,v,a,b,c,?_⟩)))
    filter_upwards [h,e] with y hy ey using ey ▸ hy

lemma move {f g : s → Outgoing A} (e : f =ᶠ[𝓝 x] g) (h : outgoingPlots A G s f x) :
    outgoingPlots A G s g x :=
  plot_congr (e.fun_comp (outgoingMap A)) h

variable {Z : Type} [TopologicalSpace Z]

include H R in
lemma push {i : Z → Outgoing A} (hi : IsOpenEmbedding i) {z : Z}
    {Q : Plots Z} (test : ∀ {d} (s : Set (Euclidean d)) (f : s → Z) (x : s),
      Q s f x ↔ outgoingPlots A G s (i ∘ f) x)
    (h : MarkedAt (p+q+1) Q (i ⁻¹' boundarySet G) z) :
    MarkedAt (p+q+1) (outgoingPlots A G) (boundarySet G) (i z) := by
  let : Nonempty Z := ⟨z⟩
  let e := hi.toOpenPartialHomeomorph
  obtain ⟨c,hc,ht,hb⟩ := h
  have hz : z ∈ e.source := mem_univ _
  refine ⟨e.symm.trans c,⟨e.map_source hz,?_⟩,?_,?_⟩
  · change e.symm (e z) ∈ c.source
    rwa [e.left_inv hz]
  · intro m s f x hx
    have hs : f x ∈ e.target := hx.1
    have hg : e.symm (f x) ∈ c.source := hx.2
    have eq (hf : ContinuousAt f x) : f =ᶠ[𝓝 x] i ∘ e.symm ∘ f :=
      (hf.eventually (e.open_target.eventually_mem hs)).mono fun _ hy => (e.right_inv hy).symm
    constructor
    · intro hf
      have ct := plot_cont H R hf
      exact ⟨ct,((ht s _ x hg).mp ((test s _ x).mpr (move (eq ct) hf))).2⟩
    · rintro ⟨ct,ha⟩
      exact move (eq ct).symm ((test s _ x).mp ((ht s _ x hg).mpr
        ⟨(e.symm.continuousAt hs).comp ct,ha⟩))
  · intro y hy
    have eq : i (e.symm y) = y := e.right_inv hy.1
    have h := hb (e.symm y) hy.2
    rwa [mem_preimage,eq] at h

lemma fromSpace {n : ℕ} (dim : M.dim = n+1) (y : M) :
    MarkedAt (n+1) (charts M.presentation) (M.model.boundary M) y := by
  rw [Atlas.boundary M]
  suffices ∀ {k : ℕ} {a : SmoothManifolds.ModelKind}
      (T : JointTopology.Manifold k a M), k = n+1 →
      MarkedAt (n+1) (charts T) (JointTopology.boundary T) y from this M.presentation dim
  intro k a T e
  subst k
  obtain ⟨c,hc,ht,hb,_⟩ := JointTopology.DGlue.standard T y
  exact ⟨c,hc,ht,hb⟩

include H R in
lemma viaSpace {i : Z → Outgoing A} (hi : IsOpenEmbedding i)
    {k : Z → M} (hk : IsOpenEmbedding k)
    (bd : ∀ z, i z ∈ boundarySet G ↔ k z ∈ M.model.boundary M)
    (test : ∀ {d} (s : Set (Euclidean d)) (f : s → Z) (x : s),
      charts M.presentation s (k ∘ f) x ↔ outgoingPlots A G s (i ∘ f) x)
    (z : Z) : MarkedAt (p+q+1) (outgoingPlots A G) (boundarySet G) (i z) := by
  apply push H R hi (Q := fun s f x => charts M.presentation s (k ∘ f) x) test
  let : Nonempty Z := ⟨z⟩
  let e := hk.toOpenPartialHomeomorph
  obtain ⟨c,hc,ht,hb⟩ := fromSpace (M := M) (n := p+q) (by rw [A.dim,Nat.add_assoc]) (k z)
  refine ⟨e.trans c,⟨mem_univ _,hc⟩,?_,fun y hy => (bd y).trans (hb _ hy.2)⟩
  intro m s f x hx
  exact (ht s (k ∘ f) x hx.2).trans (and_congr_left' hk.isInducing.continuousAt_iff.symm)

lemma ribbon_zero (z : Band p q r) (hz : z.2.val = 0) (H : Facts G) :
    outgoingMap A (R.i z) = cylinder A (A.a (z.1.1,edge z.1.2),1) := by
  apply vertex H
  simpa [hz,bend] using R.relation z

def old (A : Datum M p q) (y : ↥(range A.a)ᶜ) : Outgoing A :=
  keep A ⟨y.val,by rintro ⟨z,_,e⟩; exact y.property ⟨z,e⟩⟩

include H R in
lemma old_chart (y : ↥(range A.a)ᶜ) :
    MarkedAt (p+q+1) (outgoingPlots A G) (boundarySet G) (old A y) := by
  have ho : IsOpenEmbedding (old A) := by
    refine ⟨H.out.isEmbedding.of_comp_iff.mp (H.cyl.isEmbedding.comp
      ((isEmbedding_graph (continuous_const (y := (1 : unitInterval)))).comp
        IsEmbedding.subtypeVal)),?_⟩
    have eq : range (old A) = outgoingMap A ⁻¹' (range (block A))ᶜ := by
      ext b
      constructor
      · rintro ⟨u,rfl⟩ ⟨z,ez⟩
        obtain ⟨w,ew,_⟩ := (H.meet (u.val,1) z).mp ez.symm
        exact u.property ⟨w,(congrArg Prod.fst ew).symm⟩
      intro h
      induction b using Quot.inductionOn with
      | h b =>
        rcases b with u|z
        · have safe : u.val ∉ range A.a := by
            rintro ⟨w,e⟩
            exact h ⟨(edge w.1,w.2),((H.meet (u.val,1) _).mpr
              ⟨w,Prod.ext e.symm rfl,rfl⟩).symm⟩
          exact ⟨⟨u.val,safe⟩,rfl⟩
        · exact False.elim (h ⟨(z.1,edge z.2),rfl⟩)
    rw [eq]
    exact H.blk.isClosed_range.isOpen_compl.preimage H.out.continuous
  have cl : IsClosed (range A.a) := by
    let : CompactSpace (D q) := isCompact_iff_compactSpace.mp (by
      change IsCompact {v : V (q+1) | ‖v‖ ≤ 1}
      simpa [Metric.closedBall,dist_zero_right] using isCompact_closedBall (0 : V (q+1)) 1)
    exact (isCompact_range A.embedding.continuous).isClosed
  refine viaSpace H R ho cl.isOpen_compl.isOpenEmbedding_subtypeVal ?_ ?_ y
  · intro z
    rw [← G.full]
    exact ⟨by
      rintro ⟨w,e⟩
      exact ⟨w,(congrArg Prod.fst (H.cyl.injective
        (show cylinder A (z.val,1) = cylinder A (G.side.incl w,1) from e))).symm⟩,
      by rintro ⟨w,e⟩; exact ⟨w,congrArg (fun m => cylinder A (m,1)) e.symm⟩⟩
  · intro n s f x
    exact CollarTransfer.topSlice G H.cyl H.cs s (Subtype.val ∘ f) x (f x).property

abbrev Ball (p : ℕ) := {u : V (p+1) // ‖u‖ < 1}
def closedPoint (u : Ball p) : D p := ⟨u.val,u.property.le⟩
def fresh (A : Datum M p q) (z : Ball p × S q) := insertFace A (closedPoint z.1,z.2)

include H R in
lemma new_test (g : s → D p × D q) (hg : ‖(g x).1.val‖ < 1)
    (f : s → Outgoing A) (e : outgoingMap A ∘ f =ᶠ[𝓝 x] block A ∘ g) :
    outgoingPlots A G s f x ↔ Good x (fun y => ((g y).1.val,(g y).2.val)) := by
  constructor
  · intro hf
    rcases split_plot H R hf with ⟨_,m,_,hm⟩|⟨u,_,hu,eu⟩|⟨u,h0,_,eu⟩
    · exact False.elim (no_meet H hg (hm.symm.trans (e.eq_of_nhds)))
    · have eu := e.symm.trans eu
      exact germChange (f := fun y => ((u y).1.val,(u y).2.val))
        (eu.mono fun y hy => congrArg (fun z : D p × D q => (z.1.val,z.2.val))
          (H.blk.injective hy).symm) hu
    · exact False.elim (no_meet H hg ((ribbon_zero R _ h0 H).symm.trans
        ((congrArg (outgoingMap A) eu.eq_of_nhds.symm).trans (e.eq_of_nhds))))
  · exact fun h => Or.inr (Or.inl ⟨g,hg,h,e⟩)

include H R in
lemma fresh_chart (z : Ball p × S q) :
    MarkedAt (p+q+1) (outgoingPlots A G) (boundarySet G) (fresh A z) := by
  have hball : IsOpen {u : V (p+1) | ‖u‖ < 1} := isOpen_lt continuous_id.norm continuous_const
  have he : IsEmbedding (@edge q) :=
    IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  have hp : IsEmbedding (@closedPoint p) :=
    IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  have hi : IsOpenEmbedding (fresh A) := by
    refine ⟨H.out.isEmbedding.of_comp_iff.mp (H.blk.isEmbedding.comp (hp.prodMap he)),?_⟩
    have eq : range (fresh A) = outgoingMap A ⁻¹' (range (cylinder A))ᶜ := by
      ext b
      constructor
      · rintro ⟨u,rfl⟩ ⟨v,hv⟩
        exact no_meet H (v := (closedPoint u.1,edge u.2)) u.1.property hv
      intro h
      induction b using Quot.inductionOn with
      | h b =>
        rcases b with u|⟨v,w⟩
        · exact False.elim (h ⟨(u.val,1),rfl⟩)
        rcases v.property.eq_or_lt with hv|hv
        · let a : S p := ⟨v.val,mem_sphere_zero_iff_norm.mpr hv⟩
          exact False.elim (h ⟨(A.a (a,edge w),1),(H.meet _ (v,edge w)).mpr
            ⟨(a,edge w),rfl,rfl⟩⟩)
        · exact ⟨(⟨v.val,hv⟩,w),rfl⟩
    rw [eq]
    exact H.cyl.isClosed_range.isOpen_compl.preimage H.out.continuous
  apply push H R hi (Q := ambient (fun u => (u.1.val,u.2.val)))
  · intro n s f x
    exact (new_test H R (fun y => (closedPoint (f y).1,edge (f y).2))
      (f x).1.property (fresh A ∘ f) EventuallyEq.rfl).symm
  let a : S q ≃ₜ Sphere (q+1) :=
    Homeomorph.setCongr (by ext v; exact mem_sphere_zero_iff_norm)
  obtain ⟨c,hc,tc⟩ := sphereCoord (a z.2)
  let : Nonempty ↥{u : V (p+1) | ‖u‖ < 1} := ⟨z.1⟩
  let w := hball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph.prod
    (a.toOpenPartialHomeomorph.trans c)
  refine interiorMarked w ⟨mem_univ _,mem_univ _,hc⟩ ?_ ?_ ?_
  · simp [Module.finrank_prod]; omega
  · intro n s f x hx
    change Good x (fun y => ((f y).1.val,(f y).2.val)) ↔ ContinuousAt f x ∧
      Good x (fun y => ((f y).1.val,c (a (f y).2)))
    rw [goodPair,goodPair]
    have eq (h : ContinuousAt f x) := tc (fun y => a (f y).2) x
      (a.continuous.continuousAt.comp h.snd) hx.2.2
    constructor
    · rintro ⟨h,k⟩
      have hf : ContinuousAt f x :=
        (IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous h)).prodMk_nhds
        (IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous k))
      exact ⟨hf,h,(eq hf).mp k⟩
    · exact fun h => ⟨h.2.1,(eq h.1).mpr h.2.2⟩
  · rintro y _ ⟨v,hv⟩
    exact no_meet H (v := (closedPoint y.1,edge y.2)) y.1.property hv.symm

def widen (R : Ribbon G r) (z : Band p q r) : Band p q G.width :=
  (z.1,⟨z.2.val,lt_trans (neg_lt_neg R.small) z.2.property.1,z.2.property.2.trans R.small⟩)

lemma widen_open : IsOpenEmbedding (G.radial ∘ widen R) := by
  apply G.patch.1.comp
  have ht : IsOpenEmbedding (fun t : Ioo (-r) r => (⟨t.val,lt_trans (neg_lt_neg R.small) t.property.1,t.property.2.trans R.small⟩ : Ioo (-G.width) G.width)) := by
    apply IsOpenEmbedding.of_comp _ (isOpen_Ioo (a := -G.width) (b := G.width)).isOpenEmbedding_subtypeVal
    exact (isOpen_Ioo (a := -r) (b := r)).isOpenEmbedding_subtypeVal
  exact (IsOpenEmbedding.id (X := RingFace p q)).prodMap ht

include H in
lemma right_eq (z : Band p q r) (h : 0 < z.2.val) :
    outgoingMap A (R.i z) = cylinder A (G.radial (widen R z),1) := by
  apply H.single (R.relation z)
  exact Or.inl ⟨(widen R z).2,1,max_eq_left h.le |>.symm,by simp [bend,min_eq_right h.le],rfl⟩

lemma pos_radius (z : Band p q r) (R : Ribbon G r) : 0 < 1 + z.2.val := by
  linarith [G.small.2,R.small,z.2.property.1]

def scaled (z : Band p q r) : V (p+1) := (1 + z.2.val) • z.1.1.val

lemma scaled_norm (z : Band p q r) (R : Ribbon G r) : ‖scaled z‖ = 1 + z.2.val := by
  rw [scaled,norm_smul,Real.norm_eq_abs,abs_of_pos (pos_radius z R),
    mem_sphere_zero_iff_norm.mp z.1.1.property,mul_one]

def leftDisk (z : Band p q r) : D p :=
  if h : ‖scaled z‖ ≤ 1 then ⟨scaled z,h⟩ else center p

lemma left_val (z : Band p q r) (h : z.2.val < 0) (R : Ribbon G r) :
    (leftDisk z).val = scaled z ∧ ‖(leftDisk z).val‖ < 1 := by
  have hs : ‖scaled z‖ < 1 := by rw [scaled_norm z R]; linarith
  simp only [leftDisk,dite_eq_left hs.le,hs,and_self]

include H in
lemma left_eq (z : Band p q r) (h : z.2.val < 0) :
    outgoingMap A (R.i z) = block A (leftDisk z,edge z.1.2) := by
  apply H.single (R.relation z)
  refine Or.inr ⟨_,?_,?_,rfl⟩
  · simpa only [bend,min_eq_left h.le,scaled] using (left_val z h R).1
  · simp [bend,max_eq_right h.le,edge]

include H R in
lemma left_plot (g : s → Band p q r) (hx : (g x).2.val < 0)
    (hc : ContinuousAt g x) :
    outgoingPlots A G s (R.i ∘ g) x ↔ Good x (coords ∘ g) := by
  have hn : ∀ᶠ y in 𝓝 x, (g y).2.val < 0 :=
    (continuous_subtype_val.continuousAt.comp hc.snd).eventually (gt_mem_nhds hx)
  refine (new_test H R (fun y => (leftDisk (g y),edge (g y).1.2)) (left_val _ hx R).2
    (R.i ∘ g) (hn.mono fun y hy => left_eq H R _ hy)).trans ?_
  have eq : (fun y => (leftDisk (g y)).val) =ᶠ[𝓝 x] scaled ∘ g :=
    hn.mono fun y hy => (left_val _ hy R).1
  let u := fun y => (⟨(g y).1.1.val,mem_sphere_zero_iff_norm.mp (g y).1.1.property⟩ : Sphere (p+1))
  let v := fun y => (g y).2.val
  have polar : Good x (scaled ∘ g) ↔
      Good x (fun y => (g y).1.1.val) ∧ Good x (fun y => 1 + v y) :=
    germPolar u (fun y => 1 + v y) (fun y => pos_radius _ R)
  have shift : Good x (fun y => 1 + v y) ↔ Good x v := by
    refine ⟨fun h => ?_,fun h => germMap h (fun t => 1+t) (by fun_prop)⟩
    simpa using germMap h (fun t => t-1) (by fun_prop)
  change Good x (fun y => ((leftDisk (g y)).val,(g y).1.2.val)) ↔
    Good x (fun y => ((g y).1.1.val,(g y).1.2.val,v y))
  rw [goodPair,goodPair,goodPair,show Good x (fun y => (leftDisk (g y)).val) ↔
    Good x (scaled ∘ g) from ⟨germChange eq,germChange eq.symm⟩,polar,shift]
  tauto

include H R in
lemma band_plot (g : s → Band p q r) :
    outgoingPlots A G s (R.i ∘ g) x ↔ Good x (coords ∘ g) := by
  rcases lt_trichotomy (g x).2.val 0 with hx|hx|hx
  · exact ⟨fun h => (left_plot H R g hx
      (R.emb.isInducing.continuousAt_iff.mpr (plot_cont H R h))).mp h,
      fun h => (left_plot H R g hx (band_cont h)).mpr h⟩
  · refine ⟨fun h => ?_,write_sector R g hx⟩
    have ez := ribbon_zero R _ hx H
    rcases split_plot H R h with ⟨_,m,hm,em⟩|⟨u,hu,_,eu⟩|⟨u,_,hu,eu⟩
    · exact False.elim (hm ⟨_,congrArg Prod.fst (H.cyl.injective (ez.symm.trans em))⟩)
    · exact False.elim (no_meet H hu (ez.symm.trans eu.eq_of_nhds))
    · exact germChange ((show u =ᶠ[𝓝 x] g from
        eu.mono fun _ e => (R.emb.injective e).symm).fun_comp coords) hu
  · have aux (hc : ContinuousAt g x) :
        outgoingPlots A G s (R.i ∘ g) x ↔ Good x (coords ∘ g) := by
      have hn : ∀ᶠ y in 𝓝 x, 0 < (g y).2.val :=
        (continuous_subtype_val.continuousAt.comp hc.snd).eventually (lt_mem_nhds hx)
      let k := G.radial ∘ widen R ∘ g
      have eq : outgoingMap A ∘ R.i ∘ g =ᶠ[𝓝 x] fun y => cylinder A (k y,1) :=
        hn.mono fun y hy => right_eq H R _ hy
      have t := CollarTransfer.topSlice G H.cyl H.cs s k x (H.free (widen R (g x)) hx)
      have j := G.patch.2 _ d s (widen R ∘ g) x rfl
      exact ⟨fun h => j.mpr (t.mpr (plot_congr eq h)),
        fun h => plot_congr eq.symm (t.mp (j.mp h))⟩
    exact ⟨fun h => (aux (R.emb.isInducing.continuousAt_iff.mpr
      (plot_cont H R h))).mp h,fun h => (aux (band_cont h)).mpr h⟩

include H R in
lemma band_chart (z : Band p q r) :
    MarkedAt (p+q+1) (outgoingPlots A G) (boundarySet G) (R.i z) := by
  refine viaSpace H R R.emb (widen_open R) ?_ ?_ z
  · intro w
    have no (m : M) (hm : m ∈ M.model.interior M) (y : G.B) (e : m = G.side.incl y) :
        False := by
      apply (M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp hm
      change m ∈ M.model.boundary M
      rw [← G.full,e]
      exact mem_range_self _
    refine iff_of_false ?_ ((M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp (H.inside _))
    rintro ⟨y,ey⟩
    rcases lt_trichotomy w.2.val 0 with h|h|h
    · exact no_meet H (v := (leftDisk w,edge w.1.2)) (left_val _ h R).2
        (ey.symm.trans (left_eq H R w h))
    · exact no _ (A.inside ⟨_,rfl⟩) y
        (congrArg Prod.fst (H.cyl.injective ((ribbon_zero R _ h H).symm.trans ey)))
    · exact no _ (H.inside _) y
        (congrArg Prod.fst (H.cyl.injective ((right_eq H R _ h).symm.trans ey)))
  · intro n s f x
    exact (G.patch.2 _ n s (widen R ∘ f) x rfl).symm.trans (band_plot H R f).symm

include H R in
lemma at_lip (z : RingFace p q) (b : Outgoing A)
    (e : outgoingMap A b = cylinder A (A.a (z.1,edge z.2),1)) :
    MarkedAt (p+q+1) (outgoingPlots A G) (boundarySet G) b := by
  let w : Band p q r := (z,⟨0,neg_lt_zero.mpr R.pos,R.pos⟩)
  rw [H.out.injective (e.trans (ribbon_zero R w rfl H).symm)]
  exact band_chart H R w

theorem cover : CoverType := by
  intro M p q A G free inside cyl blk out meet _ cs rim single graph
  let H : Facts G := ⟨free,inside,cyl,blk,out,meet,cs,single,graph⟩
  obtain ⟨r,hr,hw⟩ := exists_between G.small.1
  obtain ⟨j,hj,ej⟩ := rim r hr hw
  obtain ⟨i,hi,ei⟩ := band_open H hr hw j hj ej
  let R : Ribbon G r := ⟨hr,hw,i,hi,ei⟩
  intro b
  suffices MarkedAt (p+q+1) (outgoingPlots A G) (boundarySet G) b by
    obtain ⟨e,hb,ht,hm⟩ := this
    exact ⟨e,⟨hm,ht⟩,hb⟩
  induction b using Quot.inductionOn with
  | h b =>
    rcases b with u|⟨v,w⟩
    · by_cases hu : u.val ∈ range A.a
      · obtain ⟨z,ez⟩ := hu
        have he : ‖z.2.val‖ = 1 :=
          z.2.property.eq_of_not_lt (fun h => u.property ⟨z,h,ez⟩)
        let a : S q := ⟨z.2.val,mem_sphere_zero_iff_norm.mpr he⟩
        exact at_lip H R (z.1,a) _ (congrArg (fun m => cylinder A (m,1)) ez.symm)
      · exact old_chart H R ⟨u.val,hu⟩
    · rcases v.property.eq_or_lt with hv|hv
      · let a : S p := ⟨v.val,mem_sphere_zero_iff_norm.mpr hv⟩
        exact at_lip H R (a,w) _ ((meet _ (v,edge w)).mpr ⟨(a,edge w),rfl,rfl⟩).symm
      · exact fresh_chart H R (⟨v.val,hv⟩,w)

end IndexGeometry.TOP08.LevelCharts
