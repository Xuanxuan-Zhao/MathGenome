import Mathlib.Analysis.InnerProductSpace.ProdL2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SChartRescale
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideMorse
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BirthTransport

noncomputable section
namespace IndexGeometry.TOP08.BirthTransport
open JointTopology HandleData MorseData SideMorse Crossing Set Filter Topology TestSphere
open SideMorse.Simultaneous.Avoidance SideMorse.Batching SideMorse.Exchange
open SmoothManifolds.ModelData
open scoped ContDiff
universe u
variable {d k r j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}

/-- A regular flow box that may meet the incoming face. -/
structure Collar (H : Height C) (a b : ℝ) where
  l : ℝ
  r : ℝ
  lo : 0 ≤ l
  hi : r ≤ 1
  mid : a ∈ Icc l r
  gap : r < (a+b)/2
  reg : regular C H.h l r
  bump : ContDiffBump a
  near : ∀ x, H.h x ∈ tsupport bump → ∀ᶠ y in 𝓝 x, H.h y ∈ Icc l r

namespace Collar

theorem existsCollar (P : Piece H a b k j) : Nonempty (Collar H a b) := by
  obtain ⟨ha,ab,hb⟩ := P.interval
  obtain ⟨z,hz,_,only⟩ := P.critical
  have et := P.time z
  rw [hz] at et
  simp [QuadraticData.f] at et
  let K := H.h '' {x | IsCritical C.W.smooth H.h x}
  have out : a ∉ K := by
    rintro ⟨x,hx,ex⟩
    have m : x ∈ slab H.h a b := ⟨ex.ge,ex.le.trans ab.le⟩
    rw [(only x m).mp hx] at ex
    linarith
  have o : IsOpen (Kᶜ ∩ Iio ((a+b)/2)) :=
    (H.finite.image H.h).isClosed.isOpen_compl.inter isOpen_Iio
  obtain ⟨δ,hδ,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (o.mem_nhds (show a ∈ Kᶜ ∩ Iio ((a+b)/2) from ⟨out,by show a < _; linarith⟩))
  have lt : a+δ < (a+b)/2 :=
    (sub (show a+δ ∈ Metric.closedBall a δ by
      rw [Metric.mem_closedBall,Real.dist_eq,add_sub_cancel_left,abs_of_pos hδ])).2
  let u : ContDiffBump a := ⟨δ/4,δ/2,by linarith,by linarith⟩
  refine ⟨⟨max 0 (a-δ),a+δ,le_max_left _ _,by linarith,
    ⟨max_le ha (by linarith),by linarith⟩,lt,?_,u,?_⟩⟩
  · intro x hx hc
    have l := (le_max_right _ _).trans hx.1
    have h := hx.2
    have m : H.h x ∈ Metric.closedBall a δ := by
      rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
      constructor <;> linarith
    exact (sub m).1 ⟨x,hc,rfl⟩
  intro x hx
  rw [u.tsupport_eq,Metric.mem_closedBall] at hx
  change dist (H.h x) a ≤ δ/2 at hx
  filter_upwards [(heightContinuous H).continuousAt.eventually
    (Metric.isOpen_ball.eventually_mem (show H.h x ∈ Metric.ball a δ from
      Metric.mem_ball.mpr (by linarith)))] with y hy
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hy
  exact ⟨max_le (H.bounds y).1 (by linarith),by linarith⟩

variable (B : Collar H a b) (F : Isotopy H a)
abbrev Box := level H.h a × Icc B.l B.r
def run (p : B.Box) := H.flow.move p.1.val p.2.val
def time (t : ℝ) : unitInterval := ⟨B.bump t,B.bump.nonneg' t,B.bump.le_one⟩
def twist (p : B.Box) : B.Box := (F.move (p.1,B.time p.2.val),p.2)

theorem flow : IsEmbedding B.run ∧ range B.run = slab H.h B.l B.r ∧
    ∀ z, matchesAt (pair (plotsOn C _) (ambient Subtype.val)) (charts C.W.smooth) B.run z := (H.flow.travel _ _ B.lo B.hi B.reg).2 a B.mid

theorem height (p : B.Box) : H.h (B.run p) = p.2.val := by
  apply ((H.flow.travel _ _ B.lo B.hi B.reg).1 _ _ _ p.2.property).1
  change H.h p.1.val ∈ Icc B.l B.r
  rw [show H.h p.1.val = a from p.1.property]
  exact B.mid

open Classical in
def act (x : C.W.X) :=
  if h : x ∈ range B.run then B.run (B.twist F h.choose) else x

theorem onBox (p : B.Box) : B.act F (B.run p) = B.run (B.twist F p) := by
  have h : B.run p ∈ range B.run := mem_range_self p
  rw [act,dite_eq_left h,B.flow.1.injective h.choose_spec]

theorem away (x) (h : H.h x ∉ tsupport B.bump) : B.act F x = x := by
  by_cases m : x ∈ range B.run
  · obtain ⟨p,rfl⟩ := m
    rw [B.height] at h
    have e : B.time p.2.val = 0 :=
      Subtype.ext (notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds
    rw [B.onBox,twist,e,F.start]
  rw [act,dite_eq_right m]

theorem preserves (x) : H.h (B.act F x) = H.h x := by
  by_cases m : x ∈ range B.run
  · obtain ⟨p,rfl⟩ := m
    rw [B.onBox,B.height,B.height]; rfl
  rw [act,dite_eq_right m]

theorem undo (G : Isotopy H a) (inv : ∀ x t, G.move (F.move (x,t),t) = x) :
    Function.LeftInverse (B.act G) (B.act F) := by
  intro x
  by_cases m : x ∈ range B.run
  · obtain ⟨p,rfl⟩ := m
    rw [B.onBox,B.onBox]
    simp only [twist,inv]
  rw [show B.act F x = x by rw [act,dite_eq_right m],act,dite_eq_right m]

theorem bottom (x : level H.h a) : B.act F x.val = (F.move (x,1)).val := by
  have e (y : level H.h a) : B.run (y,⟨a,B.mid⟩) = y.val :=
    (congrArg (H.flow.move y.val) (show H.h y.val = a from y.property).symm).trans (H.flow.stay _)
  have eq := B.onBox F (x,⟨a,B.mid⟩)
  change B.act F (B.run (x,⟨a,B.mid⟩)) = B.run (F.move (x,B.time a),⟨a,B.mid⟩) at eq
  rwa [e,e,show B.time a = 1 from Subtype.ext B.bump.eventuallyEq_one.eq_of_nhds] at eq

theorem localForm {X : Type*} [TopologicalSpace X] {g : X → C.W.X} {x : X}
    (cg : ContinuousAt g x) :
    B.act F ∘ g =ᶠ[𝓝 x] g ∨
    ∃ u : X → B.Box, B.run ∘ u =ᶠ[𝓝 x] g ∧
      B.run ∘ (B.twist F ∘ u) =ᶠ[𝓝 x] B.act F ∘ g := by
  by_cases h : H.h (g x) ∈ tsupport B.bump
  · right
    have m : ∀ᶠ y in 𝓝 x, g y ∈ range B.run := by
      rw [show range B.run = slab H.h B.l B.r from B.flow.2.1]
      exact cg.eventually (B.near _ h)
    classical
    let u (y : X) := if hy : g y ∈ range B.run then hy.choose else m.self_of_nhds.choose
    have eq : B.run ∘ u =ᶠ[𝓝 x] g := by
      filter_upwards [m] with y hy
      simp only [Function.comp_apply,u,dite_eq_left hy,hy.choose_spec]
    refine ⟨u,eq,?_⟩
    filter_upwards [eq] with y hy
    exact (B.onBox F (u y)).symm.trans (congrArg (B.act F) hy)
  left
  filter_upwards [((heightContinuous H).continuousAt.comp cg).eventually
    ((isClosed_tsupport B.bump).isOpen_compl.eventually_mem h)] with y hy
  exact B.away F _ hy

theorem cont : Continuous (B.act F) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases B.localForm F (g := id) (x := x) continuousAt_id with e|⟨u,h,e⟩
  · exact continuousAt_id.congr e.symm
  have cu : ContinuousAt u x :=
    B.flow.1.isInducing.continuousAt_iff.mpr (continuousAt_id.congr h.symm)
  have ct : Continuous B.time := B.bump.continuous.subtype_mk _
  have cw : Continuous (B.twist F) :=
    (F.smooth.2.1.continuous.fst.comp
      (continuous_fst.prodMk (ct.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
        continuous_snd
  exact (B.flow.1.continuous.continuousAt.comp (cw.continuousAt.comp cu)).congr e

def iso : C.W.X ≃ₜ C.W.X where
  toFun := B.act F
  invFun := B.act (reverseIso F)
  left_inv := B.undo F _ (undoIso F)
  right_inv := B.undo _ F (redoIso F)
  continuous_toFun := B.cont F
  continuous_invFun := B.cont _

theorem plot {n} {s : Set (Euclidean n)} {g : s → C.W.X} {x}
    (h : charts C.W.smooth s g x) : charts C.W.smooth s (B.act F ∘ g) x := by
  rcases B.localForm F h.1 with e|⟨u,hg,e⟩
  · exact (DGlue.chartsCongr _ e).mpr h
  have mat := B.flow.2.2
  have cu := (mat _ n s u x rfl).mpr ((DGlue.chartsCongr _ hg).mpr h)
  have ct : Quadratic.Germ (fun y => (u y).2.val) x := cu.2
  have cm := (F.smooth.2.2 _ n s (fun y => ((u y).1,B.time (u y).2.val)) x rfl).mp
    ⟨cu.1,ct.map B.bump.contDiff⟩
  exact (DGlue.chartsCongr _ e).mp ((mat _ n s (B.twist F ∘ u) x rfl).mp ⟨cm.1,cu.2⟩)

theorem matchAct {X : Type*} [TopologicalSpace X] {p : Plots X} {j : X → C.W.X}
    (h : ∀ z, matchesAt p (charts C.W.smooth) j z) (z) :
    matchesAt p (charts C.W.smooth) (B.act F ∘ j) z := by
  intro n s g x hx
  refine (h z n s g x hx).trans ⟨B.plot F,fun h' => ?_⟩
  have e := B.plot (reverseIso F) h'
  rw [show B.act (reverseIso F) ∘ ((B.act F ∘ j) ∘ g) = j ∘ g from
    funext fun _ => B.undo F _ (undoIso F) _] at e
  exact e

theorem fixedAbove (x) (h : (a+b)/2 ≤ H.h x) : B.act F x = x := by
  apply B.away
  intro m
  exact B.gap.not_ge (h.trans (B.near x m).self_of_nhds.2)

theorem side (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∃ r : Radius, ∀ p : C.S.X × Radius, p.2.val < r.val →
      ∀ t : unitInterval, B.act F (C.side (p,t)) = C.side (p,t) := by
  obtain ⟨r,h⟩ := F.fixed
  refine ⟨min r H.width,fun p hp t => ?_⟩
  obtain ⟨hr,hw⟩ := lt_min_iff.mp hp
  by_cases m : t.val ∈ Icc B.l B.r
  · let s : unitInterval := ⟨a,ha,ha'⟩
    let z : level H.h a := ⟨_,(H.side p hw s).1⟩
    let w : B.Box := (z,⟨t.val,m⟩)
    have e : B.run w = C.side (p,t) := (H.side p hw s).2.2 t
    have fix : B.twist F w = w := Prod.ext (h (p,s) hr z rfl _) rfl
    rw [← e,B.onBox,fix]
  exact B.away F _ (fun he => m ((H.side p hw t).1 ▸ (B.near _ he).self_of_nhds))

abbrev Base (H : Height C) (a : ℝ) (w : Sheet C k j) :=
  level H.h a \ w '' {p | ‖p.2.val‖ < 1}

variable (P : Piece H a b k j)

def rebase : Base H a P.foot ≃ₜ Base H a (B.act F ∘ P.foot) :=
  (B.iso F).sets (by
    ext x
    change (H.h x = a ∧ x ∉ P.foot '' _) ↔
      H.h (B.act F x) = a ∧ B.act F x ∉ (B.act F ∘ P.foot) '' _
    rw [B.preserves,image_comp]
    exact and_congr_right fun _ => not_congr
      ((show Function.Injective (B.act F) from (B.iso F).injective).mem_set_image).symm)

def changeBase := (B.rebase F P).symm.prodCongr (Homeomorph.refl (↥(Icc a b)))

theorem exterior (z) :
    matchesAt (pair (plotsOn C _) (ambient Subtype.val)) (charts C.W.smooth)
      (B.act F ∘ P.outer ∘ B.changeBase F P) z := by
  intro n s g x hx
  refine Iff.trans ?_ (B.matchAct F P.exterior.2 _ n s (B.changeBase F P ∘ g) x rfl)
  apply and_congr _ Iff.rfl
  let v := Subtype.val ∘ Prod.fst ∘ g
  change charts C.W.smooth s v x ↔ charts C.W.smooth s (B.act (reverseIso F) ∘ v) x
  refine ⟨B.plot _,fun h => ?_⟩
  have e := B.plot F h
  rwa [show B.act F ∘ (B.act (reverseIso F) ∘ v) = v from
    funext fun _ => B.undo _ F (redoIso F) _] at e

theorem atEnd (x) (h : H.h x = b) : B.act F x = x := by
  apply B.fixedAbove
  linarith [B.gap,B.mid.2]

theorem backBase (p) :
    B.act F (B.changeBase F P p).1.val = p.1.val :=
  congrArg Subtype.val ((B.rebase F P).apply_symm_apply p.1)

set_option maxHeartbeats 1000000 in
def push : Piece H a b k j where
  dim := P.dim
  interval := P.interval
  size := P.size
  pos := P.pos
  inner := B.act F ∘ P.inner
  emb := (B.iso F).isEmbedding.comp P.emb
  smooth := B.matchAct F P.smooth
  time z := (B.preserves F _).trans (P.time z)
  foot := B.act F ∘ P.foot
  free := P.free
  low p := by
    obtain ⟨z,h,e⟩ := P.low p
    exact ⟨z,h,congrArg (B.act F) e⟩
  high p := by
    obtain ⟨z,h,e⟩ := P.high p
    exact ⟨z,h,(congrArg (B.act F) e).trans (B.atEnd F _ (P.right.2.1 (mem_range_self p)))⟩
  left := ⟨(B.iso F).isEmbedding.comp P.left.1,by
    rintro _ ⟨p,rfl⟩
    exact (B.preserves F _).trans (show H.h (P.foot p) = a from P.left.2.1 (mem_range_self p)),
    B.matchAct F P.left.2.2⟩
  right := P.right
  critical := by
    obtain ⟨z,h,i,u⟩ := P.critical
    refine ⟨z,h,?_⟩
    rw [Function.comp_apply,B.fixedAbove]
    · exact ⟨i,u⟩
    rw [P.time,h]
    simp [QuadraticData.f]
    linarith
  outer := B.act F ∘ P.outer ∘ B.changeBase F P
  exterior := ⟨(B.iso F).isEmbedding.comp (P.exterior.1.comp
    (B.changeBase F P).isEmbedding),B.exterior F P⟩
  start p e := (congrArg (B.act F) (P.start (B.changeBase F P p) e)).trans (B.backBase F P p)
  height p := (B.preserves F _).trans (P.height (B.changeBase F P p))
  cover := by
    rw [← Function.comp_assoc,(B.changeBase F P).surjective.range_comp,range_comp,range_comp,
      ← image_union,P.cover]
    ext x
    obtain ⟨y,rfl⟩ := (B.iso F).surjective x
    change B.act F y ∈ B.act F '' _ ↔ H.h (B.act F y) ∈ Icc a b
    rw [B.preserves]
    exact (show Function.Injective (B.act F) from (B.iso F).injective).mem_set_image
  meet z p := by
    have inj : Function.Injective (B.act F) := (B.iso F).injective
    refine inj.eq_iff.trans ((P.meet z (B.changeBase F P p)).trans ?_)
    apply exists_congr
    intro u
    apply and_congr Iff.rfl
    exact inj.eq_iff.symm.trans (by rw [B.backBase]; rfl)
  fixed := by
    obtain ⟨s,hs⟩ := P.fixed
    obtain ⟨r,hr⟩ := B.side F P.interval.1 (P.interval.2.1.le.trans P.interval.2.2)
    refine ⟨min s r,fun p hp t ht => ?_⟩
    obtain ⟨l,m⟩ := lt_min_iff.mp hp
    obtain ⟨out,z,e,w⟩ := hs p l t ht
    have inj : Function.Injective (B.act F) := (B.iso F).injective
    refine ⟨fun ⟨v,hv⟩ => out ⟨v,inj (hv.trans (hr p m t).symm)⟩,
      (B.changeBase F P).symm z,?_,fun u hu => (congrArg (B.act F) (w u hu)).trans (hr p m u)⟩
    rw [Function.comp_apply,Function.comp_apply,Homeomorph.apply_symm_apply,e,hr p m t]

theorem graph {x y} (h : P.graph x y) : (B.push F P).graph (B.act F x) y := by
  obtain ⟨hx,hy,z,rfl,hz,rfl⟩ := h
  have inj : Function.Injective (B.act F) := (B.iso F).injective
  refine ⟨?_,hy,(B.changeBase F P).symm z,rfl,hz,?_⟩
  · rintro ⟨p,h⟩
    exact hx ⟨p,inj h⟩
  change B.act F (P.outer (B.changeBase F P ((B.changeBase F P).symm z))) = _
  rw [Homeomorph.apply_symm_apply]
  exact B.atEnd F _ ((P.height z).trans hz)

end Collar

/-- A linked pair with a chart controlling the unchanged part of the second wall. -/
structure Linked (H : Height C) (a b c : ℝ) (k r : ℕ) where
  P : Piece H a b (k+1) (r+1)
  Q : Piece H b c (k+2) r
  χ : V d → level H.h a
  once : Once P Q
  chart : openProduct (ambient id) (plotsOn C _) χ
  inside : range P.foot ⊆ range (Subtype.val ∘ χ)
  link : ∀ p, Q.foot p ∈ range P.free ∨ ∃ x, P.graph (χ x).val (Q.foot p)

namespace Linked
variable (D : Linked H a b c k r)

theorem move (F : Isotopy H a) : ∃ E : Linked H a b c k r, ∀ p,
    E.P.foot p = (F.move (⟨D.P.foot p,D.P.left.2.1 (mem_range_self _)⟩,1)).val := by
  obtain ⟨B⟩ := Collar.existsCollar D.P
  obtain ⟨g,hg,eq⟩ := F.carries 1
  have e (x : level H.h a) : B.act F x.val = (g x).val := by rw [eq,B.bottom]
  refine ⟨⟨B.push F D.P,D.Q,g ∘ D.χ,D.once,⟨g.isOpenEmbedding.comp D.chart.1,?_⟩,?_,?_⟩,
    fun p => B.bottom F ⟨_,D.P.left.2.1 (mem_range_self p)⟩⟩
  · intro z n s f x h
    exact (D.chart.2 z n s f x h).trans (hg.1 _ n s (D.χ ∘ f) x rfl)
  · rintro _ ⟨p,rfl⟩
    obtain ⟨x,hx⟩ := D.inside (mem_range_self p)
    exact ⟨x,(e _).symm.trans (congrArg (B.act F) hx)⟩
  intro p
  rcases D.link p with h|⟨x,h⟩
  · exact .inl h
  refine .inr ⟨x,?_⟩
  simpa only [Function.comp_apply,← e] using B.graph F D.P h

end Linked

/-- Extend the original closed wall even at the incoming end, by moving to
an interior copy, extending there and pulling the chart back. -/
theorem extendedFoot (P : Piece H a b k j) : Nonempty (Extended H a P.foot) := by
  obtain ⟨ha,ab,hb⟩ := P.interval
  obtain ⟨z,hz,_,only⟩ := P.critical
  have t := P.time z
  rw [hz] at t
  simp [QuadraticData.f] at t
  obtain ⟨v,av,vz⟩ := exists_between (show a < H.h (P.inner z) by linarith)
  have reg : regular C H.h a v := by
    intro x hx hc
    have m := (only x ⟨hx.1,hx.2.trans (by linarith)⟩).mp hc
    exact vz.not_ge (m ▸ (show H.h x ≤ v from hx.2))
  have hv : v < 1 := by linarith
  obtain ⟨g,hg,_⟩ := SideMorse.transport H ha av.le hv.le reg
  obtain ⟨l,u,⟨B⟩⟩ := bandExists H ⟨ha.trans_lt av,hv⟩ (by
    intro x hx
    change H.h x = v at hx
    exact reg x ⟨by linarith, hx.le⟩)
  let w : Wall k j → level H.h a := fun p => ⟨_,P.left.2.1 (mem_range_self p)⟩
  have hw : Framed C _ w := ⟨IsEmbedding.subtypeVal.of_comp_iff.mp P.left.1,P.left.2.2⟩
  have hw' := hg.symm.2 w hw
  obtain ⟨D,_⟩ := extendWall B P.dim (IsEmbedding.subtypeVal.comp hw'.1)
    (fun _ ⟨p,e⟩ => e ▸ (g.symm (w p)).property) hw'.2 ∅ isClosed_empty (disjoint_empty _)
  refine ⟨⟨D.radius,D.large,g ∘ D.chart,⟨g.isOpenEmbedding.comp D.product.1,?_⟩,?_⟩⟩
  · intro y n s f x hx
    exact (D.product.2 y n s f x hx).trans (hg.1 _ n s (D.chart ∘ f) x rfl)
  intro p
  have e : D.chart (includeWall D.large p) = g.symm (w p) := Subtype.ext (D.onWall p)
  rw [Function.comp_apply,e,g.apply_symm_apply]

theorem squeezeScale {R δ : ℝ} (hR : 1 < R) (hδ : 0 < δ) (j : ℕ) :
    ∃ (F : Squeeze j R) (s : ℝ), 0 < s ∧ s ≤ 1 ∧ s < δ ∧
      ∀ x, ‖x‖ ≤ 1 → F.e (x,1) = (s • x,1) := by
  obtain ⟨S,s,hs,lt,step⟩ := smallStep hR (0 : HandleData.V j)
  have iter (n : ℕ) : ∃ F : Squeeze j R, ∀ x, ‖x‖ ≤ 1 →
      F.e (x,1) = (s^n • x,1) := by
    induction n with
    | zero =>
      refine ⟨.id _ _,fun x _ => ?_⟩
      rw [pow_zero,one_smul]
      rfl
    | succ n ih =>
      obtain ⟨F,h⟩ := ih
      refine ⟨F.trans S,fun x hx => ?_⟩
      change S.e (F.e (x,1)) = _
      have le : ‖s^n • x‖ ≤ 1 := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hs _)]
        exact (mul_le_of_le_one_right (pow_pos hs n).le hx).trans (pow_le_one₀ hs.le lt.le)
      rw [h x hx,step _ le,smul_zero,add_zero,smul_smul,pow_succ']
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hδ lt
  obtain ⟨F,h⟩ := iter n
  exact ⟨F,_,pow_pos hs n,pow_le_one₀ hs.le lt.le,hn,h⟩


abbrev Frame (r : ℕ) := V (r+1) ≃L[ℝ] (ℝ × V r)
abbrev DiskChart (H : Height C) (a : ℝ) (k r : ℕ) :=
  V (k+1) × V r → level H.h a

def roundWall (ψ : DiskChart H a k r) (L : Frame r) (s : ℝ) : Sheet C (k+1) (r+1) :=
  fun p => (ψ ((1-(L (s • p.2.val)).1) • p.1.val,(L (s • p.2.val)).2)).val

def Germ (D : Linked H a b c k r) (ψ : DiskChart H a k r) (L : Frame r) :=
  ∀ᶠ v in 𝓝 (0 : V (r+1)), ∀ x : HandleData.Sphere (k+1),
    D.P.foot (x,Crossing.disk v) = (ψ ((1-(L v).1) • x.val,(L v).2)).val

theorem compress (D : Linked H a b c k r) {ψ : DiskChart H a k r} {L : Frame r}
    (h : Germ D ψ L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (E : Linked H a b c k r) (s : ℝ), 0 < s ∧ s < δ ∧ E.P.foot = roundWall ψ L s := by
  obtain ⟨u,hu,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  obtain ⟨A⟩ := extendedFoot D.P
  obtain ⟨R,hR,hr⟩ := exists_between A.large
  obtain ⟨S,s,hs,le,lt,eq⟩ := squeezeScale hR (lt_min hδ hu) (r+1)
  obtain ⟨M,_,act⟩ := S.extend A hr
  obtain ⟨E,e⟩ := D.move M.isotopy
  refine ⟨E,s,hs,(lt_min_iff.mp lt).1,?_⟩
  funext p
  have bound : ‖s • p.2.val‖ ≤ s := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le p.2.property
  have fit := sub (mem_closedBall_zero_iff.mpr (bound.trans (lt_min_iff.mp lt).2.le))
  refine (e p).trans (Eq.trans ?_ (fit p.1))
  let w : level H.h a := ⟨_,D.P.left.2.1 (mem_range_self p)⟩
  have ew : w = A.chart (includeWall A.large p) := Subtype.ext (A.onWall p).symm
  change (M.e (w,1)).1.val = _
  rw [ew,act (includeWall A.large p,1),← A.onWall]
  apply congrArg (Subtype.val ∘ A.chart)
  refine Prod.ext rfl (Subtype.ext ?_)
  change (S.e (p.2.val,1)).1 = (Crossing.disk (s • p.2.val)).val
  rw [eq _ p.2.property,Crossing.disk,dite_eq_left (bound.trans le)]

namespace Rotate
open QuadraticData
abbrev O (k : ℕ) := V k ≃ₗᵢ[ℝ] V k
variable (A : O k) (B : O j)

def sph : HandleData.Sphere k ≃ₜ HandleData.Sphere k :=
  A.toHomeomorph.subtype (fun x => by change ‖x‖ = 1 ↔ ‖A x‖ = 1; rw [A.norm_map])

def ball : Disk k ≃ₜ Disk k :=
  A.toHomeomorph.subtype (fun x => by change ‖x‖ ≤ 1 ↔ ‖A x‖ ≤ 1; rw [A.norm_map])

def wallMap : Wall k j ≃ₜ Wall k j := (sph A).prodCongr (ball B)
def edge : Rim k j ≃ₜ Rim k j := (sph A).prodCongr (sph B)
def lin : Plane k j ≃L[ℝ] Plane k j :=
  A.toContinuousLinearEquiv.prodCongr B.toContinuousLinearEquiv

theorem normTime (z) : f (lin A B z) = f z := by
  change ‖B z.2‖ ^ 2 - ‖A z.1‖ ^ 2 = _
  rw [A.norm_map,B.norm_map]; rfl

def blockMap (s : ℝ) : block k j s ≃ₜ block k j s :=
  (lin A B).toHomeomorph.subtype (by
    intro x
    change (f x ∈ _ ∧ _ ≤ s) ↔ (f (lin A B x) ∈ _ ∧ ‖A x.1‖ ^ 2 * ‖B x.2‖ ^ 2 ≤ s)
    rw [normTime,A.norm_map,B.norm_map]; rfl)

theorem linearPlots {X : Type} [TopologicalSpace X] {i : X → Plane k j}
    {e : X → X} (eq : ∀ x, i (e x) = lin A B (i x)) (z) :
    matchesAt (ambient i) (ambient i) e z := by
  intro n s g x _
  constructor
  · intro h
    have m := Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) (lin A B).contDiff.contDiffOn
    unfold ambient at m ⊢
    rwa [← show i ∘ e = lin A B ∘ i from funext eq] at m
  intro h
  have m := Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) (lin A B).symm.contDiff.contDiffOn
  unfold ambient at m
  rwa [← Function.comp_assoc,show ((lin A B).symm ∘ i) ∘ e = i from
    funext fun y => by simp [eq]] at m

theorem lowEq (s : ℝ) (p) :
    lin A B (bottom s p) = bottom s (wallMap A B p) := by
  change (A (_ • p.1.val),B (radius (-1) s • p.2.val)) =
    (Real.sqrt (1+‖radius (-1) s • B p.2.val‖^2) • A p.1.val,radius (-1) s • B p.2.val)
  rw [map_smul,map_smul,← B.map_smul,B.norm_map]

variable (P : Piece H a b k j)
theorem baseEq : Collar.Base H a (P.foot ∘ wallMap A B) = Collar.Base H a P.foot := by
  unfold Collar.Base
  rw [image_comp]
  congr 2
  ext p
  obtain ⟨q,rfl⟩ := (wallMap A B).surjective p
  rw [(wallMap A B).injective.mem_set_image]
  change ‖q.2.val‖ < 1 ↔ ‖B q.2.val‖ < 1
  rw [B.norm_map]

def cylinder := (Homeomorph.setCongr (baseEq A B P)).prodCongr (Homeomorph.refl (↥(Icc a b)))

theorem rimEq (u : Rim k j) (t s : ℝ) :
    lin A B (recover (dirs u,t,s)) = recover (dirs (edge A B u),t,s) := by
  change (A (radius (-t) s • u.1.val),B (radius t s • u.2.val)) =
    (radius (-t) s • A u.1.val,radius t s • B u.2.val)
  rw [map_smul,map_smul]

set_option maxHeartbeats 900000 in
def piece : Piece H a b k j where
  dim := P.dim
  interval := P.interval
  size := P.size
  pos := P.pos
  inner := P.inner ∘ blockMap A B P.size
  emb := P.emb.comp (blockMap A B P.size).isEmbedding
  smooth z n s g x h :=
    (linearPlots A B (i := Subtype.val) (e := blockMap A B P.size) (fun _ => rfl)
      z n s g x h).trans (P.smooth _ n s (blockMap A B P.size ∘ g) x rfl)
  time z := by
    rw [Function.comp_apply,P.time]
    exact congrArg (fun t => a + (b-a)*((t+1)/2)) (normTime A B z.val)
  foot := P.foot ∘ wallMap A B
  free := P.free ∘ wallMap B A
  low p := by
    obtain ⟨z,h,e⟩ := P.low (wallMap A B p)
    refine ⟨(blockMap A B P.size).symm z,(lin A B).injective ?_,?_⟩
    · rw [lowEq,← h]
      exact congrArg Subtype.val ((blockMap A B P.size).apply_symm_apply z)
    rw [Function.comp_apply,Homeomorph.apply_symm_apply]; exact e
  high p := by
    obtain ⟨z,h,e⟩ := P.high (wallMap B A p)
    refine ⟨(blockMap A B P.size).symm z,(lin A B).injective ?_,?_⟩
    · exact (congrArg Subtype.val ((blockMap A B P.size).apply_symm_apply z)).trans
        (h.trans (congrArg Prod.swap (lowEq B A P.size p).symm))
    rw [Function.comp_apply,Homeomorph.apply_symm_apply]; exact e
  left := ⟨P.left.1.comp (wallMap A B).isEmbedding,
    (range_comp_subset_range _ _).trans P.left.2.1,fun z n s g x h =>
    (linearPlots A B (i := fun p : Wall k j => (p.1.val,p.2.val)) (e := wallMap A B)
      (fun _ => rfl) z n s g x h).trans (P.left.2.2 _ n s (wallMap A B ∘ g) x rfl)⟩
  right := ⟨P.right.1.comp (wallMap B A).isEmbedding,
    (range_comp_subset_range _ _).trans P.right.2.1,fun z n s g x h =>
    (linearPlots B A (i := fun p : Wall j k => (p.1.val,p.2.val)) (e := wallMap B A)
      (fun _ => rfl) z n s g x h).trans (P.right.2.2 _ n s (wallMap B A ∘ g) x rfl)⟩
  critical := by
    obtain ⟨z,h,i⟩ := P.critical
    refine ⟨(blockMap A B P.size).symm z,(lin A B).injective ?_,?_⟩
    · rw [map_zero,← h]
      exact congrArg Subtype.val ((blockMap A B P.size).apply_symm_apply z)
    rw [Function.comp_apply,Homeomorph.apply_symm_apply]; exact i
  outer := P.outer ∘ cylinder A B P
  exterior := ⟨P.exterior.1.comp (cylinder A B P).isEmbedding,
    fun _ n s g x _ => P.exterior.2 _ n s (cylinder A B P ∘ g) x rfl⟩
  start p h := P.start (cylinder A B P p) h
  height p := P.height (cylinder A B P p)
  cover := by
    rw [(blockMap A B P.size).surjective.range_comp,(cylinder A B P).surjective.range_comp,P.cover]
  meet z p := by
    refine (P.meet (blockMap A B P.size z) (cylinder A B P p)).trans ?_
    rw [(edge A B).surjective.exists]
    apply exists_congr
    intro u
    apply and_congr _ Iff.rfl
    rw [← rimEq]
    exact (lin A B).injective.eq_iff
  fixed := by
    obtain ⟨s,h⟩ := P.fixed
    refine ⟨s,fun p hp t ht => ?_⟩
    obtain ⟨o,z,e,v⟩ := h p hp t ht
    refine ⟨fun m => o (range_comp_subset_range _ _ m),(cylinder A B P).symm z,?_,v⟩
    rw [Function.comp_apply,Homeomorph.apply_symm_apply,e]

theorem graph {x y} (h : P.graph x y) : (piece A B P).graph x y := by
  obtain ⟨hx,hy,z,rfl,hz,rfl⟩ := h
  refine ⟨fun m => hx (range_comp_subset_range _ _ m),
    fun m => hy (range_comp_subset_range _ _ m),(cylinder A B P).symm z,rfl,hz,?_⟩
  exact congrArg P.outer ((cylinder A B P).apply_symm_apply z)

theorem crossing (A : O k) (B : O (r+1)) {P : Piece H a b k (r+1)}
    {Q : Piece H b c (k+1) r} (h : Once P Q) : Once (piece A B P) Q := by
  obtain ⟨e,he,hit,X,hx,sur⟩ := h
  refine ⟨e,he,fun t => Iff.trans ?_ (hit t),A.symm ∘ X,?_,?_⟩
  · have eq (v) : (piece A B P).free (v,Crossing.disk 0) =
        P.free (sph B v,Crossing.disk 0) := by
      apply congrArg P.free
      refine Prod.ext rfl (Subtype.ext ?_)
      change A (Crossing.disk (0 : V k)).val = (Crossing.disk (0 : V k)).val
      simp [Crossing.disk]
    simp only [eq]
    rw [(sph B).surjective.exists (p := fun v => P.free (v,Crossing.disk 0) = Q.foot (t,Crossing.disk 0))]
  · filter_upwards [hx] with u hu
    obtain ⟨p,hp,ep⟩ := hu
    refine ⟨(wallMap B A).symm p,
      (congrArg P.free ((wallMap B A).apply_symm_apply p)).trans hp,?_⟩
    rw [Function.comp_apply,ep]
    rfl
  rw [A.symm.comp_fderiv]
  exact A.symm.surjective.comp sur

def linked (A : O (k+1)) (B : O (r+1)) (D : Linked H a b c k r) :
    Linked H a b c k r where
  P := piece A B D.P
  Q := D.Q
  χ := D.χ
  once := crossing A B D.once
  chart := D.chart
  inside := fun _ ⟨p,h⟩ => D.inside ⟨wallMap A B p,h⟩
  link p := by
    rcases D.link p with h|⟨x,h⟩
    · left
      change _ ∈ range (D.P.free ∘ wallMap B A)
      rwa [(wallMap B A).surjective.range_comp]
    exact .inr ⟨x,graph A B D.P h⟩

end Rotate

namespace Deform
open Metric
variable {R : ℝ}

def Moves (R : ℝ) (f g : V j → V j) : Prop :=
  ∃ F : Squeeze j R, ∀ x, ‖x‖ ≤ 1 → F.e (f x,1) = (g x,1)

theorem Moves.symm {f g : V j → V j} (h : Moves R f g) : Moves R g f := by
  obtain ⟨F,h⟩ := h
  exact ⟨F.inverse,fun x hx => F.e.symm_apply_eq.mpr (h x hx).symm⟩

theorem Moves.trans {f g h : V j → V j} (p : Moves R f g) (q : Moves R g h) :
    Moves R f h := by
  obtain ⟨F,p⟩ := p
  obtain ⟨G,q⟩ := q
  exact ⟨F.trans G,fun x hx => (congrArg G.e (p x hx)).trans (q x hx)⟩

theorem step {r : ℝ} (hr : 0 < r) (lt : r < R) (g : V j → V j)
    (hg : ContDiff ℝ ∞ g) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ F : Squeeze j R,
      ∀ x, ‖x‖ ≤ r → F.e (x,1) = (x + t • g x,1) := by
  let u : ContDiffBump (0 : V j) := ⟨r,R,hr,lt⟩
  let v : ContDiffBump (0 : ℝ) := ⟨1,2,zero_lt_one,by norm_num⟩
  let f := fun p : ℝ × V j × ℝ =>
    (p.2.1 + (p.1 * p.2.2 * u p.2.1 * v p.2.2) • g p.2.1,p.2.2)
  have sm : ContDiff ℝ ∞ f := by
    have a : ContDiff ℝ ∞ u := u.contDiff
    have b : ContDiff ℝ ∞ v := v.contDiff
    unfold f
    fun_prop
  have out (t : ℝ) (x : V j) (y : ℝ) (h : R ≤ ‖x‖) : f (t,x,y) = (x,y) := by
    have e : u x = 0 := u.zero_of_le_dist (by rw [dist_zero_right]; exact h)
    simp [f,e]
  have near := BallTube.RimAlignment.ambientStep f
    ((isCompact_closedBall (0:V j) R).prod (isCompact_closedBall (0:ℝ) 2))
    (a := 0) (fun x => by simp [f])
    (fun t p hp => by
      by_cases h : R ≤ ‖p.1‖
      · exact out t _ _ h
      have e : v p.2 = 0 := v.zero_of_le_dist (le_of_not_gt fun m =>
        hp ⟨mem_closedBall_zero_iff.mpr (not_le.mp h).le,m.le⟩)
      simp [f,e]) (fun _ _ => ⟨univ,isOpen_univ,mem_univ _,sm.contDiffOn⟩)
  filter_upwards [near] with t ht
  obtain ⟨F,eq,fw,bw⟩ := ht
  refine ⟨⟨F,fw,bw,fun p => by rw [eq],fun x => by rw [eq]; simp [f],
    fun x y h => (eq _).trans (out _ _ _ h)⟩,?_⟩
  intro x hx
  have e : u x = 1 := u.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx)
  have h : v 1 = 1 := v.one_of_mem_closedBall (by simp [v])
  exact (eq _).trans (by simp [f,e,h])

def mix (A B : V j →L[ℝ] V j) (t : ℝ) := (1-t) • A + t • B

theorem interpolate {r : ℝ} (hr : 0 < r) (lt : r < R) (A B : V j →L[ℝ] V j)
    (a : ∀ x, ‖x‖ ≤ 1 → ‖A x‖ ≤ r) (b : ∀ x, ‖x‖ ≤ 1 → ‖B x‖ ≤ r)
    (inj : ∀ t ∈ Icc (0:ℝ) 1, Function.Injective (mix A B t)) : Moves R A B := by
  have m : Moves R (mix A B 0) (mix A B 1) := by
    refine isPreconnected_Icc.induction₂ (fun s t => Moves R (mix A B s) (mix A B t)) ?_
      (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    intro t ht
    let T := mix A B t
    let e := (LinearEquiv.ofBijective T.toLinearMap
      ⟨inj t ht,LinearMap.injective_iff_surjective.mp (inj t ht)⟩).toContinuousLinearEquiv
    let g := fun y => B (e.symm y) - A (e.symm y)
    have hg : ContDiff ℝ ∞ g := (B.contDiff.comp e.symm.contDiff).sub (A.contDiff.comp e.symm.contDiff)
    apply Eventually.filter_mono nhdsWithin_le_nhds
    have tend : Tendsto (fun s : ℝ => s-t) (𝓝 t) (𝓝 0) := by
      simpa using (continuousAt_id (x := t)).sub_const t
    filter_upwards [tend.eventually (step hr lt g hg)] with s hs
    obtain ⟨F,hF⟩ := hs
    refine ⟨F,fun x hx => ?_⟩
    have bound : ‖T x‖ ≤ r := by
      change ‖(1-t) • A x + t • B x‖ ≤ r
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
      nlinarith [mul_le_mul_of_nonneg_left (a x hx) (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left (b x hx) ht.1]
    refine (hF (T x) bound).trans ?_
    have eg : g (T x) = B x - A x := by
      change B (e.symm (e x)) - A (e.symm (e x)) = _
      rw [e.symm_apply_apply]
    rw [eg]
    refine Prod.ext ?_ rfl
    change (1-t) • A x + t • B x + (s-t) • (B x - A x) = (1-s) • A x + s • B x
    module
  simpa [mix] using m

theorem toOrthogonal (A : V j ≃L[ℝ] V j) (h : ∀ x, ‖x‖ ≤ 1 → ‖A x‖ ≤ 1) :
    ∃ Q : Rotate.O j, Moves 2 A Q := by
  obtain ⟨Q,hQ⟩ := ChartRescale.polar A
  refine ⟨Q,interpolate (r := 1) zero_lt_one (by norm_num)
    A.toContinuousLinearMap Q.toContinuousLinearEquiv.toContinuousLinearMap h
    (fun x hx => (Q.norm_map x).le.trans hx) ?_⟩
  exact fun _ ht => ChartRescale.mix_injective A Q hQ ht

end Deform

namespace Round
open Metric
variable (L : Frame r)
abbrev Space (k r : ℕ) := V (k+1) × V r
abbrev Coordinates (k r : ℕ) := V (k+1) × V (r+1)

def place (p : Coordinates k r) : Space k r :=
  ((1-(L p.2).1) • p.1,(L p.2).2)

def read (p : Space k r) : Coordinates k r :=
  (‖p.1‖⁻¹ • p.1,L.symm (1-‖p.1‖,p.2))

def Safe := ∀ v : V (r+1), ‖v‖ < 3 → (L v).1 < 1

theorem radius (h : Safe L) {p : Coordinates k r} (a : ‖p.1‖ = 1) (b : ‖p.2‖ < 3) :
    ‖(place L p).1‖ = 1-(L p.2).1 := by
  simp only [place,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr (h _ b)),a,mul_one]

theorem back (h : Safe L) {p : Coordinates k r} (a : ‖p.1‖ = 1) (b : ‖p.2‖ < 3) :
    read L (place L p) = p := by
  rw [read,radius L h a b,sub_sub_cancel]
  exact Prod.ext (inv_smul_smul₀ (sub_pos.mpr (h _ b)).ne' _) (L.symm_apply_apply _)

def valid (k : ℕ) (r : ℕ) := {p : Space k r | p.1 ≠ 0}

theorem readSmooth : ContDiffOn ℝ ∞ (read L) (valid k r) := by
  have hn : ContDiffOn ℝ ∞ (fun p : Space k r => ‖p.1‖) (valid k r) :=
    contDiffOn_fst.norm ℝ (fun _ h => h)
  exact (hn.inv (fun _ h => norm_ne_zero_iff.mpr h) |>.smul contDiffOn_fst).prodMk
    (L.symm.contDiff.comp_contDiffOn ((contDiffOn_const.sub hn).prodMk contDiffOn_snd))

theorem placeSmooth : ContDiff ℝ ∞ (place L (k := k)) := by
  unfold place
  fun_prop

def val (p : Tube (k+1) (r+1) 3) : Coordinates k r := (p.1.val,p.2.val)

theorem inside (h : Safe L) (p : Tube (k+1) (r+1) 3) :
    place L (val p) ∈ valid k r := by
  have w := mem_ball_zero_iff.mp p.2.property
  exact norm_pos_iff.mp ((radius L h (p := val p) p.1.property w).symm ▸
    (sub_pos.mpr (h _ w)))

theorem product (h : Safe L) : openProduct (tubePlots (k+1) (r+1) 3)
    (ambient id) (place L ∘ val) := by
  let T := Tube (k+1) (r+1) 3
  have o : IsOpen (valid k r) := isOpen_ne_fun continuous_fst continuous_const
  have ev : IsEmbedding (val (k := k) (r := r)) :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  have inv (p : T) : read L (place L (val p)) = val p :=
    back L h p.1.property (mem_ball_zero_iff.mp p.2.property)
  have emb : IsEmbedding (place L ∘ (val (k := k))) := by
    let u : T → valid k r := fun p => ⟨_,inside L h p⟩
    have cu : Continuous u :=
      ((placeSmooth L).continuous.comp ev.continuous).subtype_mk _
    have cr : Continuous (read L ∘ (Subtype.val : valid k r → _)) :=
      continuousOn_iff_continuous_domRestrict.mp (readSmooth L).continuousOn
    have eu := IsEmbedding.of_comp cu cr (show IsEmbedding ((read L ∘ Subtype.val) ∘ u) by
      rw [show (read L ∘ Subtype.val) ∘ u = val from funext inv]
      exact ev)
    exact IsEmbedding.subtypeVal.comp eu
  refine ⟨⟨emb,?_⟩,?_⟩
  · have eq : range (place L ∘ (val (k := k))) =
        valid k r ∩ read L ⁻¹' (Prod.snd ⁻¹' ball 0 3) := by
      ext p
      constructor
      · rintro ⟨q,rfl⟩
        refine ⟨inside L h q,?_⟩
        rw [Function.comp_apply,mem_preimage,inv]
        exact q.2.property
      rintro ⟨hp,hp'⟩
      have u : p.1 ≠ 0 := hp
      let q : T := (⟨(read L p).1,by
        change ‖‖p.1‖⁻¹ • p.1‖ = 1
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr u)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr u)]⟩,⟨(read L p).2,hp'⟩)
      refine ⟨q,?_⟩
      change place L (read L p) = p
      simp [place,read,smul_inv_smul₀ (norm_ne_zero_iff.mpr u)]
    rw [eq]
    exact (readSmooth L).continuousOn.isOpen_inter_preimage o
      (isOpen_ball.preimage continuous_snd)
  intro z n s f x _
  have eq : ambient val s f x ↔ tubePlots (k+1) (r+1) 3 s f x :=
    Quadratic.ambientPair f
  refine eq.symm.trans ⟨fun v => Surgery.Radial.ambient_comp v isOpen_univ
    (mem_univ _) (placeSmooth L).contDiffOn,fun v => ?_⟩
  change ambient (place L ∘ val) s f x at v
  exact Quadratic.ambientMap v o (inside L h _) (readSmooth L) inv

def tube (h : Safe L) (φ : DiskChart H a k r)
    (hφ : openProduct (ambient id) (plotsOn C _) φ) : Extended H a (roundWall φ L 1) where
  radius := 3
  large := by norm_num
  chart := φ ∘ place L ∘ val
  product := ⟨hφ.1.comp (product L h).1,fun z n s f x hx =>
    ((product L h).2 z n s f x hx).trans (hφ.2 _ n s ((place L ∘ val) ∘ f) x rfl)⟩
  onWall p := by simp only [roundWall,one_smul]; rfl

end Round

def scale (j : ℕ) {s : ℝ} (h : 0 < s) : V j ≃L[ℝ] V j where
  toFun x := s • x
  invFun x := s⁻¹ • x
  left_inv x := inv_smul_smul₀ h.ne' _
  right_inv x := smul_inv_smul₀ h.ne' _
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem safeSmall (L : Frame r) : ∃ ε : ℝ, 0 < ε ∧
    ∀ s : ℝ, ∀ hs : 0 < s, s < ε → Round.Safe ((scale _ hs).trans L) := by
  obtain ⟨u,hu,sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (L.continuous.fst.continuousAt.eventually
      (isOpen_Iio.eventually_mem (show (L 0).1 ∈ Iio (1:ℝ) by simp)))
  refine ⟨u/3,by positivity,fun s hs lt v hv => sub ?_⟩
  rw [mem_ball_zero_iff]
  change ‖s • v‖ < u
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  nlinarith

theorem fitSmall (T : V j ≃L[ℝ] V j) : ∃ δ : ℝ, 0 < δ ∧
    ∀ u : ℝ, ∀ hu : 0 < u, u < δ → ∀ x, ‖x‖ ≤ 1 → ‖((scale _ hu).trans T) x‖ ≤ 1 := by
  obtain ⟨δ,hδ,sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (T.continuous.continuousAt.eventually (Metric.isOpen_ball.eventually_mem
      (show T 0 ∈ Metric.ball (0:V j) 1 by simp)))
  refine ⟨δ,hδ,fun u hu lt x hx => (mem_ball_zero_iff.mp (sub ?_)).le⟩
  rw [mem_ball_zero_iff]
  change ‖u • x‖ < δ
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hu]
  exact (mul_le_of_le_one_right hu.le hx).trans_lt lt

theorem adjust (D : Linked H a b c k r) {φ : DiskChart H a k r}
    (hφ : openProduct (ambient id) (plotsOn C _) φ)
    (L : Frame r) (hL : Round.Safe L) (T : V (r+1) ≃L[ℝ] V (r+1))
    (fit : ∀ x, ‖x‖ ≤ 1 → ‖T x‖ ≤ 1)
    (eq : D.P.foot = roundWall φ (T.trans L) 1) :
    ∃ E : Linked H a b c k r, E.P.foot = roundWall φ L 1 := by
  obtain ⟨Q,S,step⟩ := Deform.toOrthogonal T fit
  let A := Round.tube L hL φ hφ
  obtain ⟨M,_,act⟩ := S.extend A (by change (2:ℝ) < 3; norm_num)
  obtain ⟨E,move⟩ := D.move M.isotopy
  have e (p : Wall (k+1) (r+1)) : E.P.foot p =
      (φ (Round.place L (p.1.val,Q p.2.val))).val := by
    let z : Tube (k+1) (r+1) A.radius :=
      (p.1,⟨T p.2.val,mem_ball_zero_iff.mpr ((fit _ p.2.property).trans_lt A.large)⟩)
    let w : level H.h a := ⟨_,D.P.left.2.1 (mem_range_self p)⟩
    have ew : w = A.chart z := by
      apply Subtype.ext
      change D.P.foot p = _
      rw [eq,roundWall,one_smul]
      rfl
    rw [move]
    change (M.e (w,1)).1.val = _
    rw [ew,act (z,1)]
    exact congrArg (fun y : V (r+1) × ℝ =>
      (φ (Round.place L (p.1.val,y.1))).val) (step p.2.val p.2.property)
  refine ⟨Rotate.linked (LinearIsometryEquiv.refl ℝ _) Q.symm E,?_⟩
  funext p
  change E.P.foot (Rotate.wallMap _ Q.symm p) = _
  rw [e,roundWall,one_smul]
  change (φ (Round.place L (p.1.val,Q (Q.symm p.2.val)))).val = _
  rw [Q.apply_symm_apply]
  rfl

theorem sameChart (D : Linked H a b c k r) {φ : DiskChart H a k r}
    (hφ : openProduct (ambient id) (plotsOn C _) φ) {L₀ : Frame r} (g : Germ D φ L₀)
    (L : Frame r) (hL : Round.Safe L) :
    ∃ E : Linked H a b c k r, E.P.foot = roundWall φ L 1 := by
  obtain ⟨δ,hδ,fit⟩ := fitSmall (L₀.trans L.symm)
  obtain ⟨E,u,hu,lt,eq⟩ := compress D g hδ
  apply adjust E hφ L hL _ (fit u hu lt)
  rw [eq]
  funext p
  simp only [roundWall,one_smul,ContinuousLinearEquiv.trans_apply,L.apply_symm_apply]
  rfl

namespace Patch
open Metric ReorderData.Lower
variable {R : ℝ} {U : Set (V j)}

abbrev PatchTrack (U : Set (V j)) := U × unitInterval
abbrev tests (U : Set (V j)) : Plots (PatchTrack U) :=
  pair (ambient Subtype.val) (ambient Subtype.val)

variable (F : Squeeze j R) (sub : closedBall (0 : V j) R ⊆ U)

include sub in
theorem stays (x : U) (t : unitInterval) : (F.e (x.val,t.val)).1 ∈ U := by
  by_cases h : ‖(F.e (x.val,t.val)).1‖ ≤ R
  · exact sub (mem_closedBall_zero_iff.mpr h)
  have eq := F.fixed _ (F.e (x.val,t.val)).2 (not_le.mp h).le
  have e : F.e (x.val,t.val) = (x.val,t.val) := F.e.injective eq
  rw [e]; exact x.property

def act (p : PatchTrack U) : PatchTrack U :=
  (⟨_,stays F sub p.1 p.2⟩,p.2)

theorem back (p : PatchTrack U) : act F.inverse sub (act F sub p) = p := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change (F.e.symm ((F.e (p.1.val,p.2.val)).1,p.2.val)).1 = _
  exact congrArg Prod.fst ((congrArg F.e.symm
    (Prod.ext rfl (F.time (p.1.val,p.2.val)).symm :
      ((F.e (p.1.val,p.2.val)).1,p.2.val) = F.e (p.1.val,p.2.val))).trans
        (F.e.symm_apply_apply _))

theorem cont : Continuous (act F sub) := by
  exact ((F.e.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))).fst.subtype_mk _).prodMk continuous_snd

def move : PatchTrack U ≃ₜ PatchTrack U where
  toFun := act F sub
  invFun := act F.inverse sub
  left_inv := back F sub
  right_inv := back F.inverse sub
  continuous_toFun := cont F sub
  continuous_invFun := cont _ _

theorem push {n} {s : Set (Euclidean n)} {g : s → PatchTrack U} {x}
    (h : tests U s g x) : tests U s (act F sub ∘ g) x := by
  have m : ambient (fun p : PatchTrack U => (p.1.val,p.2.val)) s g x :=
    (Quadratic.ambientPair g).mpr h
  exact ⟨Surgery.Radial.ambient_comp m isOpen_univ (mem_univ _) F.smooth.fst.contDiffOn,h.2⟩

theorem product : openProduct (tests U) (tests U) (move F sub) := by
  refine ⟨(move F sub).isOpenEmbedding,?_⟩
  intro z n s g x _
  refine ⟨fun h => push F sub h,fun h => ?_⟩
  have e := push F.inverse sub (g := act F sub ∘ g) h
  rwa [show act F.inverse sub ∘ act F sub ∘ g = g from funext fun _ => back F sub _] at e

include sub in
theorem extend {φ : U → level H.h a}
    (hφ : openProduct (ambient Subtype.val) (plotsOn C _) φ) :
    ∃ M : Motion H a, ∀ x : U,
      (M.e (φ x,1)).1 = φ (act F sub (x,1)).1 := by
  let := C.W.smooth.topologicalManifold.hausdorff
  let i := Prod.map φ (id : unitInterval → unitInterval)
  have prod : openProduct (tests U) (trackPlots H a) i :=
    ⟨hφ.1.prodMap IsOpenEmbedding.id,fun _ n s f x _ =>
      and_congr (hφ.2 _ n s (Prod.fst ∘ f) x rfl) Iff.rfl⟩
  let K := {x : U | ‖x.val‖ ≤ R}
  have cp : IsCompact K := by
    rw [IsInducing.subtypeVal.isCompact_iff]
    convert isCompact_closedBall (0 : V j) R using 1
    ext x
    rw [mem_closedBall_zero_iff]
    exact ⟨by rintro ⟨z,h,rfl⟩; exact h,fun h =>
      ⟨⟨x,sub (mem_closedBall_zero_iff.mpr h)⟩,h,rfl⟩⟩
  have fix (p : PatchTrack U) (hp : p ∉ K ×ˢ univ) : move F sub p = p := by
    have h : R ≤ ‖p.1.val‖ := le_of_not_gt fun e => hp ⟨e.le,mem_univ _⟩
    exact Prod.ext (Subtype.ext (congrArg Prod.fst (F.fixed _ p.2.val h))) rfl
  obtain ⟨e,he,onI,off⟩ := extendMotion (trackGerms H a) prod _ (product F sub)
    (cp.prod isCompact_univ) fix
  have time (p) : (e p).2 = p.2 := by
    by_cases m : p ∈ range i
    · obtain ⟨z,rfl⟩ := m
      rw [onI]; rfl
    rw [off _ m]
  have start (x) : e (x,0) = (x,0) := by
    by_cases m : x ∈ range φ
    · obtain ⟨z,rfl⟩ := m
      change e (i (z,0)) = i (z,0)
      rw [onI]
      exact congrArg i (Prod.ext (Subtype.ext (congrArg Prod.fst (F.start z.val))) rfl)
    exact off _ (by rintro ⟨p,h⟩; exact m ⟨p.1,congrArg Prod.fst h⟩)
  refine ⟨⟨e,he.2,time,start,_,cp.image (continuous_subtype_val.comp hφ.1.continuous),
    ?_⟩,fun x => congrArg Prod.fst (onI (x,1))⟩
  intro x t hx
  by_cases m : (x,t) ∈ range i
  · obtain ⟨p,hp⟩ := m
    have ne : p ∉ K ×ˢ univ := fun l => hx ⟨p.1,l.1,congrArg (fun y => y.1.val) hp⟩
    rw [← hp,onI,fix p ne]
  exact off _ m
end Patch

namespace Centers
open Metric
open private regularBox from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_4

def HasPatch (x : level H.h a) : Prop :=
  ∃ (U : Set (V d)) (φ : U → level H.h a), IsOpen U ∧
    ∃ h : (0 : V d) ∈ U, φ ⟨0,h⟩ = x ∧ openProduct (ambient Subtype.val) (plotsOn C _) φ

theorem interiorPatch (ha : 0 < a) (hb : a < 1) (x : level H.h a)
    (reg : ¬ IsCritical C.W.smooth H.h x.val) : HasPatch (H := H) x := by
  have hx : H.h x.val = a := x.property
  have int : x.val ∉ boundary C.W.smooth := by
    rw [← C.ends,← H.bottom,← H.top]
    exact fun h => h.elim (fun e => ha.ne (e.symm.trans hx)) (fun e => hb.ne (hx.symm.trans e))
  obtain ⟨e,box,m,zero,_,height⟩ := regularBox (k := d) (l := 0) rfl
    H.morse.1 int reg (univ_mem)
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let i : V d → Birth.Space d 0 := fun y => (L y,0,0)
  have si : ContDiff ℝ ∞ i := L.contDiff.prodMk contDiff_const
  have ei : IsEmbedding i := IsEmbedding.of_comp si.continuous continuous_fst L.toHomeomorph.isEmbedding
  let U := i ⁻¹' e.target
  have o : IsOpen U := e.open_target.preimage si.continuous
  have z : (0:V d) ∈ U := by
    change (L 0,0,0) ∈ e.target
    rw [map_zero]
    have w := e.map_source m
    rw [zero] at w
    exact w
  let f : U → C.W.X := fun y => e.symm (i y.val)
  have fe (y : U) : e (f y) = i y.val := e.right_inv y.property
  have fs (y : U) : f y ∈ e.source := e.map_target y.property
  have fl (y : U) : H.h (f y) = a := by
    have t := height _ (fs y)
    rw [fe,hx] at t
    exact sub_eq_zero.mp t.symm
  let φ : U → level H.h a := fun y => ⟨f y,fl y⟩
  refine ⟨U,φ,o,z,Subtype.ext ?_,?_⟩
  · change e.symm (L 0,0,0) = _
    rw [map_zero]
    exact (congrArg e.symm zero.symm).trans (e.left_inv m)
  have emb : IsEmbedding f := e.symm.isEmbedding_restrict.comp
    (show IsEmbedding (fun y : U => (⟨i y.val,y.property⟩ : e.target)) from
      IsEmbedding.subtypeVal.of_comp_iff.mp (ei.comp IsEmbedding.subtypeVal))
  have rangeEq : range φ = Subtype.val ⁻¹' e.source := by
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      exact fs p
    intro hy
    have ht := height y.val hy
    rw [hx,show H.h y.val = a from y.property,sub_self] at ht
    have q : i (L.symm (e y.val).1) = e y.val :=
      Prod.ext (L.apply_symm_apply _) (Prod.ext (Subsingleton.elim _ _) ht.symm)
    exact ⟨⟨_,show i (L.symm (e y.val).1) ∈ e.target by rw [q]; exact e.map_source hy⟩,
      Subtype.ext ((congrArg e.symm q).trans (e.left_inv hy))⟩
  refine ⟨⟨IsEmbedding.subtypeVal.of_comp_iff.mp emb,rangeEq.symm ▸ e.open_source.preimage continuous_subtype_val⟩,?_⟩
  obtain ⟨c,hc,j,sj,ij,eq⟩ := box
  have coord (y : U) : j (c (f y)).val = i y.val := (eq _ (fs y)).2.2.2.symm.trans (fe y)
  intro w n s g t _
  change ambient Subtype.val s g t ↔ charts C.W.smooth s (f ∘ g) t
  refine Iff.trans ?_ (DGlue.testChart C.W.smooth hc s (f ∘ g) t (eq _ (fs _)).1).symm
  constructor
  · intro h
    refine ⟨emb.continuous.continuousAt.comp (Quadratic.ambientContinuous IsEmbedding.subtypeVal h),?_⟩
    have hi := Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) si.contDiffOn
    change ambient (fun y : U => (c (f y)).val) s g t
    refine Quadratic.ambientMap hi j.open_target ?_ ij ?_
    · change i (g t).val ∈ j.target
      rw [← coord]
      exact j.map_source (eq _ (fs _)).2.2.1
    intro y
    change j.symm (i y.val) = _
    rw [← coord,j.left_inv (eq _ (fs y)).2.2.1]
  intro h
  have v : ambient (fun y : U => (c (f y)).val) s g t := h.2
  have hi : ambient (i ∘ Subtype.val) s g t :=
    Quadratic.ambientMap v j.open_source (eq _ (fs (g t))).2.2.1 sj coord
  exact Quadratic.ambientMap hi isOpen_univ (mem_univ _) (L.symm.contDiff.comp contDiff_fst).contDiffOn
    (fun y => L.symm_apply_apply y.val)

theorem translate {R : ℝ} (y : V j) (hy : ‖y‖ < R) :
    ∃ F : Squeeze j R, F.e (0,1) = (y,1) := by
  obtain ⟨r,lt,hr⟩ := exists_between hy
  let f := fun t : ℝ => fun _ : V j => t • y
  have m : Deform.Moves R (f 0) (f 1) := by
    refine isPreconnected_Icc.induction₂ (fun s t => Deform.Moves R (f s) (f t)) ?_
      (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    intro t ht
    apply Eventually.filter_mono nhdsWithin_le_nhds
    have tend : Tendsto (fun s : ℝ => s-t) (𝓝 t) (𝓝 0) := by
      simpa using (continuousAt_id (x := t)).sub_const t
    filter_upwards [tend.eventually (Deform.step ((norm_nonneg y).trans_lt lt) hr
      (fun _ : V j => y) contDiff_const)] with s hs
    obtain ⟨F,eq⟩ := hs
    have bound : ‖t • y‖ ≤ r := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg y) ht.2).trans lt.le
    refine ⟨F,fun x _ => (eq _ bound).trans ?_⟩
    simp [f,sub_smul]
  obtain ⟨F,h⟩ := m
  exact ⟨F,by simpa [f] using h 0 (by simp)⟩

theorem patches (P : Piece H a b k j) (x : level H.h a) : HasPatch (H := H) x := by
  obtain ⟨ha,ab,hb⟩ := P.interval
  obtain ⟨z,hz,_,only⟩ := P.critical
  have t := P.time z
  rw [hz] at t
  simp [QuadraticData.f] at t
  obtain ⟨v,av,vz⟩ := exists_between (show a < H.h (P.inner z) by linarith)
  have reg : regular C H.h a v := by
    intro x hx hc
    have m := (only x ⟨hx.1,hx.2.trans (by linarith)⟩).mp hc
    exact vz.not_ge (m ▸ (show H.h x ≤ v from hx.2))
  have hv : v < 1 := by linarith
  obtain ⟨g,hg,_⟩ := SideMorse.transport H ha av.le hv.le reg
  have e : H.h (g.symm x).val = v := (g.symm x).property
  obtain ⟨U,φ,o,m,eq,hφ⟩ := interiorPatch (H := H) (ha.trans_lt av) hv (g.symm x)
    (reg _ ⟨av.le.trans e.ge,e.le⟩)
  refine ⟨U,g ∘ φ,o,m,by rw [Function.comp_apply,eq,g.apply_symm_apply],
    ⟨g.isOpenEmbedding.comp hφ.1,?_⟩⟩
  intro z n s f y h
  exact (hφ.2 z n s f y h).trans (hg.1 _ n s (φ ∘ f) y rfl)

def Reach (H : Height C) (a : ℝ) (x y : level H.h a) : Prop :=
  ∃ M : Motion H a, M.e (x,1) = (y,1)

theorem reach (P : Piece H a b k j) {x y : level H.h a} (h : Joined x y) :
    Reach H a x y := by
  have step (p : level H.h a) : ∀ᶠ q in 𝓝 p, Reach H a p q := by
    obtain ⟨U,φ,o,m,e,hφ⟩ := patches P p
    obtain ⟨R,hR,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds m)
    rw [← e,← hφ.1.map_nhds_eq]
    rw [eventually_map]
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (isOpen_ball.eventually_mem (show (⟨0,m⟩ : U).val ∈ ball (0 : V d) R from mem_ball_self hR))]
      with z hz
    obtain ⟨F,hF⟩ := translate z.val (mem_ball_zero_iff.mp hz)
    obtain ⟨M,eq⟩ := Patch.extend F sub hφ
    refine ⟨M,Prod.ext ((eq _).trans (congrArg φ (Subtype.ext (congrArg Prod.fst hF)))) (M.time _)⟩
  have r : Reach H a (h.somePath 0) (h.somePath 1) := by
    refine isPreconnected_univ.induction₂ (fun s t => Reach H a (h.somePath s) (h.somePath t))
      (fun s _ => Eventually.filter_mono nhdsWithin_le_nhds
        (h.somePath.continuous.continuousAt.eventually (step _))) ?_ ?_ (mem_univ _) (mem_univ _)
    · rintro _ _ _ _ _ _ ⟨F,f⟩ ⟨G,g⟩
      exact ⟨F.thenDo G,(congrArg G.e f).trans g⟩
    rintro _ _ _ _ ⟨F,f⟩
    exact ⟨F.inverse,F.e.symm_apply_eq.mpr f.symm⟩
  simpa using r
end Centers

namespace Local
open Metric ChartRescale
def Related (f g : V j → V j) : Prop :=
  ∃ F : Squeeze j 2, ∀ᶠ x in 𝓝 (0 : V j), F.e (f x,1) = (g x,1)

theorem Related.symm {f g : V j → V j} (h : Related f g) : Related g f := by
  obtain ⟨F,h⟩ := h
  exact ⟨F.inverse,h.mono fun _ e => F.e.symm_apply_eq.mpr e.symm⟩

theorem Related.trans {f g h : V j → V j} (p : Related f g) (q : Related g h) :
    Related f h := by
  obtain ⟨F,p⟩ := p
  obtain ⟨G,q⟩ := q
  exact ⟨F.trans G,(p.and q).mono fun _ e => (congrArg G.e e.1).trans e.2⟩

theorem global {f : V j → V j} (h : ∀ᶠ x in 𝓝 (0 : V j), ContDiffAt ℝ ∞ f x) :
    ∃ g, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 (0 : V j)] f := by
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let u : ContDiffBump (0 : V j) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun x => u x • f x,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases m : x ∈ tsupport u
    · rw [u.tsupport_eq] at m
      exact u.contDiffAt.smul (sub m)
    refine (contDiffAt_const (c := (0 : V j))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp m] with y hy
    simp [show u y = 0 from hy]
  filter_upwards [u.eventuallyEq_one] with y hy
  simp [show u y = 1 from hy]

theorem straighten (J : V j → V j) (A : V j ≃L[ℝ] V j) (h0 : J 0 = 0)
    (hs : ∀ᶠ x in 𝓝 (0 : V j), ContDiffAt ℝ ∞ J x)
    (hd : HasFDerivAt J (A : V j →L[ℝ] V j) 0) : ∃ Q : Rotate.O j, Related J Q := by
  obtain ⟨Q,hp⟩ := polar A
  let H := fun t : ℝ => fun x => (1-t) • J x + t • Q x
  have path : Related (H 0) (H 1) := by
    refine isPreconnected_Icc.induction₂ (fun s t => Related (H s) (H t)) ?_
      (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    intro t ht
    have h : H t 0 = 0 := by simp [H,h0]
    have q := Q.toContinuousLinearEquiv.toContinuousLinearMap.contDiff (n := ∞)
    have d := (hd.const_smul (1-t)).add
      (Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := 0) |>.const_smul t)
    have inv : (fderiv ℝ (H t) 0).IsInvertible := by
      rw [show fderiv ℝ (H t) 0 = _ from d.fderiv]
      exact invertibleOfInjective _ (mix_injective A Q hp ht)
    obtain ⟨w,hw⟩ := inverseNearCompact (isCompact_singleton (x := (0:V j))) (H t)
      (by simpa using h) (fun x => ContDiffAt ℝ ∞ J x) (by
        rintro _ rfl
        exact ⟨inv,hs.mono fun _ hx => ⟨((contDiffAt_const (c := 1-t)).smul hx).add
          ((contDiffAt_const (c := t)).smul q.contDiffAt),hx⟩⟩)
    have iw := hw 0 rfl
    obtain ⟨g,hg,eg⟩ := global (f := fun y => Q (w y) - J (w y))
      (iw.mono fun y hy => (q.contDiffAt.comp y hy.2.1).sub (hy.2.2.2.2.2.comp y hy.2.1))
    have cont : Tendsto (H t) (𝓝 0) (𝓝 0) := by
      simpa only [h] using iw.self_of_nhds.1.continuousAt.tendsto
    apply Eventually.filter_mono nhdsWithin_le_nhds
    have tend : Tendsto (fun s : ℝ => s-t) (𝓝 t) (𝓝 0) := by
      simpa using (continuousAt_id (x := t)).sub_const t
    filter_upwards [tend.eventually (Deform.step zero_lt_one (by norm_num : (1:ℝ) < 2) g hg)]
      with s m
    obtain ⟨F,e⟩ := m
    refine ⟨F,?_⟩
    filter_upwards [cont.eventually eg,iw,cont.eventually
      (closedBall_mem_nhds (0:V j) zero_lt_one)] with x hx hy hb
    rw [e _ (mem_closedBall_zero_iff.mp hb),hx,hy.2.2.1]
    refine Prod.ext ?_ rfl
    change H t x + (s-t) • (Q x - J x) = H s x
    unfold H
    module
  exact ⟨Q,by simpa [H] using path⟩

open Submodule
open scoped RealInnerProductSpace
def ref (u : V j) : Rotate.O j := reflection (ℝ ∙ u)ᗮ

theorem formula (u x : V j) :
    ref u x = x - (2 * (⟪u,x⟫ / ‖u‖^2)) • u := by
  rw [ref,reflection_orthogonal_apply,reflection_singleton_apply,neg_sub,two_smul,
    mul_smul,two_smul]
  simp

theorem noOpposite {u v : V j} (h : ⟪u,v⟫ ≠ 0) {x : V j}
    (eq : ref u x + ref v x = 0) : x = 0 := by
  have hu : u ≠ 0 := by intro e; simp [e] at h
  have hv : v ≠ 0 := by intro e; simp [e] at h
  rw [formula,formula] at eq
  have e := congrArg (fun y => ⟪u,y⟫) eq
  simp only [inner_add_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    inner_zero_right] at e
  have z : 2 * (⟪v,x⟫ / ‖v‖^2) = 0 := by
    apply (mul_eq_zero.mp (show 2 * (⟪v,x⟫ / ‖v‖^2) * ⟪u,v⟫ = 0 by
      rw [mul_assoc 2 (⟪u,x⟫ / ‖u‖^2),div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))] at e
      linarith)).resolve_right h
  have e' := congrArg (fun y => ⟪v,y⟫) eq
  simp only [inner_add_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    inner_zero_right,z,zero_mul,real_inner_comm u v] at e'
  have vx : ⟪v,x⟫ = 0 := by
    have t := (mul_eq_zero.mp z).resolve_left (by norm_num)
    exact (div_eq_zero_iff.mp t).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))
  have w : 2 * (⟪u,x⟫ / ‖u‖^2) = 0 :=
    (mul_eq_zero.mp (show 2 * (⟪u,x⟫ / ‖u‖^2) * ⟪u,v⟫ = 0 by linarith)).resolve_right h
  rw [w,z,zero_smul,zero_smul,sub_zero,← two_smul ℝ] at eq
  exact (smul_eq_zero.mp eq).resolve_left (by norm_num)

theorem relates {u v : V j} (h : ⟪u,v⟫ ≠ 0) : Related (ref u) (ref v) := by
  let A := (ref u).toContinuousLinearEquiv.toContinuousLinearMap
  let B := (ref v).toContinuousLinearEquiv.toContinuousLinearMap
  have inj (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Function.Injective (Deform.mix A B t) := by
    intro x y eq
    apply sub_eq_zero.mp
    have e : (1-t) • ref u (x-y) + t • ref v (x-y) = 0 := by
      change Deform.mix A B t (x-y) = 0
      rw [map_sub,eq,sub_self]
    by_contra ne
    have l := congrArg norm (eq_neg_of_add_eq_zero_left e)
    rw [norm_neg,norm_smul,norm_smul,(ref u).norm_map,(ref v).norm_map,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)] at l
    have w := mul_right_cancel₀ (norm_ne_zero_iff.mpr ne) l
    rw [w,← smul_add] at e
    exact ne (noOpposite h ((smul_eq_zero.mp e).resolve_left (by linarith)))
  obtain ⟨F,e⟩ := Deform.interpolate zero_lt_one (by norm_num : (1:ℝ) < 2) A B
    (fun x hx => ((ref u).norm_map x).le.trans hx)
    (fun x hx => ((ref v).norm_map x).le.trans hx) inj
  refine ⟨F,?_⟩
  filter_upwards [closedBall_mem_nhds (0:V j) zero_lt_one] with x hx
  exact e x (mem_closedBall_zero_iff.mp hx)

theorem reflections {u v : V j} (hu : u ≠ 0) (hv : v ≠ 0) : Related (ref u) (ref v) := by
  by_cases h : ⟪u,v⟫ = 0
  · have m : ⟪u,u+v⟫ ≠ 0 := by rw [inner_add_right,h,add_zero]; exact inner_self_ne_zero.mpr hu
    have n : ⟪u+v,v⟫ ≠ 0 := by rw [inner_add_left,h,zero_add]; exact inner_self_ne_zero.mpr hv
    exact (relates m).trans (relates n)
  exact relates h

theorem Related.pre {f g : V j → V j} (h : Related f g) (A : Rotate.O j) :
    Related (f ∘ A) (g ∘ A) := by
  obtain ⟨F,e⟩ := h
  have t : Tendsto A (𝓝 0) (𝓝 0) := by simpa using (A.continuous.tendsto 0)
  exact ⟨F,t.eventually e⟩

theorem refl (A : Rotate.O j) : Related A A := ⟨.id _ _,Eventually.of_forall fun _ => rfl⟩

theorem reduction (Q : Rotate.O j) (v : V j) (hv : v ≠ 0) :
    Related Q id ∨ Related Q (ref v) := by
  obtain ⟨l,len,e⟩ := Q.reflections_generate_dim
  clear len
  change Q = (l.map ref).prod at e
  subst Q
  induction l using List.reverseRecOn with
  | nil => exact .inl (refl 1)
  | append_singleton l u ih =>
    rw [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]
    by_cases h : u = 0
    · have eq : ref u = 1 := by
        ext x
        simp [formula,h]
      rwa [eq,mul_one]
    rcases ih with e|e
    · exact .inr ((e.pre (ref u)).trans (reflections h hv))
    left
    have p := (e.pre (ref u)).trans ((reflections hv h).pre (ref u))
    rwa [show (⇑(ref u) ∘ ⇑(ref u)) = id from funext fun x => reflection_reflection _ _] at p
end Local

namespace Compare
open scoped RealInnerProductSpace
open Local
abbrev Hilb (k r : ℕ) := WithLp 2 (Round.Space k r)
abbrev dim (k r : ℕ) := Module.finrank ℝ (Hilb k r)
def ortho (k r : ℕ) : Hilb k r ≃ₗᵢ[ℝ] V (dim k r) :=
  (stdOrthonormalBasis ℝ (Hilb k r)).repr
def encode (k r : ℕ) : Round.Space k r ≃L[ℝ] V (dim k r) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (V (k+1)) (V r)).symm.trans
    (ortho k r).toContinuousLinearEquiv

theorem reflect (u : V (k+1)) (x : Round.Space k r) :
    ref (encode k r (u,0)) (encode k r x) = encode k r (ref u x.1,x.2) := by
  have inn : ∀ y : Round.Space k r, ⟪encode k r (u,0),encode k r y⟫ = ⟪u,y.1⟫ := by
    intro y
    change ⟪ortho k r (WithLp.toLp 2 (u,0)),ortho k r (WithLp.toLp 2 y)⟫ = _
    rw [(ortho k r).inner_map_map]
    change ⟪u,y.1⟫ + ⟪(0:V r),y.2⟫ = _
    rw [inner_zero_left,add_zero]
  have sq := inn (u,0)
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at sq
  rw [formula,formula,inn,sq,← map_smul,← map_sub]
  apply congrArg (encode k r)
  exact Prod.ext rfl (by simp)

theorem orient (Q : Rotate.O (dim k r)) :
    ∃ (A : Rotate.O (k+1)) (f : V (dim k r) → V (dim k r)), Related Q f ∧
      ∀ x, f (encode k r x) = encode k r (A x.1,x.2) := by
  obtain ⟨u,hu⟩ := exists_ne (0:V (k+1))
  have ne : encode k r (u,0) ≠ 0 := by simp [hu]
  rcases reduction Q _ ne with h|h
  · exact ⟨LinearIsometryEquiv.refl ℝ _,id,h,fun _ => rfl⟩
  exact ⟨ref u,_,h,reflect u⟩

theorem linearChart {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (e : E ≃L[ℝ] G) :
    openProduct (ambient id) (ambient id) e := by
  refine ⟨e.toHomeomorph.isOpenEmbedding,?_⟩
  intro z n s f x _
  constructor
  · rintro ⟨U,o,m,g,h,a⟩
    refine ⟨U,o,m,e ∘ g,e.contDiff.comp_contDiffOn h,?_⟩
    filter_upwards [a] with y hy
    exact congrArg e hy
  rintro ⟨U,o,m,g,h,a⟩
  refine ⟨U,o,m,e.symm ∘ g,e.symm.contDiff.comp_contDiffOn h,?_⟩
  filter_upwards [a] with y hy
  exact (congrArg e.symm hy).trans (e.symm_apply_apply _)

abbrev Good (φ : V j → level H.h a) :=
  openProduct (ambient id) (plotsOn C _) φ

variable {φ ψ : V j → level H.h a}

theorem test (hφ : Good (H := H) (a := a) φ) (hψ : Good (H := H) (a := a) ψ)
    {f : V j → V j} {x : V j} (e : ∀ᶠ y in 𝓝 x, φ (f y) = ψ y) :
    ContDiffAt ℝ ∞ f x := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin j => ℝ)
  let s := (univ : Set (Euclidean j))
  let y : s := ⟨L x,mem_univ _⟩
  let p : s → V j := L.symm ∘ Subtype.val
  have cp : Continuous p := L.symm.continuous.comp continuous_subtype_val
  have py : p y = x := L.symm_apply_apply _
  have t : Tendsto p (𝓝 y) (𝓝 x) := by rw [← py]; exact cp.continuousAt
  have u : ambient id s p y := ⟨univ,isOpen_univ,mem_univ _,L.symm,
    L.symm.contDiff.contDiffOn,EventuallyEq.rfl⟩
  have v := (hψ.2 _ j s p y rfl).mp u
  have eq : Subtype.val ∘ φ ∘ f ∘ p =ᶠ[𝓝 y] Subtype.val ∘ ψ ∘ p :=
    (t.eventually e).mono fun _ h => congrArg Subtype.val h
  have w := (hφ.2 _ j s (f ∘ p) y rfl).mpr ((DGlue.chartsCongr _ eq).mpr v)
  obtain ⟨U,o,m,g,hg,eg⟩ := w
  refine ((hg.contDiffAt (o.mem_nhds m)).comp x L.contDiff.contDiffAt).congr_of_eventuallyEq ?_
  let q : V j → s := fun z => ⟨L z,mem_univ _⟩
  have tq : Tendsto q (𝓝 x) (𝓝 y) := (L.continuous.subtype_mk _).continuousAt
  filter_upwards [tq.eventually eg] with z hz
  change g (L z) = f (L.symm (L z)) at hz
  rw [L.symm_apply_apply] at hz
  exact hz.symm

theorem changeCoord (hφ : Good (H := H) (a := a) φ) (hψ : Good (H := H) (a := a) ψ)
    (e : ψ 0 = φ 0) :
    ∃ J : V j → V j, J 0 = 0 ∧ (∀ᶠ x in 𝓝 0, φ (J x) = ψ x) ∧
      (∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ J x) := by
  let J := Function.invFun φ ∘ ψ
  have eq : ∀ᶠ x in 𝓝 0, φ (J x) = ψ x := by
    filter_upwards [hψ.1.continuous.continuousAt.eventually
      (hφ.1.isOpen_range.eventually_mem (show ψ 0 ∈ range φ from ⟨0,e.symm⟩))] with x hx
    exact Function.invFun_eq hx
  exact ⟨J,hφ.1.injective (eq.self_of_nhds.trans e),eq,
    eq.eventually_nhds.mono fun _ h => test hφ hψ h⟩

theorem matchGerm (hφ : Good (H := H) (a := a) φ) (hψ : Good (H := H) (a := a) ψ)
    (e : ψ 0 = φ 0) :
    ∃ (Q : Rotate.O j) (F : Squeeze j 2),
      ∀ᶠ x in 𝓝 (0:V j), φ (F.e (Function.invFun φ (ψ x),1)).1 = φ (Q x) ∧
        φ (Function.invFun φ (ψ x)) = ψ x := by
  obtain ⟨J,hJ,eq,s⟩ := changeCoord hφ hψ e
  obtain ⟨K,hK,inv,t⟩ := changeCoord hψ hφ e.symm
  have tend := s.self_of_nhds.continuousAt.tendsto
  rw [hJ] at tend
  have left : K ∘ J =ᶠ[𝓝 0] id := by
    filter_upwards [tend.eventually inv,eq] with x hx h
    exact hψ.1.injective (hx.trans h)
  have dj := (s.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have dk := (t.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have w : HasFDerivAt K (fderiv ℝ K 0) (J 0) := by rw [hJ]; exact dk
  have der := ((w.comp 0 dj).congr_of_eventuallyEq left.symm).unique (hasFDerivAt_id (𝕜 := ℝ) 0)
  have inj : Function.Injective (fderiv ℝ J 0) := by
    have l : Function.LeftInverse (fderiv ℝ K 0) (fderiv ℝ J 0) :=
      fun x => DFunLike.congr_fun der x
    exact l.injective
  obtain ⟨A,hA⟩ := ChartRescale.invertibleOfInjective _ inj
  obtain ⟨Q,F,hF⟩ := straighten J A hJ s (by rw [hA]; exact dj)
  refine ⟨Q,F,?_⟩
  filter_upwards [hF,eq] with x hx he
  rw [← he,Function.leftInverse_invFun hφ.1.injective,hx]
  exact ⟨rfl,rfl⟩

theorem deploy (hφ : Good (H := H) (a := a) φ) {R : ℝ} (F : Squeeze j R) :
    ∃ M : Motion H a, ∀ x, M.e (φ x,1) = (φ (F.e (x,1)).1,1) := by
  let w : ↥(univ : Set (V j)) → level H.h a := φ ∘ Subtype.val
  have hw : openProduct (ambient Subtype.val) (plotsOn C _) w :=
    ⟨hφ.1.comp isOpen_univ.isOpenEmbedding_subtypeVal,fun _ n s f x _ =>
      hφ.2 _ n s (Subtype.val ∘ f) x rfl⟩
  obtain ⟨M,h⟩ := Patch.extend F (subset_univ _) hw
  exact ⟨M,fun x => Prod.ext (h ⟨x,mem_univ _⟩) (M.time _)⟩

theorem shrink {R t : ℝ} (hr : 0 < R) (ht : 0 < t) (le : t ≤ 1) :
    ∃ F : Squeeze j (R+1), ∀ x, ‖x‖ ≤ R → F.e (x,1) = (t • x,1) := by
  let I := ContinuousLinearMap.id ℝ (V j)
  let A := R • I
  let B := t • A
  have ba (x : V j) (h : ‖x‖ ≤ 1) : ‖A x‖ ≤ R := by
    change ‖R • x‖ ≤ R
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le h
  have bb (x : V j) (h : ‖x‖ ≤ 1) : ‖B x‖ ≤ R := by
    change ‖t • A x‖ ≤ R
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact (mul_le_of_le_one_left (norm_nonneg _) le).trans (ba x h)
  have inj (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : Function.Injective (Deform.mix A B s) := by
    have pos : 0 < 1-s+s*t := by nlinarith [hs.1,hs.2]
    have e (x) : Deform.mix A B s x = (1-s+s*t) • R • x := by
      change (1-s) • R • x + s • t • R • x = _
      rw [add_smul,mul_smul]
    intro x y h
    rw [e,e] at h
    exact smul_right_injective (V j) hr.ne' (smul_right_injective (V j) pos.ne' h)
  obtain ⟨F,h⟩ := Deform.interpolate hr (by linarith : R < R+1) A B ba bb inj
  refine ⟨F,fun x hx => ?_⟩
  have eq := h (R⁻¹ • x) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
    exact hx)
  change F.e (R • R⁻¹ • x,1) = (t • R • R⁻¹ • x,1) at eq
  rwa [smul_inv_smul₀ hr.ne'] at eq

theorem align (φ ψ : V (dim k r) → level H.h a)
    (hφ : Good (H := H) (a := a) φ) (hψ : Good (H := H) (a := a) ψ)
    (e : ψ 0 = φ 0) {R : ℝ} (hr : 0 < R) :
    ∃ (M : Motion H a) (A : Rotate.O (k+1)), ∀ x : Round.Space k r,
      ‖encode k r x‖ ≤ R → M.e (ψ (encode k r x),1) = (φ (encode k r (A x.1,x.2)),1) := by
  obtain ⟨Q,F,h⟩ := matchGerm hφ hψ e
  obtain ⟨A,f,⟨G,g⟩,eq⟩ := orient Q
  obtain ⟨M,m⟩ := deploy hφ (F.trans G)
  have localEq : ∀ᶠ x in 𝓝 (0:V (dim k r)), M.e (ψ x,1) = (φ (f x),1) := by
    filter_upwards [h,g] with x hx gx
    have ee := hφ.1.injective hx.1
    have ef : F.e (Function.invFun φ (ψ x),1) = (Q x,1) := Prod.ext ee (F.time _)
    have em := m (Function.invFun φ (ψ x))
    rw [hx.2] at em
    exact em.trans (congrArg (fun z => (φ z.1, (1:unitInterval))) ((congrArg G.e ef).trans gx))
  obtain ⟨u,hu,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp localEq
  obtain ⟨t,ht,lt⟩ := exists_between (lt_min (show (0:ℝ) < 1 by norm_num) (div_pos hu hr))
  obtain ⟨S,hs⟩ := shrink (j := dim k r) hr ht (lt_min_iff.mp lt).1.le
  obtain ⟨N,n⟩ := deploy hψ S
  obtain ⟨O',o⟩ := deploy hφ S
  refine ⟨(N.thenDo M).thenDo O'.inverse,A,fun x hx => ?_⟩
  let y : Round.Space k r := (A x.1,x.2)
  have ny : ‖encode k r y‖ ≤ R := by
    have norm (z : Round.Space k r) : ‖encode k r z‖ ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
      change ‖ortho k r (WithLp.toLp 2 z)‖ ^ 2 = _
      rw [(ortho k r).norm_map,WithLp.prod_norm_sq_eq_of_L2]
      rfl
    have z : ‖encode k r y‖ ^ 2 = ‖encode k r x‖ ^ 2 := by
      rw [norm,norm]; simp [y]
    nlinarith [norm_nonneg (encode k r x)]
  have fit : ‖t • encode k r x‖ ≤ u := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left hx ht.le).trans ((lt_div_iff₀ hr).mp (lt_min_iff.mp lt).2).le
  have l := sub (mem_closedBall_zero_iff.mpr fit)
  have ex : f (t • encode k r x) = t • encode k r y := by
    rw [← map_smul,eq,← map_smul]
    simp [y]
  change M.e (ψ (t • encode k r x),1) = (φ (f (t • encode k r x)),1) at l
  rw [ex] at l
  change O'.e.symm (M.e (N.e (ψ (encode k r x),1))) = (φ (encode k r y),1)
  apply O'.e.symm_apply_eq.mpr
  rw [n,hs _ hx,l,o,hs _ ny]

end Compare

open Compare

theorem fullChart (ψ : DiskChart H a k r)
    (hψ : openProduct (ambient id) (plotsOn C _) ψ) :
    Good (H := H) (a := a) (ψ ∘ (encode k r).symm) := by
  have l := linearChart (encode k r).symm
  exact ⟨hψ.1.comp l.1,fun z n s f x h => (l.2 z n s f x h).trans
    (hψ.2 _ n s ((encode k r).symm ∘ f) x rfl)⟩

theorem compareCharts (P : Piece H a b (k+1) (r+1))
    {ψ φ : DiskChart H a k r} (hψ : openProduct (ambient id) (plotsOn C _) ψ)
    (hφ : openProduct (ambient id) (plotsOn C _) φ) (path : Joined (ψ 0) (φ 0))
    {R : ℝ} (hr : 0 < R) :
    ∃ (M : Motion H a) (A : Rotate.O (k+1)), ∀ x : Round.Space k r,
      ‖encode k r x‖ ≤ R → M.e (ψ x,1) = (φ (A x.1,x.2),1) := by
  obtain ⟨F,e⟩ := Centers.reach P path
  obtain ⟨g,hg,act⟩ := F.isotopy.carries 1
  have hw : openProduct (ambient id) (plotsOn C _) (g ∘ ψ) :=
    ⟨g.isOpenEmbedding.comp hψ.1,fun z n s f x h => (hψ.2 z n s f x h).trans
      (hg.1 _ n s (ψ ∘ f) x rfl)⟩
  have atOne (x) : F.e (x,1) = (g x,1) := Prod.ext (act x).symm (F.time _)
  have center : (g ∘ ψ ∘ (encode k r).symm) 0 = (φ ∘ (encode k r).symm) 0 := by
    simp only [Function.comp_apply,map_zero]
    exact congrArg Prod.fst ((atOne _).symm.trans e)
  obtain ⟨G,A,h⟩ := align _ _ (fullChart φ hφ) (fullChart _ hw) center hr
  refine ⟨F.thenDo G,A,fun x hx => ?_⟩
  change G.e (F.e (ψ x,1)) = _
  rw [atOne]
  simpa only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using h x hx

theorem changeDisk (D : Linked H a b c k r) {ψ φ : DiskChart H a k r}
    (hψ : openProduct (ambient id) (plotsOn C _) ψ)
    (hφ : openProduct (ambient id) (plotsOn C _) φ) (path : Joined (ψ 0) (φ 0))
    (L : Frame r) (eq : D.P.foot = roundWall ψ L 1) :
    ∃ E : Linked H a b c k r, E.P.foot = roundWall φ L 1 := by
  let : CompactSpace (HandleData.Sphere (k+1)) := Surgery.Radial.sphereCompact
  let : CompactSpace (Disk (r+1)) := Surgery.Radial.ballCompact
  let f : Wall (k+1) (r+1) → Round.Space k r := fun p =>
    Round.place L (p.1.val,p.2.val)
  have cf : Continuous f := (Round.placeSmooth L).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨R,bound⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((encode k r).continuous.comp cf).continuousOn
  obtain ⟨F,A,act⟩ := compareCharts D.P hψ hφ path (by positivity : 0 < |R| + 1)
  obtain ⟨E,move⟩ := D.move F.isotopy
  have ee (p : Wall (k+1) (r+1)) : E.P.foot p =
      (φ (A (f p).1,(f p).2)).val := by
    have w : (⟨_,D.P.left.2.1 (mem_range_self p)⟩ : level H.h a) = ψ (f p) := by
      apply Subtype.ext
      change D.P.foot p = _
      rw [eq,roundWall,one_smul]
      rfl
    rw [move,w]
    exact congrArg (fun y => y.1.val) (act (f p)
      ((bound p (mem_univ _)).trans (by linarith [le_abs_self R])))
  refine ⟨Rotate.linked A.symm (LinearIsometryEquiv.refl ℝ _) E,?_⟩
  funext p
  change E.P.foot (Rotate.wallMap A.symm (LinearIsometryEquiv.refl ℝ _) p) = _
  rw [ee,roundWall,one_smul]
  change (φ (A ((1-(L p.2.val).1) • A.symm p.1.val),(L p.2.val).2)).val = _
  rw [A.map_smul,A.apply_symm_apply]

theorem transport : transportType.{u} := by
  intro d k r C _ _ _ _ L
  obtain ⟨ε,hε,safe⟩ := safeSmall L
  refine ⟨ε,hε,?_⟩
  intro J a t b _ _ _ _ P Q once χ chart inside link ψ L₀ hψ germ φ hφ path s hs lt
  let D : Linked J a t b k r := ⟨P,Q,χ,once,chart,inside,link⟩
  let T := (scale _ hs).trans L
  obtain ⟨E,e⟩ := sameChart D hψ (L₀ := L₀) germ T (safe s hs lt)
  obtain ⟨G,g⟩ := changeDisk E hψ hφ path T e
  refine ⟨G.P,G.Q,G.χ,G.once,G.chart,G.inside,G.link,fun p => ?_⟩
  rw [g,roundWall,one_smul]
  rfl

end IndexGeometry.TOP08.BirthTransport
