import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Rounding
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DualComparison

noncomputable section
open scoped ContDiff Topology
open Set Topology Filter JointTopology.HandleData SmoothManifolds.ModelData
namespace IndexGeometry.TOP08.Surgery.Reverse
open Geometry IndexGeometry.TOP08.Rounding
variable {M : Space} {p q : ℕ} {A : Datum M p q} (G : Germs A)
set_option maxHeartbeats 800000

/-- A uniform substrip avoids the inner closed part of the footprint. -/
lemma safeStrip :
    ∃ w : ℝ, 0 < w ∧ w < G.width ∧
      ∀ z, |z.2.val| < w → G.radial z ∈ M.model.interior M ∧
        (0 < z.2.val → G.radial z ∉ range A.a) := by
  let K : Set (Foot p q) := {u | ‖u.2.val‖ ≤ 1-G.width}
  have : CompactSpace (D q) := by
    apply isCompact_iff_compactSpace.mp
    simpa only [Metric.closedBall,dist_zero_right] using! isCompact_closedBall (0 : V (q+1)) 1
  have hk : IsClosed K := isClosed_le (by fun_prop) continuous_const
  have hc : IsClosed (A.a '' K) :=
    (hk.isCompact.image A.embedding.continuous).isClosed
  let U := M.model.interior M ∩ (A.a '' K)ᶜ
  have ho : IsOpen U := (M.model.isOpen_interior (n := ∞) (by simp)).inter hc.isOpen_compl
  let o : Ioo (-G.width) G.width := ⟨0,neg_lt_zero.mpr G.small.1,G.small.1⟩
  have h : (univ : Set (RingFace p q)) ×ˢ {o} ⊆ G.radial ⁻¹' U := by
    rintro ⟨z,t⟩ ⟨_,ht⟩
    change t = o at ht
    subst t
    change G.radial (z,o) ∈ U
    rw [G.agrees (z,o) (edge z.2) (by simp [o,edge])]
    refine ⟨A.inside (mem_range_self _),?_⟩
    rintro ⟨u,hu,e⟩
    replace e := A.embedding.injective e
    subst u
    change ‖z.2.val‖ ≤ 1-G.width at hu
    linarith [mem_sphere_zero_iff_norm.mp z.2.property,G.small.1]
  obtain ⟨V,W,_,hw,hv,hw0,hsub⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton (ho.preimage G.patch.1.continuous) h
  obtain ⟨w,hw',hb⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (hw0 rfl))
  refine ⟨min w (G.width/2),lt_min hw' (half_pos G.small.1),
    (min_le_right _ _).trans_lt (half_lt_self G.small.1),?_⟩
  intro z hz
  have hW : z.2 ∈ W := hb (by
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,show o.val = 0 from rfl,sub_zero]
    exact hz.trans_le (min_le_left _ _))
  have hu : G.radial z ∈ U := hsub ⟨hv trivial,hW⟩
  refine ⟨hu.1,?_⟩
  rintro ht ⟨⟨x,y⟩,he⟩
  have hl : 1-G.width < ‖y.val‖ :=
    lt_of_not_ge fun hle => hu.2 ⟨(x,y),hle,he⟩
  have hn : 0 < ‖y.val‖ := by linarith [G.small.2]
  let a : S q := ⟨‖y.val‖⁻¹ • y.val,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne'])⟩
  let t : Ioo (-G.width) G.width := ⟨‖y.val‖-1,by
    constructor <;> linarith [G.small.1,y.property]⟩
  have e := G.agrees ((x,a),t) y (by simp [a,t,smul_inv_smul₀ hn.ne'])
  have eq : ((x,a),t) = z := G.patch.1.injective (e.trans he)
  rw [← eq] at ht
  change 0 < ‖y.val‖-1 at ht
  linarith [y.property]

variable {G} {w : ℝ}
def restrictBand (hw : w < G.width) (z : LevelCharts.Band p q w) :
    LevelCharts.Band p q G.width :=
  (z.1,⟨z.2.val,(neg_lt_neg hw).trans z.2.property.1,z.2.property.2.trans hw⟩)

def narrow (h : 0 < w) (hw : w < G.width) : Germs A where
  width := w
  small := ⟨h,hw.trans G.small.2⟩
  radial := G.radial ∘ restrictBand hw
  patch := by
    refine ⟨G.patch.1.comp ?_,fun z d s f x _ => G.patch.2 _ d s (restrictBand hw ∘ f) x rfl⟩
    have hi : IsOpenEmbedding (fun t : Ioo (-w) w =>
        (⟨t.val,(neg_lt_neg hw).trans t.property.1,t.property.2.trans hw⟩ :
          Ioo (-G.width) G.width)) :=
      IsOpenEmbedding.of_comp _ isOpen_Ioo.isOpenEmbedding_subtypeVal
        (isOpen_Ioo (a := -w) (b := w)).isOpenEmbedding_subtypeVal
    exact (IsOpenEmbedding.id (X := RingFace p q)).prodMap hi
  agrees z := G.agrees (restrictBand hw z)
  B := G.B
  side := G.side
  full := G.full
  product := G.product

lemma narrow_plots (h : 0 < w) (hw : w < G.width) :
    Eq (α := Plots (Trace A)) (tracePlots A (narrow h hw)) (tracePlots A G) := by
  funext d s f x
  apply propext
  unfold tracePlots
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ Iff.rfl)))
  constructor
  · rintro ⟨g,r,t,hg,hx,hp,he⟩
    refine ⟨g,r,t,hg,hx,hp,?_⟩
    filter_upwards [he] with y hy
    refine ⟨⟨hy.1.1,lt_trans hy.1.2 hw⟩,hy.2.1,?_⟩
    rcases hy.2.2 with ⟨v,a,hv,ha,eq⟩|hb
    · exact Or.inl ⟨(restrictBand hw (g y,v)).2,a,hv,ha,eq⟩
    · exact Or.inr hb
  · rintro ⟨g,r,t,hg,hx,hp,he⟩
    refine ⟨g,r,t,hg,hx,hp,?_⟩
    let u := fun y => ray (r y) (t y)
    have hu : Atlas.Plot u x := hp
    have hc := (hu.cont.fst.pow 2).add (hu.cont.snd.pow 2)
    have hl : (u x).1^2 + (u x).2^2 < w^2 := by
      simpa [u,ray,hx] using pow_pos h 2
    filter_upwards [he,hc.eventually (gt_mem_nhds hl)] with y hy ly
    change (u y).1^2 + (u y).2^2 < w^2 at ly
    simp only [u,ray,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one] at ly
    have hr : r y ∈ Ico 0 w := ⟨hy.1.1,by nlinarith⟩
    refine ⟨hr,hy.2.1,?_⟩
    rcases hy.2.2 with ⟨v,a,hv,ha,eq⟩|hb
    · have hv' : v.val ∈ Ioo (-w) w := by
        rw [hv]
        exact abs_lt.mp (TraceCharts.small_ray hr).1
      exact Or.inl ⟨⟨v.val,hv'⟩,a,hv,ha,eq⟩
    · exact Or.inr hb

lemma safeGerms (G : Germs A) :
    ∃ F : Germs A, OutwardFree F ∧ (∀ z, F.radial z ∈ M.model.interior M) ∧
      Eq (α := Plots (Trace A)) (tracePlots A F) (tracePlots A G) := by
  obtain ⟨w,h,hw,hs⟩ := safeStrip G
  have hs' (z : LevelCharts.Band p q w) :=
    hs (restrictBand hw z) (abs_lt.mpr z.2.property)
  exact ⟨narrow h hw,fun z => (hs' z).2,fun z => (hs' z).1,narrow_plots h hw⟩

variable (P : Presentation A G)
lemma levelSmooth (Q : Presentation A G) :
    GEO12.Smooth Q.N P.N (P.level ∘ Q.level.symm) := by
  intro y
  apply smooth_of_testing
  intro d s f x _ hf
  apply (P.levelAtlas _ d s (Q.level.symm ∘ f) x rfl).mp
  apply (Q.levelAtlas _ d s (Q.level.symm ∘ f) x rfl).mpr
  rwa [show Q.level ∘ Q.level.symm ∘ f = f from
    funext fun z => Q.level.apply_symm_apply (f z)]

lemma boundaryEq (hf : OutwardFree G) (hi : ∀ z, G.radial z ∈ M.model.interior M) :
    P.N.model.boundary P.N = P.level '' range (oldPoint G) := by
  obtain ⟨Q,hq⟩ := presentation_of_local_models G (range (oldPoint G))
    (level_models G hf hi) (trace_models G hf hi)
  let e : Diffeo Q.N P.N := {
    toEquiv := (Q.level.symm.trans P.level).toEquiv
    contMDiff_toFun := levelSmooth P Q
    contMDiff_invFun := levelSmooth Q P }
  have he : e ∘ Q.level = P.level :=
    funext fun z => congrArg P.level (Q.level.symm_apply_apply z)
  rw [← e.image_boundary (by simp),hq,image_image]
  exact congrArg (fun f : Outgoing A → P.N => f '' range (oldPoint G)) he

lemma ribbon (hf : OutwardFree G) (hi : ∀ z, G.radial z ∈ M.model.interior M) :
    LevelCharts.Facts G ∧ ∃ r, Nonempty (LevelCharts.Ribbon G r) := by
  have H : LevelCharts.Facts G :=
    ⟨hf,hi,(trace_legs A).1,(trace_legs A).2,outgoing_closed A,leg_intersection A,
      by intro d s x f; exact cylinder_cases G,
      fun a b => corner_unique G a b,corner_outgoing G hf⟩
  obtain ⟨r,hr,hw⟩ := exists_between G.small.1
  obtain ⟨j,hj,ej⟩ := open_sector G hf r hr hw
  obtain ⟨i,h,e⟩ := LevelCharts.band_open H hr hw j hj ej
  exact ⟨H,r,⟨⟨hr,hw,i,h,e⟩⟩⟩

open JointTopology.DGlue
open JointTopology.Surgery.TraceCharts (Good goodPair)
variable {r : ℝ} (H : LevelCharts.Facts G) (R : LevelCharts.Ribbon G r)

def exchange (z : LevelCharts.Band q p r) : LevelCharts.Band p q r :=
  (z.1.swap,z.2)

def reversedBand (z : LevelCharts.Band q p r) : P.N := P.level (R.i (exchange z))

include H in
lemma reversedPatch :
    openProduct (ambient (fun z => (z.1.1.val,z.1.2.val,z.2.val)))
      (charts P.N.presentation) (reversedBand P R) := by
  constructor
  · exact P.level.isOpenEmbedding.comp (R.emb.comp
      ((Homeomorph.prodComm (S q) (S p)).isOpenEmbedding.prodMap IsOpenEmbedding.id))
  intro z d s f x _
  change Good x (LevelCharts.coords ∘ f) ↔
    charts P.N.presentation s (P.level ∘ R.i ∘ exchange ∘ f) x
  refine Iff.trans ?_ (P.levelAtlas _ d s (R.i ∘ exchange ∘ f) x rfl)
  refine Iff.trans ?_ (LevelCharts.band_plot H R (exchange ∘ f)).symm
  simp only [Function.comp_def,LevelCharts.coords,exchange,Prod.swap,goodPair]
  tauto

variable (B : Datum P.N q p) (hb : B.a = fun z => P.level (insertFace A z.swap))
include H hb in
lemma reversedAgrees (z : LevelCharts.Band q p r) (y : D p)
    (hy : y.val = (1+z.2.val) • z.1.2.val) :
    reversedBand P R z = B.a (z.1.1,y) := by
  have ht : z.2.val ≤ 0 := by
    have he := y.property
    rw [hy,scaled_norm _ (by linarith [G.small.2,R.small,z.2.property.1])] at he
    linarith
  rw [hb]
  apply congrArg P.level
  apply H.out.injective
  apply H.single (R.relation (exchange z))
  refine Or.inr ⟨(y,edge z.1.1),?_,?_,rfl⟩
  · simpa [LevelCharts.bend,exchange,min_eq_left ht] using hy
  · simp [LevelCharts.bend,exchange,max_eq_right ht,edge]

include H hb in
lemma reversedFree (z : LevelCharts.Band q p r) (hz : 0 < z.2.val) :
    reversedBand P R z ∉ range B.a := by
  rintro ⟨u,hu⟩
  rw [hb] at hu
  have eq := (LevelCharts.right_eq H R (exchange z) hz).symm.trans
    (congrArg (outgoingMap A) (P.level.injective hu).symm)
  obtain ⟨v,hv,_⟩ := (H.meet _ (u.2,edge u.1)).mp eq
  exact H.free _ hz ⟨v,(congrArg Prod.fst hv).symm⟩

include H hb in
lemma reversedInside (z : LevelCharts.Band q p r) :
    reversedBand P R z ∈ P.N.model.interior P.N := by
  rcases le_or_gt z.2.val 0 with hz|hz
  · let y : D p := ⟨(1+z.2.val) • z.1.2.val,by
      rw [scaled_norm _ (by linarith [G.small.2,R.small,z.2.property.1])]
      linarith⟩
    rw [reversedAgrees P H R B hb z y rfl]
    exact B.inside (mem_range_self _)
  apply (P.N.model.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
  change reversedBand P R z ∉ P.N.model.boundary P.N
  rw [boundaryEq P H.free H.inside]
  rintro ⟨_,⟨x,rfl⟩,he⟩
  have eq := (congrArg (outgoingMap A) (P.level.injective he)).trans
    (LevelCharts.right_eq H R (exchange z) hz)
  have e := congrArg Prod.fst (H.cyl.injective
    (a₁ := (G.side.incl x,1)) (a₂ := (G.radial (LevelCharts.widen R (exchange z)),1)) eq)
  apply (M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp
    (H.inside (LevelCharts.widen R (exchange z)))
  change G.radial _ ∈ M.model.boundary M
  rw [← G.full]
  exact ⟨x,e⟩

/-- Use the same signed exterior parameter on the two sides and carry the
old product collar across unchanged as a germ. -/
structure Compatible (P : Presentation A G) (B : Datum P.N q p) where
  width : ℝ
  band : LevelCharts.Ribbon G width
  mark : BoundaryMarking G.B P.N
  full : range mark.incl = P.N.model.boundary P.N
  collar : CollarChart mark
  preserved : ∀ x : G.B, ∀ᶠ z in 𝓝[{p : G.B × ℝ | 0 ≤ p.2}] (x,0),
    Surgery.Rounding.topEnd G P (collar.enter z) =
      P.body (cylinder A (G.product.enter z,1))

variable {P B}
def Compatible.germs (C : Compatible P B) (H : LevelCharts.Facts G)
    (hb : B.a = fun z => P.level (insertFace A z.swap)) : Germs B where
  width := C.width
  small := ⟨C.band.pos,C.band.small.trans G.small.2⟩
  radial := reversedBand P C.band
  patch := reversedPatch P H C.band
  agrees := reversedAgrees P H C.band B hb
  B := G.B
  side := C.mark
  full := C.full
  product := C.collar

theorem compatible (P : Presentation A G) (B : Datum P.N q p)
    (hf : OutwardFree G) (hi : ∀ z, G.radial z ∈ M.model.interior M) :
    LevelCharts.Facts G ∧ Nonempty (Compatible P B) := by
  obtain ⟨h,r,⟨b⟩⟩ := ribbon hf hi
  obtain ⟨m,hm,he⟩ := old_marking G P (boundaryEq P hf hi)
  obtain ⟨c,hc⟩ := preserved_collar G P m hm he
  exact ⟨h,⟨⟨r,b,m,hm,c,hc⟩⟩⟩

theorem Compatible.present (C : Compatible P B) (H : LevelCharts.Facts G)
    (hb : B.a = fun z => P.level (insertFace A z.swap)) :
    Nonempty (Presentation B (C.germs H hb)) := by
  have hf : OutwardFree (C.germs H hb) := reversedFree P H C.band B hb
  have hi : ∀ z, (C.germs H hb).radial z ∈ P.N.model.interior P.N :=
    reversedInside P H C.band B hb
  obtain ⟨Q,_⟩ := presentation_of_local_models _ (range (oldPoint (C.germs H hb)))
    (level_models _ hf hi) (trace_models _ hf hi)
  exact ⟨Q⟩

def replot (P : Presentation A G) (F : Germs A)
    (e : Eq (α := Plots (Trace A)) (tracePlots A F) (tracePlots A G)) :
    Presentation A F where
  N := P.N
  W := P.W
  levelDim := P.levelDim
  traceDim := P.traceDim
  level := P.level
  body := P.body
  levelAtlas := by
    intro z d s f x hx
    refine Iff.trans ?_ (P.levelAtlas z d s f x hx)
    change tracePlots A F s (outgoingMap A ∘ f) x ↔ tracePlots A G s (outgoingMap A ∘ f) x
    exact iff_of_eq (congrArg (fun T : Plots (Trace A) => T s (outgoingMap A ∘ f) x) e)
  traceAtlas := by rw [e]; exact P.traceAtlas
  boundary := P.boundary
  face := P.face
  marking := P.marking
  covers := P.covers
  collar := P.collar

/-- Reflection over an open part of the exterior containing the old boundary. -/
def Reflects (P : Presentation A G) (B : Datum P.N q p) (t : Trace B ≃ Trace A) : Prop :=
  ∃ U : Set M, IsOpen U ∧ M.model.boundary M ⊆ U ∧ ∀ x : ↥(exterior A), x.val ∈ U →
    ∀ b, t (cylinder B (P.level (keep A x),b)) = cylinder A (x.val,unitInterval.symm b)

variable (C : Compatible P B) {t : Trace B ≃ Trace A}

lemma side_reflection (ht : Reflects P B t) (x : G.B) :
    ∀ᶠ z in 𝓝[{p : G.B × ℝ | 0 ≤ p.2}] (x,0), ∀ b,
      t (cylinder B (C.collar.enter z,b)) =
        cylinder A (G.product.enter z,unitInterval.symm b) := by
  obtain ⟨U,ho,hu,h⟩ := ht
  have hu0 : G.product.enter (x,0) ∈ U := by
    rw [G.product.zero]
    apply hu
    rw [← G.full]
    exact mem_range_self _
  have hc := (G.product.smooth (x,0) ⟨le_rfl,G.product.positive⟩).continuousWithinAt
  have sub : 𝓝[{p : G.B × ℝ | 0 ≤ p.2}] (x,0) ≤
      𝓝[{p : G.B × ℝ | p.2 ∈ Ico 0 G.product.width}] (x,0) := by
    apply nhdsWithin_le_of_mem
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (continuous_snd.continuousAt (gt_mem_nhds G.product.positive))] with z hz hlt
    exact ⟨hz,hlt⟩
  filter_upwards [C.preserved x,(hc.mono_left sub).eventually (ho.eventually_mem hu0)]
    with z hz hzU
  have he : outgoingMap A (P.level.symm (C.collar.enter z)) =
      cylinder A (G.product.enter z,1) := P.body.injective hz
  let y := P.level.symm (C.collar.enter z)
  have hx : ∃ m : ↥(exterior A), y = keep A m ∧ m.val = G.product.enter z := by
    change outgoingMap A y = _ at he
    clear_value y
    induction y using Quot.inductionOn with
    | h a =>
      rcases a with m|⟨v,u⟩
      · exact ⟨m,rfl,congrArg Prod.fst ((trace_legs A).1.injective
          (a₁ := (m.val,1)) (a₂ := (G.product.enter z,1)) he)⟩
      · obtain ⟨w,hw,hw'⟩ := (leg_intersection A _ (v,edge u)).mp he.symm
        have ew := congrArg Prod.snd hw'
        change edge u = w.2 at ew
        have em : (lip A (w.1,u)).val = G.product.enter z := by
          change A.a (w.1,edge u) = _
          rw [ew]
          exact (congrArg Prod.fst hw).symm
        refine ⟨lip A (w.1,u),(outgoing_closed A).injective ?_,em⟩
        change outgoingMap A _ = cylinder A ((lip A (w.1,u)).val,1)
        rw [em]
        exact he
  obtain ⟨m,hm,em⟩ := hx
  have eq : C.collar.enter z = P.level (keep A m) :=
    (P.level.apply_symm_apply _).symm.trans (congrArg P.level hm)
  rw [eq,← em]
  exact h m (em.symm ▸ hzU)

def sidePlots (G : Germs A) : Plots (Trace A) :=
  fun s f x => ∃ top, sector (charts G.B.presentation) (1/2) (min G.product.width 1)
    (sideCorner A G top) s f x

open TraceCharts in
lemma side_iff (H : LevelCharts.Facts G) (hb : B.a = fun z => P.level (insertFace A z.swap))
    (ht : Reflects P B t) {d : ℕ} {s : Set (Euclidean d)} {f : s → Trace B} {x : s} :
    sidePlots (C.germs H hb) s f x ↔ sidePlots G s (t ∘ f) x := by
  obtain ⟨e,he,_⟩ := quarter_map
  have ev (g : s → G.B) (u : s → Angles.Upper) (hg : charts G.B.presentation s g x)
      (h0 : (u x).val = 0) (hp : Atlas.Plot (fun y => (u y).val) x) :
      ∀ᶠ y in 𝓝 x, ∀ b, t (cylinder B (C.collar.enter (g y,(e (u y)).val.1),b)) =
        cylinder A (G.product.enter (g y,(e (u y)).val.1),unitInterval.symm b) := by
    obtain ⟨cu,eu⟩ := turn_cont he hp h0
    have hc := hg.1.prodMk_nhds cu.fst
    have hd : Tendsto (fun y => (g y,(e (u y)).val.1)) (𝓝 x)
        (𝓝[{p : G.B × ℝ | 0 ≤ p.2}] (g x,0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa [ContinuousAt,eu] using hc
      · exact Eventually.of_forall fun y => (e (u y)).property.1
    exact hd.eventually (side_reflection C ht _)
  constructor
  · rintro ⟨top,h⟩
    obtain ⟨g,u,hg,h0,hp,hr⟩ := (sector_iff he (lt_min C.collar.positive zero_lt_one)).mp h
    refine ⟨!top,(sector_iff he (lt_min G.product.positive zero_lt_one)).mpr
      ⟨g,u,hg,h0,hp,?_⟩⟩
    filter_upwards [hr,ev g u hg h0 hp] with y hy ey
    obtain ⟨b,hb',eq⟩ := hy
    refine ⟨unitInterval.symm b,by cases top <;> simp [hb'],?_⟩
    exact (congrArg t eq).trans (ey b)
  · rintro ⟨top,h⟩
    obtain ⟨g,u,hg,h0,hp,hr⟩ := (sector_iff he (lt_min G.product.positive zero_lt_one)).mp h
    refine ⟨!top,(sector_iff he (lt_min C.collar.positive zero_lt_one)).mpr
      ⟨g,u,hg,h0,hp,?_⟩⟩
    filter_upwards [hr,ev g u hg h0 hp] with y hy ey
    obtain ⟨b,hb',eq⟩ := hy
    refine ⟨unitInterval.symm b,by cases top <;> simp [hb'],t.injective ?_⟩
    exact eq.trans (by simpa [Compatible.germs] using (ey (unitInterval.symm b)).symm)

def mainPlots (G : Germs A) : Plots (Trace A) :=
  fun s f x => oldSmooth A s f x ∨ newSmooth A s f x ∨ wallSmooth A s f x ∨
    sector (ambient (fun z => (z.1.val,z.2.val))) (3/2) G.width (corner A G) s f x

lemma splitTrace (G : Germs A) {d : ℕ} {s : Set (Euclidean d)} (f : s → Trace A) (x : s) :
    tracePlots A G s f x ↔ mainPlots G s f x ∨ sidePlots G s f x := by
  simp only [tracePlots,mainPlots,sidePlots,or_assoc]

theorem dualComparison_of_turn
    (turn : ∀ {M : Space} {p q : ℕ} {A : Datum M p q} {G : Germs A}
      (P : Presentation A G) (B : Datum P.N q p)
      (hb : B.a = fun z => P.level (insertFace A z.swap))
      (H : LevelCharts.Facts G) (C : Compatible P B),
      ∃ t : Trace B ≃ₜ Trace A, Reflects P B t.toEquiv ∧
        (∀ z, matchesAt (mainPlots (C.germs H hb)) (mainPlots G) t z) ∧
        (∀ x, t (incoming B (P.level x)) = outgoingMap A x) ∧
        range (t ∘ outgoingMap B) = range (incoming A)) :
    dualComparisonType := by
  intro M p q A G P B hb
  obtain ⟨F,hf,hi,e⟩ := safeGerms G
  let Q := replot P F e
  obtain ⟨H,⟨C⟩⟩ := compatible Q B hf hi
  obtain ⟨t,hs,ht,hl,hr⟩ := turn Q B hb H C
  refine ⟨C.germs H hb,C.present H hb,t,?_,hl,hr⟩
  rw [← e]
  intro z d s f x hx
  exact (splitTrace _ _ _).trans ((or_congr (ht z d s f x hx)
    (side_iff C H hb hs)).trans (splitTrace _ _ _).symm)

end IndexGeometry.TOP08.Surgery.Reverse

namespace IndexGeometry.TOP08.Surgery.Reverse.Slice
open Real
/-- Coordinates are (v,u) = (x+y,x-y) outside a small rounding disk.
Here x is the extended first disk radius minus one, y the second,
with the latter extended a further δ inward by a change of scale. -/
def region (δ : ℝ) (g : ℝ → ℝ) : Set Plane :=
  {z | -2 - z.1 ≤ z.2 ∧ z.2 ≤ 2+2*δ+z.1 ∧ -g z.1 ≤ z.2 ∧ z.2 ≤ 2*δ-z.1}

def flip (δ : ℝ) (g : ℝ → ℝ) (z : Plane) : Plane :=
  (z.1,2*δ-z.1-g z.1-z.2)

theorem involutive (δ : ℝ) (g : ℝ → ℝ) : Function.Involutive (flip δ g) := by
  intro z
  simp [flip]

lemma flip_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (δ : ℝ) :
    ContDiff ℝ ∞ (flip δ g) := by unfold flip; fun_prop

lemma flip_mem {g : ℝ → ℝ} {δ : ℝ} (hg : ∀ v, g v ≤ |v|)
    (hl : ∀ v, v ≤ -1 → g v = -v) {z : Plane} (hz : z ∈ region δ g) :
    flip δ g z ∈ region δ g := by
  rcases z with ⟨v,u⟩
  simp only [region,flip,mem_ofPred_eq] at hz ⊢
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hz
  rcases le_or_gt v (-1) with h|h
  · rw [hl _ h] at h₃ ⊢
    constructor <;> [skip; constructor <;> [skip; constructor]] <;> linarith
  · have hv : g v ≤ 2+v := (hg v).trans (abs_le.mpr ⟨by linarith,by linarith⟩)
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def reversal {g : ℝ → ℝ} (δ : ℝ) (hg : ContDiff ℝ ∞ g)
    (hb : ∀ v, g v ≤ |v|) (hl : ∀ v, v ≤ -1 → g v = -v) :
    region δ g ≃ₜ region δ g where
  toFun z := ⟨flip δ g z,flip_mem hb hl z.property⟩
  invFun z := ⟨flip δ g z,flip_mem hb hl z.property⟩
  left_inv z := Subtype.ext (involutive δ g z)
  right_inv z := Subtype.ext (involutive δ g z)
  continuous_toFun := ((flip_smooth hg δ).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((flip_smooth hg δ).continuous.comp continuous_subtype_val).subtype_mk _

lemma exchanges (δ v : ℝ) (g : ℝ → ℝ) :
    flip δ g (v,2*δ-v) = (v,-g v) ∧ flip δ g (v,-g v) = (v,2*δ-v) := by
  simp only [flip,Prod.mk.injEq,true_and]
  constructor <;> ring

def diagonal (x y : ℝ) : Plane := (x+y,x-y)

lemma deep {g : ℝ → ℝ} {δ x y : ℝ} (h : g (x+y) = -(x+y)) :
    flip δ g (diagonal x y) = diagonal (y+δ) (x-δ) := by
  simp only [flip,diagonal,h,Prod.mk.injEq]
  constructor <;> ring

lemma outer {g : ℝ → ℝ} {δ s : ℝ} (h : g s = s) (d : ℝ) :
    flip δ g (diagonal d (s-d)) = diagonal (δ-d) (s-(δ-d)) := by
  simp only [flip,diagonal,show d + (s-d) = s by ring,h,Prod.mk.injEq]
  constructor <;> ring

/-- Gradually change the opening angle, keeping v equal to the signed
radial parameter on both boundary rays. The input t is the half-plane angle. -/
def tilt (k r t : ℝ) : Plane :=
  let a := ray r ((1+2*arctan k/π)*t)
  (a.1+k*a.2,a.2-k*a.1)

lemma tilt_zero (r t : ℝ) : tilt 0 r t = ray r t := by simp [tilt,ray]

lemma tilt_one (r t : ℝ) :
    tilt 1 r t = diagonal (ray r (3/2*t)).2 (ray r (3/2*t)).1 := by
  have e : (1:ℝ)+2*(π/4)/π = 3/2 := by field_simp; ring
  simp [tilt,arctan_one,e,diagonal,add_comm]

lemma tilt_start (k r : ℝ) : tilt k r 0 = (r,-(k*r)) := by simp [tilt,ray]

lemma tilt_end (k r : ℝ) : tilt k r π = (-r,-(k*r)) := by
  have e : (1+2*arctan k/π)*π = 2*arctan k + π := by field_simp; ring
  have hc := cos_arctan_pos k
  have hk : sin (arctan k) = k * cos (arctan k) :=
    (div_eq_iff hc.ne').mp (by rw [← tan_eq_sin_div_cos,tan_arctan])
  have hn := sin_sq_add_cos_sq (arctan k)
  rw [hk] at hn
  simp only [tilt,e,ray,cos_add_pi,sin_add_pi,cos_two_mul',sin_two_mul,hk,Prod.mk.injEq]
  constructor
  · linear_combination -r * hn
  · linear_combination -k*r * hn

lemma tilt_radius (k r t : ℝ) :
    (tilt k r t).1^2 + (tilt k r t).2^2 = (1+k^2)*r^2 := by
  simp only [tilt,ray]
  linear_combination (1+k^2)*r^2 * sin_sq_add_cos_sq ((1+2*arctan k/π)*t)


def slope (a r : ℝ) := Real.smoothTransition ((r-a)/a)
def profile (a v : ℝ) := slope a |v| * |v|

lemma slope_flat {a r : ℝ} (ha : 0 < a) (h : r ≤ a) : slope a r = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ha.le)

lemma slope_full {a r : ℝ} (ha : 0 < a) (h : 2*a ≤ r) : slope a r = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ ha).mpr (by linarith))

lemma profile_smooth {a : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (profile a) := by
  have hs : ContDiff ℝ ∞ (slope a) :=
    smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun r : ℝ => (r-a)/a))
  apply contDiff_iff_contDiffAt.mpr
  intro v
  by_cases hv : v = 0
  · subst v
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds
      (gt_mem_nhds (show |(0:ℝ)| < a by simpa))] with y hy
    simp [profile,slope_flat ha (le_of_lt (show |y| < a from hy))]
  have hd : ContDiffAt ℝ ∞ (fun y : ℝ => |y|) v := by
    simpa only [Real.norm_eq_abs,id_eq] using
      (contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := v)).norm ℝ hv
  exact (hs.contDiffAt.comp v hd).mul hd

def modelReversal (δ : ℝ) {a : ℝ} (ha : 0 < a) (hw : 2*a ≤ 1) :=
  reversal δ (profile_smooth ha)
    (fun v => mul_le_of_le_one_left (abs_nonneg v) (smoothTransition.le_one _))
    (fun v hv => by
      have h : 2*a ≤ |v| := by linarith [neg_le_abs v]
      rw [profile,slope_full ha h,one_mul,abs_of_nonpos (by linarith)])

lemma radius_strict {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (fun r => (1+slope a r ^ 2)*r^2) (Ici 0) := by
  intro r hr s hs hrs
  have hm : slope a r ≤ slope a s :=
    smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) ha.le)
  have hn : 0 ≤ slope a r := smoothTransition.nonneg _
  change 0 ≤ r at hr
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (show r^2 < s^2 by nlinarith)
    (show 0 < 1+slope a r^2 by positivity))
    (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg s))


/-- Insert length c above a, with a transition between a and 2a. -/
def addLength (a c r : ℝ) := r + c*slope a r

lemma length_smooth (a : ℝ) : ContDiff ℝ ∞ (fun z : Plane => addLength a z.1 z.2) := by
  unfold addLength slope
  fun_prop

lemma length_strict {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    StrictMono (addLength a c) := by
  intro x y hxy
  exact add_lt_add_of_lt_of_le hxy (mul_le_mul_of_nonneg_left
    (smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) ha.le)) hc)

lemma length_deriv {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (r : ℝ) :
    1 ≤ deriv (addLength a c) r := by
  have hm : Monotone (slope a) := fun x y h =>
    smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) ha.le)
  have hs : ContDiff ℝ ∞ (slope a) := by unfold slope; fun_prop
  have hd := (hasDerivAt_id' r).add (((hs.differentiable (by simp) r).hasDerivAt).const_mul c)
  change HasDerivAt (addLength a c) _ r at hd
  rw [hd.deriv]
  exact le_add_of_nonneg_right (mul_nonneg hc hm.deriv_nonneg)

lemma length_surj (a : ℝ) {c : ℝ} (hc : 0 ≤ c) : Function.Surjective (addLength a c) := by
  intro t
  have hf : Continuous (addLength a c) := by unfold addLength slope; fun_prop
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show t-c ≤ t by linarith) hf.continuousOn
    (show t ∈ Icc (addLength a c (t-c)) (addLength a c t) from
      ⟨by unfold addLength; linarith [mul_le_of_le_one_right hc (show slope a (t-c) ≤ 1 from smoothTransition.le_one _)],
       le_add_of_nonneg_right (mul_nonneg hc (smoothTransition.nonneg _))⟩)
  exact ⟨x,hx⟩

/-- Depth x in [0,δ] is measured from the wall. -/
def depth (δ x : ℝ) := addLength (δ/3) (1-δ) x

lemma transition_symm (r : ℝ) : smoothTransition (1-r) = 1-smoothTransition r := by
  have h := (smoothTransition.pos_denom r).ne'
  unfold smoothTransition
  rw [sub_sub_cancel,add_comm (expNegInvGlue (1-r))]
  field_simp
  ring

lemma depth_symm {δ : ℝ} (h : 0 < δ) (x : ℝ) :
    depth δ (δ-x) = 1-depth δ x := by
  have he : (δ-x-δ/3)/(δ/3) = 1-(x-δ/3)/(δ/3) := by field_simp; ring
  unfold depth addLength slope
  rw [he,transition_symm]
  ring

lemma depth_small {δ x : ℝ} (h : 0 < δ) (hx : x ≤ δ/3) :
    depth δ x = x := by
  simp [depth,addLength,slope_flat (by positivity : 0 < δ/3) hx]

lemma depth_bij {δ : ℝ} (h : 0 < δ) (hl : δ ≤ 1) :
    BijOn (depth δ) (Icc 0 δ) (Icc 0 1) := by
  have hm : StrictMono (depth δ) :=
    length_strict (by positivity : 0 < δ/3) (sub_nonneg.mpr hl)
  have h0 : depth δ 0 = 0 := depth_small h (by positivity)
  have h1 : depth δ δ = 1 := by simpa [h0] using depth_symm h 0
  have hc : Continuous (depth δ) := by unfold depth addLength slope; fun_prop
  refine ⟨fun x hx => ⟨h0 ▸ hm.monotone hx.1,h1 ▸ hm.monotone hx.2⟩,hm.injective.injOn,?_⟩
  simpa [SurjOn,h0,h1] using intermediate_value_Icc h.le hc.continuousOn

/-- Use a common auxiliary parameter r. The footprint radius s is measured
from the lip, y is the extended second radial variable. -/
def offset (δ x : ℝ) := x * slope (δ/3) x
def footprint (b δ x r : ℝ) := addLength b (x-offset δ x) r
def second (b δ x r : ℝ) := -addLength b (δ-offset δ x) (-r) - offset δ x

lemma offset_zero {δ x : ℝ} (hd : 0 < δ) (hx : x ≤ δ/3) : offset δ x = 0 := by
  simp [offset,slope_flat (by positivity : 0 < δ/3) hx]

lemma offset_full {δ : ℝ} (hd : 0 < δ) : offset δ δ = δ := by
  simp [offset,slope_full (by positivity : 0 < δ/3) (show 2*(δ/3) ≤ δ by linarith)]

lemma offset_bounds {δ x : ℝ} (hx : 0 ≤ x) : offset δ x ∈ Icc 0 x :=
  ⟨mul_nonneg hx (smoothTransition.nonneg _),
    mul_le_of_le_one_right hx (smoothTransition.le_one _)⟩

lemma at_bottom {δ : ℝ} (hd : 0 < δ) (b r : ℝ) :
    footprint b δ δ r = r ∧ second b δ δ r = r-δ := by
  simp [footprint,second,offset_full hd,addLength]

lemma at_wall {δ b x r : ℝ} (hd : 0 < δ) (hb : 0 < b) (hx : x ≤ δ/3)
    (hr : |r| ≤ b) : footprint b δ x r = r ∧ second b δ x r = r := by
  simp [footprint,second,offset_zero hd hx,addLength,slope_flat hb (le_abs_self r |>.trans hr),
    slope_flat hb ((neg_le_abs r).trans hr)]

lemma at_center {b δ x r : ℝ} (hb : 0 < b) (hr : r ≤ -(2*b)) :
    footprint b δ x r = r ∧ second b δ x r = r-δ := by
  rw [footprint,second,addLength,addLength,slope_flat hb (by linarith : r ≤ b),
    slope_full hb (by linarith : 2*b ≤ -r)]
  constructor <;> ring

lemma at_exterior {b δ x r : ℝ} (hb : 0 < b) (hr : 2*b ≤ r) :
    second b δ x r = footprint b δ x r - x := by
  rw [footprint,second,addLength,addLength,slope_full hb hr,
    slope_flat hb (by linarith : -r ≤ b)]
  ring


def magnitude (k r : ℝ) := r * √(1+k^2)
def phase (k t : ℝ) := (1+2*arctan k/π)*t - arctan k

lemma mag_sq (k r : ℝ) : magnitude k r ^ 2 = (1+k^2)*r^2 := by
  rw [magnitude,mul_pow,sq_sqrt (by positivity),mul_comm]

lemma tilt_polar (k r t : ℝ) : tilt k r t = ray (magnitude k r) (phase k t) := by
  have h : √(1+k^2) ≠ 0 := by positivity
  simp only [tilt,ray,magnitude,phase,cos_sub,sin_sub,cos_arctan,sin_arctan,Prod.mk.injEq]
  constructor <;> field_simp

lemma phase_range {k : ℝ} (hk : 0 ≤ k) :
    BijOn (phase k) (Icc 0 π) (Icc (-arctan k) (π+arctan k)) := by
  have ha := arctan_nonneg.mpr hk
  have hm : StrictMono (phase k) := fun _ _ h =>
    (sub_lt_sub_iff_right _).mpr (mul_lt_mul_of_pos_left h (by positivity : 0 < 1+2*arctan k/π))
  have h0 : phase k 0 = -arctan k := by simp [phase]
  have h1 : phase k π = π+arctan k := by unfold phase; field_simp; ring
  have hc : Continuous (phase k) := by unfold phase; fun_prop
  refine ⟨fun x hx => ⟨h0 ▸ hm.monotone hx.1,h1 ▸ hm.monotone hx.2⟩,hm.injective.injOn,?_⟩
  simpa [SurjOn,h0,h1] using intermediate_value_Icc pi_pos.le hc.continuousOn

lemma profile_mono {a : ℝ} (ha : 0 < a) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    slope a x * x ≤ slope a y * y :=
  mul_le_mul (smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) ha.le))
    h hx (smoothTransition.nonneg _)

/-- On a fixed circle the graph test is just a lower bound on the ordinate. -/
lemma ordinate {a r v u : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (he : v^2+u^2 = (1+slope a r ^ 2)*r^2) :
    -profile a v ≤ u ↔ -(slope a r*r) ≤ u := by
  have hn : 0 ≤ slope a r := smoothTransition.nonneg _
  have ht := mul_nonneg hn hr
  rcases lt_or_ge |v| r with h|h
  · have hp : profile a v ≤ slope a r*r := profile_mono ha (abs_nonneg _) h.le
    exact ⟨fun l => by linarith,fun l => by
      have hu : 0 ≤ u := by
        by_contra! hneg
        nlinarith [sq_abs v,abs_nonneg v,mul_self_le_mul_self (neg_nonneg.mpr hneg.le) (show -u ≤ slope a r*r by linarith),
          mul_self_lt_mul_self (abs_nonneg v) h]
      linarith [show 0 ≤ profile a v from mul_nonneg (smoothTransition.nonneg _) (abs_nonneg v)]⟩
  · have hp : slope a r*r ≤ profile a v := profile_mono ha hr h
    have hu : -(slope a r*r) ≤ u := by
      by_contra! hn'
      nlinarith [sq_abs v,mul_self_le_mul_self hr h,
        mul_self_lt_mul_self ht (show slope a r*r < -u by linarith)]
    exact iff_of_true (by linarith) hu

lemma tilt_mem {a r t : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (ht : t ∈ Icc 0 π) :
    -profile a (tilt (slope a r) r t).1 ≤ (tilt (slope a r) r t).2 := by
  apply (ordinate ha hr (tilt_radius _ _ _)).mpr
  let k := slope a r
  have hk : 0 ≤ k := smoothTransition.nonneg _
  have ht' := (phase_range hk).mapsTo ht
  have hb := arctan_lt_pi_div_two k
  have hs : sin (-arctan k) ≤ sin (phase k t) := by
    rcases le_total (phase k t) (π/2) with h|h
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) h ht'.1
    rw [← sin_pi_sub (phase k t)]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [ht'.2])
  have h0 := congrArg Prod.snd ((tilt_start k r).symm.trans (tilt_polar k r 0))
  change -(k*r) = magnitude k r * sin (phase k 0) at h0
  rw [show phase k 0 = -arctan k by simp [phase]] at h0
  change -(k*r) ≤ (tilt k r t).2
  rw [h0,tilt_polar]
  exact mul_le_mul_of_nonneg_left hs (by unfold magnitude; positivity)


lemma radius_exists (a v u : ℝ) : ∃ r : ℝ, 0 ≤ r ∧
    v^2+u^2 = (1+slope a r ^ 2)*r^2 := by
  let f := fun r => (1+slope a r ^ 2)*r^2
  let b := √(v^2+u^2)
  have hf : Continuous f := by unfold f slope; fun_prop
  have hb : 0 ≤ b := by unfold b; positivity
  have hy : v^2+u^2 ∈ Icc (f 0) (f b) := by
    constructor
    · simp only [f,zero_pow (by decide : 2 ≠ 0),mul_zero]; positivity
    · exact le_trans (sq_sqrt (show 0 ≤ v^2+u^2 by positivity)).symm.le
        (le_mul_of_one_le_left (sq_nonneg b) (le_add_of_nonneg_right (sq_nonneg _)))
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hb hf.continuousOn hy
  exact ⟨r,hr.1,he.symm⟩

theorem tilt_onto {a v u : ℝ} (ha : 0 < a) (hu : -profile a v ≤ u) :
    ∃ r t : ℝ, 0 ≤ r ∧ t ∈ Icc 0 π ∧ tilt (slope a r) r t = (v,u) := by
  obtain ⟨r,hr,he⟩ := radius_exists a v u
  rcases hr.eq_or_lt with hz|hp
  · subst r
    simp at he
    have hv : v = 0 := by nlinarith [sq_nonneg u]
    have hu' : u = 0 := by nlinarith [sq_nonneg v]
    exact ⟨0,0,le_rfl,⟨le_rfl,pi_pos.le⟩,by simp [tilt_start,hv,hu']⟩
  let k := slope a r
  let m := magnitude k r
  have hk : 0 ≤ k := smoothTransition.nonneg _
  have hm : 0 < m := by unfold m magnitude; positivity
  have he' : v^2+u^2 = m^2 := he.trans (mag_sq k r).symm
  have hh : -(k*r) ≤ u := (ordinate ha hr he).mp hu
  have hb : u/m ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc,le_div_iff₀ hm,div_le_iff₀ hm]
    constructor <;> nlinarith [sq_nonneg v]
  let θ := arcsin (u/m)
  have hθ : θ ∈ Icc (-(π/2)) (π/2) := arcsin_mem_Icc _
  have hα := arctan_nonneg.mpr hk
  have h0 := congrArg Prod.snd ((tilt_start k r).symm.trans (tilt_polar k r 0))
  change -(k*r) = m * sin (phase k 0) at h0
  rw [show phase k 0 = -arctan k by simp [phase]] at h0
  have hl : -arctan k ≤ θ := by
    apply (le_arcsin_iff_sin_le ⟨by linarith [arctan_lt_pi_div_two k],
      by linarith [pi_pos]⟩ hb).mpr
    rw [le_div_iff₀ hm,mul_comm]
    exact h0 ▸ hh
  have hs : m*sin θ = u := by
    rw [show sin θ = u/m from sin_arcsin' hb,mul_div_cancel₀ _ hm.ne']
  have hc : m*cos θ = |v| := by
    have hsq : (m*cos θ)^2 = |v|^2 := by
      rw [sq_abs,mul_pow]
      have hsu : m^2 * sin θ ^ 2 = u^2 := by rw [← mul_pow,hs]
      linear_combination m^2 * sin_sq_add_cos_sq θ - hsu - he'
    exact (sq_eq_sq₀ (mul_nonneg hm.le (cos_nonneg_of_mem_Icc hθ)) (abs_nonneg v)).mp hsq
  have hex : ∃ β ∈ Icc (-arctan k) (π+arctan k), ray m β = (v,u) := by
    rcases le_total 0 v with hv|hv
    · exact ⟨θ,⟨hl,by linarith [hθ.2,pi_pos]⟩,Prod.ext (hc.trans (abs_of_nonneg hv)) hs⟩
    · exact ⟨π-θ,⟨by linarith [hθ.2,pi_pos],by linarith⟩,by
        simp [ray,cos_pi_sub,sin_pi_sub,hc,hs,abs_of_nonpos hv]⟩
  obtain ⟨β,hβ,eb⟩ := hex
  obtain ⟨t,ht,et⟩ := (phase_range hk).surjOn hβ
  exact ⟨r,t,hr,ht,(tilt_polar k r t).trans ((congrArg (ray m) et).trans eb)⟩


lemma tilt_unique {a r s t w : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ht : t ∈ Icc 0 π) (hw : w ∈ Icc 0 π)
    (he : tilt (slope a r) r t = tilt (slope a s) s w) :
    r = s ∧ (r = 0 ∨ t = w) := by
  have eq : r = s := by
    apply (radius_strict ha).injOn hr hs
    change (1+slope a r ^ 2)*r^2 = (1+slope a s ^ 2)*s^2
    rw [← tilt_radius (slope a r) r t,← tilt_radius (slope a s) s w,he]
  subst s
  refine ⟨rfl,or_iff_not_imp_left.mpr fun hn => ?_⟩
  let k := slope a r
  have hk : 0 ≤ k := smoothTransition.nonneg _
  have hm : magnitude k r ≠ 0 :=
    mul_ne_zero hn (by positivity)
  rw [tilt_polar,tilt_polar] at he
  have hc : cos (phase k t) = cos (phase k w) :=
    mul_left_cancel₀ hm (congrArg Prod.fst he)
  have hsin : sin (phase k t) = sin (phase k w) :=
    mul_left_cancel₀ hm (congrArg Prod.snd he)
  obtain ⟨htl,htr⟩ := (phase_range hk).mapsTo ht
  obtain ⟨hwl,hwr⟩ := (phase_range hk).mapsTo hw
  apply (phase_range hk).injOn ht hw
  have hb := arctan_lt_pi_div_two k
  apply sub_eq_zero.mp
  apply (cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp
  rw [cos_sub,hc,hsin]
  nlinarith [sin_sq_add_cos_sq (phase k w)]


def factor (a r : ℝ) := √(1+slope a r^2)
def distance (a r : ℝ) := r * factor a r
def recover (a : ℝ) := Function.invFunOn (distance a) (Ici 0)

lemma factor_smooth (a : ℝ) : ContDiff ℝ ∞ (factor a) := by
  unfold factor slope
  fun_prop (disch := intros; positivity)

lemma distance_smooth (a : ℝ) : ContDiff ℝ ∞ (distance a) :=
  contDiff_id.mul (factor_smooth a)

lemma distance_pos {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : 0 ≤ r) :
    0 < deriv (distance a) r := by
  have hm : Monotone (factor a) := by
    intro x y h
    have hu : slope a x ≤ slope a y :=
      smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) ha.le)
    have hn : 0 ≤ slope a x := smoothTransition.nonneg _
    exact sqrt_le_sqrt (by nlinarith)
  have hd := (hasDerivAt_id' r).mul (((factor_smooth a).differentiable (by simp) r).hasDerivAt)
  change HasDerivAt (distance a) _ r at hd
  rw [hd.deriv,one_mul]
  exact add_pos_of_pos_of_nonneg (by unfold factor; positivity)
    (mul_nonneg hr hm.deriv_nonneg)

lemma distance_strict {a : ℝ} (ha : 0 < a) : StrictMonoOn (distance a) (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) (distance_smooth a).continuous.continuousOn
    (fun _ h => distance_pos ha (interior_subset h))

lemma recover_eq {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    recover a (distance a r) = r :=
  (distance_strict ha).injOn.leftInvOn_invFunOn hr

lemma recover_smooth {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ContDiffAt ℝ ∞ (recover a) (distance a r) := by
  have h := (distance_smooth a).contDiffAt (x := r)
  have hd := (h.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv (distance_pos ha hr.le).ne'
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := h.toOpenPartialHomeomorph (distance a) hd hn
  have hu : distance a r ∈ e.target := h.image_mem_toOpenPartialHomeomorph_target hd hn
  have hx : e.symm (distance a r) = r :=
    e.left_inv (h.mem_toOpenPartialHomeomorph_source hd hn)
  have hs : ContDiffAt ℝ ∞ e.symm (distance a r) := h.to_localInverse hd hn
  apply hs.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hu,hs.continuousAt.eventually
    (lt_mem_nhds (show 0 < e.symm (distance a r) by rwa [hx]))] with v hv hv'
  exact (congrArg (recover a) (e.right_inv hv).symm).trans
    (recover_eq ha (le_of_lt (show 0 < e.symm v from hv')))

def rotate (z : Plane) : ℂ := ⟨z.2,-z.1⟩
def azimuth (z : Plane) := (rotate z).arg + π/2
lemma rotate_smooth : ContDiff ℝ ∞ rotate := by
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    (show ContDiff ℝ ∞ (fun z : Plane => (z.2,-z.1)) by fun_prop)

lemma rotate_ray {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (-(π/2)) (3*π/2)) :
    ‖rotate (ray r t)‖ = r ∧ azimuth (ray r t) = t ∧
    rotate (ray r t) ∈ Complex.slitPlane := by
  have he : rotate (ray r t) = r * Complex.exp ((↑(t-π/2) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    apply Complex.ext <;> simp [rotate,ray,-Complex.ofReal_cos,-Complex.ofReal_sin,
      cos_sub,sin_sub]
  have hb : -π < t-π/2 ∧ t-π/2 < π := by constructor <;> linarith [ht.1,ht.2]
  have harg : (rotate (ray r t)).arg = t-π/2 := by
    rw [he,Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨hb.1,hb.2.le⟩
  have hnorm : ‖rotate (ray r t)‖ = r := by
    rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,norm_of_nonneg hr.le]
  exact ⟨hnorm,by rw [azimuth,harg,sub_add_cancel],
    Complex.mem_slitPlane_iff_arg.mpr ⟨harg.trans_ne hb.2.ne,
      norm_pos_iff.mp (hnorm.symm ▸ hr)⟩⟩

lemma azimuth_smooth {z : Plane} (hz : rotate z ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ azimuth z := by
  have hl : ContDiffAt ℝ ∞ (fun y => Complex.log (rotate y)) z :=
    ((Complex.contDiffAt_log hz).restrict_scalars ℝ).comp z rotate_smooth.contDiffAt
  have hu : ContDiffAt ℝ ∞ (fun y => (rotate y).arg) z := by
    simp_rw [← Complex.log_im]
    exact Complex.imCLM.contDiff.contDiffAt.comp z hl
  exact hu.add contDiffAt_const


def unphase (k t : ℝ) := (t + arctan k)/(1+2*arctan k/π)

lemma unphase_phase {k : ℝ} (hk : 0 ≤ k) (t : ℝ) :
    unphase k (phase k t) = t := by
  have ha := arctan_nonneg.mpr hk
  unfold unphase phase
  rw [sub_add_cancel,mul_div_cancel_left₀ _ (by positivity)]

/-- Written as a displacement so that the extension on the full plane
is the identity near zero, independently of the choice of argument. -/
def push (a : ℝ) (z : Plane) : Plane :=
  let r := ‖rotate z‖
  let t := azimuth z
  z + (tilt (slope a r) r t - ray r t)

def pull (a : ℝ) (z : Plane) : Plane :=
  let r := recover a ‖rotate z‖
  let k := slope a r
  let t := unphase k (azimuth z)
  z + (ray r t - tilt k r t)

lemma tilt_info {a r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc 0 π) :
    ‖rotate (tilt (slope a r) r t)‖ = distance a r ∧
    azimuth (tilt (slope a r) r t) = phase (slope a r) t ∧
    rotate (tilt (slope a r) r t) ∈ Complex.slitPlane := by
  rw [tilt_polar]
  obtain ⟨hl,hu⟩ := (phase_range (show 0 ≤ slope a r from smoothTransition.nonneg _)).mapsTo ht
  have hb := arctan_lt_pi_div_two (slope a r)
  exact rotate_ray (by unfold magnitude; positivity) ⟨by linarith,by linarith⟩

lemma push_ray (a : ℝ) {r t : ℝ} (hr : 0 ≤ r) (ht : t ∈ Icc 0 π) :
    push a (ray r t) = tilt (slope a r) r t := by
  rcases hr.eq_or_lt with h|h
  · subst r
    simp [push,tilt,ray,show rotate (0,0) = 0 by apply Complex.ext <;> simp [rotate]]
  obtain ⟨hn,he,_⟩ := rotate_ray h (show t ∈ Ioo (-(π/2)) (3*π/2) from
    ⟨by linarith [ht.1,pi_pos],by linarith [ht.2,pi_pos]⟩)
  simp only [push,hn,he]
  abel

lemma recover_small {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (h : r ≤ a) :
    recover a r = r := by
  have he : distance a r = r := by simp [distance,factor,slope_flat ha h]
  simpa only [he] using recover_eq ha hr

lemma pull_ray {a r t : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (ht : t ∈ Icc 0 π) :
    pull a (tilt (slope a r) r t) = ray r t := by
  rcases hr.eq_or_lt with h|h
  · subst r
    rw [slope_flat ha ha.le,tilt_zero]
    simp [pull,tilt,ray,show rotate (0,0) = 0 by apply Complex.ext <;> simp [rotate],recover_small ha le_rfl ha.le]
  obtain ⟨hn,he,_⟩ := tilt_info (a := a) h ht
  simp only [pull,hn,he,recover_eq ha h.le,
    unphase_phase (show 0 ≤ slope a r from smoothTransition.nonneg _)]
  abel

lemma smooth_zero {a : ℝ} (ha : 0 < a) :
    ContDiffAt ℝ ∞ (push a) 0 ∧ ContDiffAt ℝ ∞ (pull a) 0 := by
  have h : ∀ᶠ z in 𝓝 (0 : Plane), ‖rotate z‖ < a :=
    rotate_smooth.continuous.continuousAt.norm.eventually
      (gt_mem_nhds (show ‖rotate 0‖ < a by simpa [show rotate 0 = 0 by apply Complex.ext <;> simp [rotate]]))
  constructor
  · apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [h] with z hz
    simp [push,slope_flat ha hz.le,tilt_zero]
  · apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [h] with z hz
    simp [pull,recover_small ha (norm_nonneg _) hz.le,slope_flat ha hz.le,tilt_zero]

lemma tilt_smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => tilt z.1 z.2.1 z.2.2) := by
  unfold tilt ray
  have h : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => arctan z.1) := contDiff_fst.arctan
  fun_prop

lemma push_smooth {a r t : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (ht : t ∈ Icc 0 π) :
    ContDiffAt ℝ ∞ (push a) (ray r t) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    rw [show ray 0 t = 0 by simp [ray]]
    exact (smooth_zero ha).1
  obtain ⟨_,_,hu⟩ := rotate_ray h (show t ∈ Ioo (-(π/2)) (3*π/2) from
    ⟨by linarith [ht.1,pi_pos],by linarith [ht.2,pi_pos]⟩)
  have hl := azimuth_smooth hu
  have hn := rotate_smooth.contDiffAt.norm ℂ (Complex.slitPlane_ne_zero hu)
  have hs : ContDiff ℝ ∞ (slope a) := by unfold slope; fun_prop
  exact contDiffAt_id.add ((tilt_smooth.contDiffAt.comp _
    ((hs.contDiffAt.comp _ hn).prodMk (hn.prodMk hl))).sub
      ((hn.mul hl.cos).prodMk (hn.mul hl.sin)))

lemma pull_smooth {a r t : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (ht : t ∈ Icc 0 π) :
    ContDiffAt ℝ ∞ (pull a) (tilt (slope a r) r t) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    rw [slope_flat ha ha.le,tilt_zero,show ray 0 t = 0 by simp [ray]]
    exact (smooth_zero ha).2
  obtain ⟨he,_,hu⟩ := tilt_info (a := a) h ht
  have hl := azimuth_smooth hu
  have hn := rotate_smooth.contDiffAt.norm ℂ (Complex.slitPlane_ne_zero hu)
  have hi := recover_smooth ha h
  rw [← he] at hi
  have hd := hi.comp (tilt (slope a r) r t) (f := fun y => ‖rotate y‖) hn
  have hs : ContDiff ℝ ∞ (slope a) := by unfold slope; fun_prop
  have hk := hs.contDiffAt.comp _ hd
  have ht' : ContDiffAt ℝ ∞ (fun z => unphase (slope a (recover a ‖rotate z‖)) (azimuth z))
      (tilt (slope a r) r t) := by
    refine (hl.add hk.arctan).div (contDiffAt_const.add
      ((contDiffAt_const.mul hk.arctan).div_const π)) ?_
    have hp (v : ℝ) : 0 ≤ arctan (slope a v) := arctan_nonneg.mpr (smoothTransition.nonneg _)
    exact (show 0 < 1+2*arctan (slope a (recover a ‖rotate (tilt (slope a r) r t)‖))/π from
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg
        (mul_nonneg (by norm_num) (hp _)) pi_pos.le)).ne'
  exact contDiffAt_id.add (((hd.mul ht'.cos).prodMk (hd.mul ht'.sin)).sub
    (tilt_smooth.contDiffAt.comp _ (hk.prodMk (hd.prodMk ht'))))


abbrev Rounded (a : ℝ) := {z : Plane // -profile a z.1 ≤ z.2}

lemma push_range {a : ℝ} (ha : 0 < a) (z : Angles.Upper) :
    -profile a (push a z.val).1 ≤ (push a z.val).2 ∧
    pull a (push a z.val) = z.val ∧ ContDiffAt ℝ ∞ (push a) z.val := by
  obtain ⟨r,t,hr,ht,e⟩ := Angles.sectorEquiv.1 z
  rw [e,push_ray a hr ht]
  exact ⟨tilt_mem ha hr ht,pull_ray ha hr ht,push_smooth ha hr ht⟩

lemma pull_range {a : ℝ} (ha : 0 < a) (z : Rounded a) :
    0 ≤ (pull a z.val).2 ∧ push a (pull a z.val) = z.val ∧
      ContDiffAt ℝ ∞ (pull a) z.val := by
  obtain ⟨r,t,hr,ht,e⟩ := tilt_onto ha z.property
  change tilt _ _ _ = z.val at e
  rw [← e,pull_ray ha hr ht]
  exact ⟨mul_nonneg hr (sin_nonneg_of_mem_Icc ht),push_ray a hr ht,pull_smooth ha hr ht⟩

def flatten {a : ℝ} (ha : 0 < a) : Angles.Upper ≃ₜ Rounded a where
  toFun z := ⟨push a z.val,(push_range ha z).1⟩
  invFun z := ⟨pull a z.val,(pull_range ha z).1⟩
  left_inv z := Subtype.ext (push_range ha z).2.1
  right_inv z := Subtype.ext (pull_range ha z).2.1
  continuous_toFun := continuous_iff_continuousAt.mpr fun z =>
    IsInducing.subtypeVal.continuousAt_iff.mpr
      ((push_range ha z).2.2.continuousAt.comp continuous_subtype_val.continuousAt)
  continuous_invFun := continuous_iff_continuousAt.mpr fun z =>
    IsInducing.subtypeVal.continuousAt_iff.mpr
      ((pull_range ha z).2.2.continuousAt.comp continuous_subtype_val.continuousAt)


open Angles TraceCharts
variable {a δ L : ℝ} {e : Upper ≃ₜ Wide}

def Raw (δ L : ℝ) (z : Wide) : Prop :=
  -1 ≤ z.val.2 ∧ -1-δ ≤ z.val.1 ∧ z.val.2 ≤ δ ∧ z.val.1+z.val.2 < L

def Inside (δ L : ℝ) (z : Rounded a) : Prop :=
  z.val ∈ region δ (profile a) ∧ z.val.1 < L

lemma bounds_iff (ha : 0 < a) (hd : 4*a < δ) (hl : δ < L) (hd' : δ < 1)
    (he : Turns e (3/2)) (z : Upper) :
    Raw δ L (e z) ↔ Inside δ L (flatten ha z) := by
  obtain ⟨r,t,hr,ht,eq⟩ := sectorEquiv.1 z
  have hb := (flatten ha z).property
  unfold Raw Inside region
  simp only [mem_ofPred_eq]
  change _ ↔ ( _ ∧ _ ∧ -profile a (flatten ha z).val.1 ≤ (flatten ha z).val.2 ∧ _) ∧ _
  rw [and_iff_right hb]
  have hf : (flatten ha z).val = tilt (slope a r) r t := by
    change push a z.val = _
    rw [eq,push_ray a hr ht]
  rw [hf,he r t hr ht z eq]
  rcases le_or_gt (2*a) r with h|h
  · rw [slope_full ha h,tilt_one]
    unfold diagonal
    constructor
    · rintro ⟨a₁,a₂,a₃,a₄⟩
      exact ⟨⟨by linarith,by linarith,by linarith⟩,by linarith⟩
    · rintro ⟨⟨a₁,a₂,a₃⟩,a₄⟩
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · obtain ⟨hx,hy⟩ := small_ray (t := 3/2*t) (show r ∈ Ico 0 (2*a) from ⟨hr,h⟩)
    have hm : magnitude (slope a r) r ∈ Ico 0 (4*a) := by
      have hk : slope a r ≤ 1 := smoothTransition.le_one _
      have hk' : 0 ≤ slope a r := smoothTransition.nonneg _
      have hs : √(1+slope a r^2) ≤ 2 := (sqrt_le_iff).mpr ⟨by norm_num,by nlinarith⟩
      exact ⟨by unfold magnitude; positivity,
        (mul_le_mul_of_nonneg_left hs hr).trans_lt (by linarith)⟩
    rw [tilt_polar]
    obtain ⟨hv,hu⟩ := small_ray (t := phase (slope a r) t) hm
    replace hx := abs_lt.mp hx
    replace hy := abs_lt.mp hy
    replace hv := abs_lt.mp hv
    replace hu := abs_lt.mp hu
    constructor
    · intro
      exact ⟨⟨by linarith,by linarith,by linarith⟩,by linarith⟩
    · intro
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def sliceChart (ha : 0 < a) (hd : 4*a < δ) (hl : δ < L) (hd' : δ < 1)
    (he : Turns e (3/2)) :
    {z : Upper // Raw δ L (e z)} ≃ₜ {z : Rounded a // Inside δ L z} :=
  (flatten ha).subtype (bounds_iff ha hd hl hd' he)

lemma flip_inside (ha : 0 < a) (hd : 4*a < δ) (hd' : δ < 1)
    {z : Rounded a} (hz : Inside δ L z) :
    flip δ (profile a) z.val ∈ region δ (profile a) :=
  (modelReversal δ ha (by linarith) ⟨z.val,hz.1⟩).property

def flipPoint (ha : 0 < a) (hd : 4*a < δ) (hd' : δ < 1)
    (z : {z : Rounded a // Inside δ L z}) : {z : Rounded a // Inside δ L z} :=
  let h := flip_inside ha hd hd' z.property
  ⟨⟨flip δ (profile a) z.val.val,h.2.2.1⟩,h,z.property.2⟩

lemma flipPoint_cont (ha : 0 < a) (hd : 4*a < δ) (hd' : δ < 1) :
    Continuous (flipPoint (L := L) ha hd hd') :=
  IsInducing.subtypeVal.continuous_iff.mpr (IsInducing.subtypeVal.continuous_iff.mpr
    ((flip_smooth (profile_smooth ha) δ).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)))

def turnSlice (ha : 0 < a) (hd : 4*a < δ) (hl : δ < L) (hd' : δ < 1)
    (he : Turns e (3/2)) :
    {z : Upper // Raw δ L (e z)} ≃ₜ {z : Upper // Raw δ L (e z)} :=
  let c := sliceChart ha hd hl hd' he
  let f := flipPoint (L := L) ha hd hd'
  have hi : Function.Involutive f := fun z =>
    Subtype.ext (Subtype.ext (involutive δ (profile a) z.val.val))
  let j : {z : Rounded a // Inside δ L z} ≃ₜ {z : Rounded a // Inside δ L z} :=
    ⟨⟨f,f,hi,hi⟩,flipPoint_cont ha hd hd',flipPoint_cont ha hd hd'⟩
  c.trans (j.trans c.symm)


lemma recover_pos {a u : ℝ} (ha : 0 < a) (hu : 0 < u) : ContDiffAt ℝ ∞ (recover a) u := by
  obtain ⟨r,hr,he⟩ := radius_exists a u 0
  have hr' : 0 < r := hr.lt_of_ne (by rintro h; subst r; simp [hu.ne'] at he)
  have hv : u = distance a r := by
    refine (sq_eq_sq₀ hu.le (by unfold distance factor; positivity)).mp ?_
    simpa only [distance,factor,magnitude,zero_pow (by decide : 2 ≠ 0),add_zero] using
      he.trans (mag_sq (slope a r) r).symm
  rw [hv]
  exact recover_smooth ha hr'

lemma regular_patch (ha : 0 < a) {z : Plane} (hz : rotate z ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (push a) z ∧ ContDiffAt ℝ ∞ (pull a) z := by
  have hl := azimuth_smooth hz
  have hn := rotate_smooth.contDiffAt.norm ℂ (Complex.slitPlane_ne_zero hz)
  have hs : ContDiff ℝ ∞ (slope a) := by unfold slope; fun_prop
  constructor
  · exact contDiffAt_id.add ((tilt_smooth.contDiffAt.comp _
      ((hs.contDiffAt.comp _ hn).prodMk (hn.prodMk hl))).sub
        ((hn.mul hl.cos).prodMk (hn.mul hl.sin)))
  have hi := recover_pos ha (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz))
  have hd := hi.comp z (f := fun y => ‖rotate y‖) hn
  have hk := hs.contDiffAt.comp _ hd
  have ht' : ContDiffAt ℝ ∞ (fun w => unphase (slope a (recover a ‖rotate w‖)) (azimuth w)) z := by
    refine (hl.add hk.arctan).div (contDiffAt_const.add
      ((contDiffAt_const.mul hk.arctan).div_const π)) ?_
    have hp (v : ℝ) : 0 ≤ arctan (slope a v) := arctan_nonneg.mpr (smoothTransition.nonneg _)
    exact (show 0 < 1+2*arctan (slope a (recover a ‖rotate z‖))/π from
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg
        (mul_nonneg (by norm_num) (hp _)) pi_pos.le)).ne'
  exact contDiffAt_id.add (((hd.mul ht'.cos).prodMk (hd.mul ht'.sin)).sub
    (tilt_smooth.contDiffAt.comp _ (hk.prodMk (hd.prodMk ht'))))

lemma regular_near (ha : 0 < a) {z : Plane} (hz : z = 0 ∨ rotate z ∈ Complex.slitPlane) :
    ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (push a) y ∧ ContDiffAt ℝ ∞ (pull a) y := by
  rcases hz with rfl|hz
  · have h : ∀ᶠ z in 𝓝 (0 : Plane), ‖rotate z‖ < a :=
      rotate_smooth.continuous.continuousAt.norm.eventually
        (gt_mem_nhds (show ‖rotate 0‖ < a by simpa [show rotate 0 = 0 by apply Complex.ext <;> simp [rotate]]))
    filter_upwards [eventually_eventually_nhds.mpr h] with y hy
    constructor
    · apply contDiffAt_id.congr_of_eventuallyEq
      filter_upwards [hy] with u hu
      simp [push,slope_flat ha hu.le,tilt_zero]
    · apply contDiffAt_id.congr_of_eventuallyEq
      filter_upwards [hy] with u hu
      simp [pull,recover_small ha (norm_nonneg _) hu.le,slope_flat ha hu.le,tilt_zero]
  · filter_upwards [rotate_smooth.continuous.continuousAt.eventually
      (Complex.isOpen_slitPlane.eventually_mem hz)] with y hy using regular_patch ha hy

lemma push_near (ha : 0 < a) (z : Upper) : ∀ᶠ y in 𝓝 z.val, ContDiffAt ℝ ∞ (push a) y := by
  apply Filter.Eventually.mono (regular_near ha ?_) (fun _ h => h.1)
  obtain ⟨r,t,hr,ht,eq⟩ := sectorEquiv.1 z
  rw [eq]
  rcases hr.eq_or_lt with h|h
  · left; simp [← h,ray]
  exact Or.inr (rotate_ray h (show t ∈ Ioo (-(π/2)) (3*π/2) from
    ⟨by linarith [ht.1,pi_pos],by linarith [ht.2,pi_pos]⟩)).2.2

lemma pull_near (ha : 0 < a) (z : Rounded a) : ∀ᶠ y in 𝓝 z.val, ContDiffAt ℝ ∞ (pull a) y := by
  apply Filter.Eventually.mono (regular_near ha ?_) (fun _ h => h.2)
  obtain ⟨r,t,hr,ht,eq⟩ := tilt_onto ha z.property
  change tilt _ _ _ = z.val at eq
  rw [← eq]
  rcases hr.eq_or_lt with h|h
  · left; simp [← h,tilt,ray]
  exact Or.inr (tilt_info (a := a) h ht).2.2

lemma turn_formula (ha : 0 < a) (hd : 4*a < δ) (hl : δ < L) (hd' : δ < 1)
    (he : Turns e (3/2)) (z : {z : Upper // Raw δ L (e z)}) :
    (turnSlice ha hd hl hd' he z).val.val =
      pull a (flip δ (profile a) (push a z.val.val)) := rfl

lemma turn_involutive (ha : 0 < a) (hd : 4*a < δ) (hl : δ < L) (hd' : δ < 1)
    (he : Turns e (3/2)) : Function.Involutive (turnSlice ha hd hl hd' he) := by
  intro z
  let c := sliceChart ha hd hl hd' he
  let f := flipPoint (L := L) ha hd hd'
  change c.symm (f (c (c.symm (f (c z))))) = z
  have hi : Function.Involutive f := fun w =>
    Subtype.ext (Subtype.ext (involutive δ (profile a) w.val.val))
  rw [c.apply_symm_apply,hi _,c.symm_apply_apply]

lemma turn_plot (ha : 0 < a) (hd : 4*a < δ) (hl : δ < L) (hd' : δ < 1)
    (he : Turns e (3/2)) {d : ℕ} {s : Set (Euclidean d)} {x : s}
    (g : s → {z : Upper // Raw δ L (e z)}) :
    Atlas.Plot (fun y => (g y).val.val) x ↔
    Atlas.Plot (fun y => (turnSlice ha hd hl hd' he (g y)).val.val) x := by
  let f := turnSlice ha hd hl hd' he
  have fw (u : s → {z : Upper // Raw δ L (e z)}) (h : Atlas.Plot (fun y => (u y).val.val) x) :
      Atlas.Plot (fun y => (f (u y)).val.val) x := by
    have hp := Rounding.plot_comp_near h (push_near ha (u x).val) EventuallyEq.rfl
    have hf := hp.comp isOpen_univ (mem_univ _) (flip_smooth (profile_smooth ha) δ).contDiffOn
      EventuallyEq.rfl
    let w := flipPoint ha hd hd' (sliceChart ha hd hl hd' he (u x))
    exact Rounding.plot_comp_near hf (pull_near ha w.val) EventuallyEq.rfl
  refine ⟨fw g,fun h => ?_⟩
  have hh := fw (f ∘ g) h
  simpa only [Function.comp_apply,f,turn_involutive ha hd hl hd' he _] using hh


lemma push_far (ha : 0 < a) (he : Turns e (3/2)) (z : Upper)
    (h : 2*a ≤ |(e z).val.1| ∨ 2*a ≤ |(e z).val.2|) :
    push a z.val = diagonal (e z).val.2 (e z).val.1 := by
  obtain ⟨r,t,hr,ht,eq⟩ := sectorEquiv.1 z
  have he' := he _ _ hr ht z eq
  have hs : 2*a ≤ r := by
    by_contra! hn
    obtain ⟨h₁,h₂⟩ := small_ray (t := 3/2*t) (show r ∈ Ico 0 (2*a) from ⟨hr,hn⟩)
    rw [he'] at h
    exact h.elim h₁.not_ge h₂.not_ge
  rw [eq,push_ray a hr ht,slope_full ha hs,tilt_one,he']

lemma pull_boundary (ha : 0 < a) (v : ℝ) :
    pull a (v,-profile a v) = (v,0) := by
  rcases le_total 0 v with h|h
  · have he := pull_ray ha h (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
    rw [tilt_start] at he
    simpa [profile,abs_of_nonneg h,ray] using he
  · have he := pull_ray ha (neg_nonneg.mpr h) (show π ∈ Icc 0 π from ⟨pi_pos.le,le_rfl⟩)
    rw [tilt_end] at he
    simpa [profile,abs_of_nonpos h,ray] using he

lemma turn_bottom (ha : 0 < a) (hd : 4*a < δ) (hl : δ < L) (hd' : δ < 1)
    (he : Turns e (3/2)) (z : {z : Upper // Raw δ L (e z)}) (v : ℝ)
    (h : (e z.val).val = (v-δ,δ)) :
    (turnSlice ha hd hl hd' he z).val.val = (v,0) := by
  have hs : 2*a ≤ |(e z.val).val.2| := by
    rw [h]
    exact le_trans (by linarith) (le_abs_self δ)
  rw [turn_formula,push_far ha he z.val (.inr hs),h]
  have hu : diagonal δ (v-δ) = (v,2*δ-v) := by unfold diagonal; congr 1 <;> ring
  change pull a (flip δ (profile a) (diagonal δ (v-δ))) = _
  rw [hu,(exchanges δ v (profile a)).1,pull_boundary ha]

lemma turn_between (ha : 0 < a) (hd : 4*a < δ) (hl : δ < L) (hd' : δ < 1)
    (he : Turns e (3/2)) (z w : {z : Upper // Raw δ L (e z)})
    (hz : 2*a ≤ |(e z.val).val.1| ∨ 2*a ≤ |(e z.val).val.2|)
    (hw : 2*a ≤ |(e w.val).val.1| ∨ 2*a ≤ |(e w.val).val.2|)
    (hf : flip δ (profile a) (diagonal (e z.val).val.2 (e z.val).val.1) =
      diagonal (e w.val).val.2 (e w.val).val.1) :
    turnSlice ha hd hl hd' he z = w := by
  apply Subtype.ext
  apply Subtype.ext
  rw [turn_formula,push_far ha he _ hz,hf,← push_far ha he _ hw]
  exact (push_range ha w.val).2.1

end IndexGeometry.TOP08.Surgery.Reverse.Slice

namespace IndexGeometry.TOP08.Surgery.Reverse.Slice
open Angles TraceCharts
set_option maxHeartbeats 1000000
variable {a b c x r : ℝ}

def undo (b c s : ℝ) : ℝ := if s ≤ b then s else Function.invFun (addLength b c) s

lemma undo_add (hb : 0 < b) (hc : 0 ≤ c) (r : ℝ) :
    undo b c (addLength b c r) = r := by
  unfold undo
  split_ifs with h
  · have he : addLength b c b = b := by simp [addLength,slope_flat hb le_rfl]
    have hr := (length_strict hb hc).le_iff_le.mp (h.trans_eq he.symm)
    simp [addLength,slope_flat hb hr]
  exact Function.leftInverse_invFun (length_strict hb hc).injective r

lemma add_undo (hb : 0 < b) (hc : 0 ≤ c) (s : ℝ) :
    addLength b c (undo b c s) = s := by
  obtain ⟨r,rfl⟩ := length_surj b hc s
  rw [undo_add hb hc]

def Regular (b c : ℝ) := ∀ r, 0 < deriv (addLength b c) r

lemma regular_neighborhood (hb : 0 < b) (hc : 0 ≤ c) :
    ∀ᶠ y in 𝓝 c, Regular b y := by
  have hs : ContDiff ℝ ∞ (slope b) := by unfold slope; fun_prop
  have hd (y r : ℝ) : deriv (addLength b y) r = 1 + y * deriv (slope b) r :=
    ((hasDerivAt_id' r).add (((hs.differentiable (by simp) r).hasDerivAt).const_mul y)).deriv
  let U : Set Plane := {z | 0 < deriv (addLength b z.1) z.2}
  have ho : IsOpen U := by
    unfold U
    simp_rw [hd]
    exact isOpen_lt continuous_const (continuous_const.add (continuous_fst.mul
      ((hs.continuous_deriv (by simp)).comp continuous_snd)))
  have hsub : {c} ×ˢ Icc b (2*b) ⊆ U := by
    rintro ⟨y,r⟩ ⟨hy,_⟩
    change y = c at hy
    subst y
    exact lt_of_lt_of_le zero_lt_one (length_deriv hb hc r)
  obtain ⟨V,W,hV,_,hv,hw,h⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc ho hsub
  filter_upwards [hV.mem_nhds (hv rfl)] with y hy
  intro r
  by_cases hr : r ∈ Icc b (2*b)
  · exact h (show (y,r) ∈ V ×ˢ W from ⟨hy,hw hr⟩)
  have he : deriv (slope b) r = 0 := by
    rcases not_and_or.mp (mt mem_Icc.mpr hr) with h₁|h₂
    · have eq : slope b =ᶠ[𝓝 r] fun _ => 0 :=
        (gt_mem_nhds (lt_of_not_ge h₁) : ∀ᶠ t in 𝓝 r, t < b).mono fun _ ht => slope_flat hb ht.le
      rw [eq.deriv_eq]; simp
    · have eq : slope b =ᶠ[𝓝 r] fun _ => 1 :=
        (lt_mem_nhds (lt_of_not_ge h₂) : ∀ᶠ t in 𝓝 r, 2*b < t).mono fun _ ht => slope_full hb ht.le
      rw [eq.deriv_eq]; simp
  simp [hd,he]

lemma regular_undo (hb : 0 < b) (hc : Regular b c) (r : ℝ) :
    undo b c (addLength b c r) = r := by
  have hm := strictMono_of_deriv_pos hc
  unfold undo
  split_ifs with h
  · have he : addLength b c b = b := by simp [addLength,slope_flat hb le_rfl]
    have hr := hm.le_iff_le.mp (h.trans_eq he.symm)
    simp [addLength,slope_flat hb hr]
  exact Function.leftInverse_invFun hm.injective r

lemma undo_local (hb : 0 < b) (hc : ∀ᶠ y in 𝓝 c, Regular b y) (r : ℝ) :
    ContDiffAt ℝ ∞ (fun z : Plane => undo b z.1 z.2) (c,addLength b c r) := by
  let u : Plane := (c,addLength b c r)
  let F := fun z : Plane × ℝ => addLength b z.1.1 z.2 - z.1.2
  have hf : ContDiffAt ℝ ∞ F (u,r) := by unfold F addLength slope; fun_prop
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hi : ((fderiv ℝ F (u,r)).comp (ContinuousLinearMap.inr ℝ Plane ℝ)).IsInvertible := by
    have he := (hf.differentiableAt hn).hasFDerivAt.comp r
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) u r)
    have hh : DifferentiableAt ℝ (addLength b c) r := by unfold addLength slope; fun_prop
    have h' := (hh.hasDerivAt.sub_const u.2).hasFDerivAt_equiv (hc.self_of_nhds r).ne'
    exact ⟨_,h'.unique he⟩
  apply (hf.contDiffAt_implicitFunction hn hi).congr_of_eventuallyEq
  filter_upwards [hf.eventually_apply_implicitFunction hn hi,
    (continuous_fst.continuousAt (x := u)).eventually hc] with z hz hy
  change addLength b z.1 (hf.implicitFunction hn hi z) - z.2 = addLength b c r - addLength b c r at hz
  rw [sub_self,sub_eq_zero] at hz
  exact (congrArg (undo b z.1) hz.symm).trans (regular_undo hb hy _)

lemma undo_near (hb : 0 < b) {z : Plane} (hz : 0 ≤ z.1 ∨ z.2 < b) :
    ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (fun v : Plane => undo b v.1 v.2) w := by
  rcases hz with hc|ht
  · have he := eventually_eventually_nhds.mpr (regular_neighborhood hb hc)
    filter_upwards [continuous_fst.continuousAt.eventually he] with w hw
    have hf : Continuous (addLength b w.1) := by unfold addLength slope; fun_prop
    let l := min b w.2
    let u := max (2*b) (w.2-w.1)
    have hl : l ≤ b := min_le_left _ _
    have hu : 2*b ≤ u := le_max_left _ _
    have h : w.2 ∈ Icc (addLength b w.1 l) (addLength b w.1 u) := by
      rw [addLength,addLength,slope_flat hb hl,slope_full hb hu,mul_one,mul_zero,add_zero]
      exact ⟨min_le_right _ _,sub_le_iff_le_add.mp (le_max_right _ _)⟩
    obtain ⟨r,_,hr⟩ := intermediate_value_Icc (show l ≤ u by linarith) hf.continuousOn h
    simpa only [hr] using undo_local hb hw r
  · filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds ht)] with w hw
    apply contDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds (show w.2 < b from hw))]
      with v hv using if_pos (show v.2 < b from hv).le

structure Scale where
  L : ℝ
  b : ℝ
  δ : ℝ
  a : ℝ
  ha : 0 < a
  hd : 4*a < δ
  hb : 4*δ < b
  hl : 6*b < L
  small : L < 1
  e : Upper ≃ₜ Wide
  turns : Turns e (3/2)
  smooth : ExtendsSmoothly e
  back : ExtendsSmoothly e.symm

namespace Scale
variable (K : Scale)
lemma exists_below {R : ℝ} (hr : 0 < R) : ∃ K : Scale, K.L < R := by
  obtain ⟨e,he,hf,hg,_⟩ := wide_map
  obtain ⟨L,hL,hu⟩ := exists_between (lt_min hr zero_lt_one)
  exact ⟨⟨L,L/8,L/64,L/512,by positivity,by linarith,by linarith,by linarith,
    (lt_min_iff.mp hu).2,e,he,hf,hg⟩,(lt_min_iff.mp hu).1⟩

lemma dp : 0 < K.δ := by linarith [K.ha,K.hd]
lemma bp : 0 < K.b := by linarith [K.dp,K.hb]
lemma dl : K.δ < K.L := by linarith [K.dp,K.hb,K.hl]
lemma ds : K.δ < 1 := K.dl.trans K.small
lemma bs : 2*K.b < 1 := by linarith [K.bp,K.hl,K.small]

def X (h : ℝ) := undo (K.δ/3) (1-K.δ) h
def Y (x s : ℝ) := second K.b K.δ x (undo K.b (x-offset K.δ x) s)
def S' (x y : ℝ) :=
  footprint K.b K.δ x (-undo K.b (K.δ-offset K.δ x) (-(y+offset K.δ x)))

def contract (v : Plane) : Plane := (K.Y (K.X v.2) v.1,K.X v.2)
def expand (v : Plane) : Plane := (K.S' v.2 v.1,depth K.δ v.2)

lemma depth_mono : StrictMono (depth K.δ) :=
  length_strict (div_pos K.dp (by norm_num)) (sub_nonneg.mpr K.ds.le)
lemma X_depth (x : ℝ) : K.X (depth K.δ x) = x :=
  undo_add (div_pos K.dp (by norm_num)) (sub_nonneg.mpr K.ds.le) x
lemma depth_X (h : ℝ) : depth K.δ (K.X h) = h :=
  add_undo (div_pos K.dp (by norm_num)) (sub_nonneg.mpr K.ds.le) h
lemma depth_top : depth K.δ K.δ = 1 := by
  have h0 : depth K.δ 0 = 0 := depth_small K.dp (by linarith [K.dp])
  simpa [h0] using depth_symm K.dp 0

lemma off_le (hx : x ≤ K.δ) : offset K.δ x ≤ K.δ := by
  rcases le_total 0 x with h|h
  · exact (offset_bounds h).2.trans hx
  rw [offset_zero K.dp (by linarith [K.dp])]
  exact K.dp.le

lemma S_second (hx : x ≤ K.δ) (r : ℝ) :
    K.S' x (second K.b K.δ x r) = footprint K.b K.δ x r := by
  rw [S',second,sub_add_cancel,neg_neg,undo_add K.bp (sub_nonneg.mpr (K.off_le hx)),neg_neg]

lemma Y_foot (h : 0 ≤ x ∨ r ≤ 0) :
    K.Y x (footprint K.b K.δ x r) = second K.b K.δ x r := by
  unfold Y footprint
  rcases h with h|h
  · rw [undo_add K.bp (sub_nonneg.mpr (offset_bounds h).2)]
  have hr := h.trans K.bp.le
  simp [addLength,slope_flat K.bp hr,undo,hr]

lemma second_mono (hx : x ≤ K.δ) : StrictMono (second K.b K.δ x) := by
  intro r s hrs
  exact (sub_lt_sub_iff_right _).mpr (neg_lt_neg ((length_strict K.bp (sub_nonneg.mpr (K.off_le hx))) (neg_lt_neg hrs)))
lemma second_surj (hx : x ≤ K.δ) : Function.Surjective (second K.b K.δ x) := by
  intro y
  obtain ⟨r,hr⟩ := length_surj K.b (sub_nonneg.mpr (K.off_le hx)) (-(y+offset K.δ x))
  exact ⟨-r,by rw [second,neg_neg,hr]; ring⟩

lemma foot_zero (x : ℝ) : footprint K.b K.δ x 0 = 0 := by
  simp [footprint,addLength,slope_flat K.bp K.bp.le]

lemma second_zero (hx : x ≤ 0) : second K.b K.δ x 0 = 0 :=
  (at_wall K.dp K.bp (by linarith [K.dp] : x ≤ K.δ/3) (by simpa using K.bp.le : |(0:ℝ)| ≤ K.b)).2

def Physical (z : Plane) : Prop :=
  -1 ≤ z.2 ∧ z.2 ≤ 1 ∧ -1 ≤ z.1 ∧ z.1 < K.L ∧ (0 ≤ z.2 ∨ z.1 ≤ 0)

def Model (z : Plane) : Prop :=
  -1 ≤ z.2 ∧ z.2 ≤ K.δ ∧ -1-K.δ ≤ z.1 ∧ z.1+z.2 < K.L ∧ (0 ≤ z.2 ∨ z.1 ≤ 0)

lemma foot_of_nonpos (x : ℝ) (hr : r ≤ 0) : footprint K.b K.δ x r = r := by
  simp [footprint,addLength,slope_flat K.bp (hr.trans K.bp.le)]

lemma foot_mono (hx : 0 ≤ x) : StrictMono (footprint K.b K.δ x) :=
  length_strict K.bp (sub_nonneg.mpr (offset_bounds hx).2)

lemma depth_zero : depth K.δ 0 = 0 := depth_small K.dp (by linarith [K.dp])
lemma depth_neg : depth K.δ (-1) = -1 := depth_small K.dp (by linarith [K.dp])

lemma lower_iff (hx : x ≤ K.δ) (h : 0 ≤ x ∨ r ≤ 0) :
    -1 ≤ footprint K.b K.δ x r ↔ -1-K.δ ≤ second K.b K.δ x r := by
  have he := at_center (x := x) (δ := K.δ) K.bp (show (-1:ℝ) ≤ -(2*K.b) by linarith [K.bs])
  rw [← he.2,(K.second_mono hx).le_iff_le]
  rcases h with h|h
  · simpa only [he.1] using (K.foot_mono h).le_iff_le (a := -1) (b := r)
  rw [K.foot_of_nonpos x h]

lemma upper_iff (hx : x ≤ K.δ) (h : 0 ≤ x ∨ r ≤ 0) :
    footprint K.b K.δ x r < K.L ↔ second K.b K.δ x r + x < K.L := by
  rcases le_or_gt (2*K.b) r with he|he
  · rw [at_exterior K.bp he,sub_add_cancel]
  have hp : footprint K.b K.δ x r ≤ 2*K.b+K.δ := by
    rcases h with h|h
    · apply le_trans ((K.foot_mono h).monotone he.le)
      rw [footprint,addLength,slope_full K.bp le_rfl,mul_one]
      linarith [(offset_bounds (δ := K.δ) h).1]
    rw [K.foot_of_nonpos x h]
    linarith [K.bp,K.dp]
  have hy : second K.b K.δ x r ≤ 2*K.b := by
    have hz : second K.b K.δ x r ≤ r - offset K.δ x := by
      unfold second addLength
      linarith [mul_nonneg (sub_nonneg.mpr (K.off_le hx))
        (show 0 ≤ slope K.b (-r) from Real.smoothTransition.nonneg _)]
    rcases le_total 0 x with hu|hu
    · linarith [(offset_bounds (δ := K.δ) hu).1]
    rw [offset_zero K.dp (by linarith [K.dp] : x ≤ K.δ/3)] at hz
    linarith
  exact iff_of_true (by linarith [K.hl,K.hb,K.bp]) (by linarith [K.hl,K.hb,K.bp])

lemma physical_iff (hx : x ≤ K.δ) (h : 0 ≤ x ∨ r ≤ 0) :
    K.Physical (footprint K.b K.δ x r,depth K.δ x) ↔ K.Model (second K.b K.δ x r,x) := by
  have h₁ : -1 ≤ depth K.δ x ↔ -1 ≤ x := by
    simpa only [K.depth_neg] using (K.depth_mono.le_iff_le (a := -1) (b := x))
  have h₂ : depth K.δ x ≤ 1 := K.depth_top ▸ K.depth_mono.monotone hx
  have h₃ : 0 ≤ depth K.δ x ∨ footprint K.b K.δ x r ≤ 0 := by
    rcases h with h|h
    · exact Or.inl (K.depth_zero ▸ K.depth_mono.monotone h)
    · exact Or.inr ((K.foot_of_nonpos x h).trans_le h)
  have h₄ : 0 ≤ x ∨ second K.b K.δ x r ≤ 0 := by
    rcases le_total 0 x with ht|ht
    · exact Or.inl ht
    rcases h with h|h
    · exact Or.inl h
    · exact Or.inr (((K.second_mono hx).monotone h).trans_eq (K.second_zero ht))
  simp only [Physical,Model,h₁,h₂,h₃,h₄,hx,K.lower_iff hx h,K.upper_iff hx h]

lemma physical_rep {z : Plane} (hz : K.Physical z) :
    ∃ x r, x ≤ K.δ ∧ (0 ≤ x ∨ r ≤ 0) ∧ z = (footprint K.b K.δ x r,depth K.δ x) := by
  let x := K.X z.2
  have he : depth K.δ x = z.2 := K.depth_X _
  have hx : x ≤ K.δ := K.depth_mono.le_iff_le.mp (he.trans_le (hz.2.1.trans_eq K.depth_top.symm))
  rcases hz.2.2.2.2 with ht|ht
  · have hp : 0 ≤ x := K.depth_mono.le_iff_le.mp (by rw [he,K.depth_zero]; exact ht)
    obtain ⟨r,hr⟩ := length_surj K.b (sub_nonneg.mpr (offset_bounds (δ := K.δ) hp).2) z.1
    exact ⟨x,r,hx,.inl hp,Prod.ext hr.symm he.symm⟩
  exact ⟨x,z.1,hx,.inr ht,Prod.ext (K.foot_of_nonpos x ht).symm he.symm⟩

lemma model_rep {z : Plane} (hz : K.Model z) :
    ∃ x r, x ≤ K.δ ∧ (0 ≤ x ∨ r ≤ 0) ∧ z = (second K.b K.δ x r,x) := by
  obtain ⟨r,hr⟩ := K.second_surj hz.2.1 z.1
  refine ⟨z.2,r,hz.2.1,?_,Prod.ext hr.symm rfl⟩
  by_cases hp : 0 ≤ z.2
  · exact .inl hp
  right
  apply (K.second_mono hz.2.1).le_iff_le.mp
  rw [hr,K.second_zero (le_of_not_ge hp)]
  exact hz.2.2.2.2.resolve_left hp

lemma contract_param (h : 0 ≤ x ∨ r ≤ 0) :
    K.contract (footprint K.b K.δ x r,depth K.δ x) = (second K.b K.δ x r,x) := by
  simp only [contract,K.X_depth,K.Y_foot h]

lemma expand_param (hx : x ≤ K.δ) (r : ℝ) :
    K.expand (second K.b K.δ x r,x) = (footprint K.b K.δ x r,depth K.δ x) := by
  simp only [expand,K.S_second hx]

lemma contract_spec {z : Plane} (hz : K.Physical z) :
    K.Model (K.contract z) ∧ K.expand (K.contract z) = z := by
  obtain ⟨x,r,hx,h,rfl⟩ := K.physical_rep hz
  rw [K.contract_param h,K.expand_param hx]
  exact ⟨(K.physical_iff hx h).mp hz,rfl⟩

lemma expand_spec {z : Plane} (hz : K.Model z) :
    K.Physical (K.expand z) ∧ K.contract (K.expand z) = z := by
  obtain ⟨x,r,hx,h,rfl⟩ := K.model_rep hz
  rw [K.expand_param hx,K.contract_param h]
  exact ⟨(K.physical_iff hx h).mpr hz,rfl⟩

lemma X_smooth : ContDiff ℝ ∞ K.X := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have h := (undo_near (div_pos K.dp (by norm_num : (0:ℝ)<3))
    (z := (1-K.δ,t)) (.inl (sub_nonneg.mpr K.ds.le))).self_of_nhds
  exact h.comp t (f := fun s : ℝ => (1-K.δ,s)) (contDiffAt_const.prodMk contDiffAt_id)

lemma off_smooth : ContDiff ℝ ∞ (offset K.δ) := by unfold offset slope; fun_prop

lemma contract_near {z : Plane} (hz : K.Physical z) :
    ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ K.contract w := by
  let p := fun v : Plane => (K.X v.2-offset K.δ (K.X v.2),v.1)
  have hx := K.X_smooth.comp (contDiff_snd (E := ℝ))
  have hp : ContDiff ℝ ∞ p :=
    (hx.sub (K.off_smooth.comp hx)).prodMk contDiff_fst
  have hc : 0 ≤ (p z).1 ∨ (p z).2 < K.b := by
    rcases hz.2.2.2.2 with h|h
    · have hu : 0 ≤ K.X z.2 := K.depth_mono.le_iff_le.mp (by rw [K.depth_zero,K.depth_X]; exact h)
      exact Or.inl (sub_nonneg.mpr (offset_bounds hu).2)
    exact Or.inr (h.trans_lt K.bp)
  filter_upwards [hp.continuous.continuousAt.eventually (undo_near K.bp hc)] with w hw
  have hi : ContDiffAt ℝ ∞ (fun v => undo K.b (p v).1 (p v).2) w :=
    (show ContDiffAt ℝ ∞ (fun v : Plane => undo K.b v.1 v.2) (p w) from hw).comp w hp.contDiffAt
  have ho := (K.off_smooth.comp hx).contDiffAt (x := w)
  exact ((((length_smooth K.b).contDiffAt.comp w
    ((contDiffAt_const.sub ho).prodMk hi.neg)).neg.sub ho).prodMk hx.contDiffAt)

lemma expand_near {z : Plane} (hz : K.Model z) :
    ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ K.expand w := by
  let p := fun v : Plane => (K.δ-offset K.δ v.2,-(v.1+offset K.δ v.2))
  have ho := K.off_smooth.comp (contDiff_snd (E := ℝ))
  have hp : ContDiff ℝ ∞ p :=
    (contDiff_const.sub ho).prodMk (contDiff_fst.add ho).neg
  have hc : 0 ≤ (p z).1 := sub_nonneg.mpr (K.off_le hz.2.1)
  filter_upwards [hp.continuous.continuousAt.eventually (undo_near K.bp (.inl hc))] with w hw
  have hi : ContDiffAt ℝ ∞ (fun v => undo K.b (p v).1 (p v).2) w :=
    (show ContDiffAt ℝ ∞ (fun v : Plane => undo K.b v.1 v.2) (p w) from hw).comp w hp.contDiffAt
  have hd : ContDiff ℝ ∞ (depth K.δ) := by unfold depth addLength slope; fun_prop
  exact ((length_smooth K.b).contDiffAt.comp w
    ((contDiffAt_snd.sub ho.contDiffAt).prodMk hi.neg)).prodMk
      (hd.comp contDiff_snd).contDiffAt

abbrev Patch := {z : Upper // Raw K.δ K.L (K.e z)}
abbrev Strip := {z : Plane // K.Physical z}

def wide (z : K.Strip) : Wide := ⟨K.contract z.val,(K.contract_spec z.property).1.2.2.2.2⟩

def normal (z : K.Strip) : K.Patch :=
  ⟨K.e.symm (K.wide z),by
    rw [K.e.apply_symm_apply]
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := (K.contract_spec z.property).1
    exact ⟨h₁,h₃,h₂,h₄⟩⟩

lemma normal_eq (z : K.Strip) : (K.e (K.normal z).val).val = K.contract z.val :=
  congrArg Subtype.val (K.e.apply_symm_apply (K.wide z))

lemma patch_model (z : K.Patch) : K.Model (K.e z.val).val :=
  ⟨z.property.1,z.property.2.2.1,z.property.2.1,z.property.2.2.2,(K.e z.val).property⟩

def actual (z : K.Patch) : K.Strip :=
  ⟨K.expand (K.e z.val).val,(K.expand_spec (K.patch_model z)).1⟩

lemma actual_normal (z : K.Strip) : K.actual (K.normal z) = z := by
  apply Subtype.ext
  change K.expand (K.e (K.normal z).val).val = _
  rw [K.normal_eq,(K.contract_spec z.property).2]

lemma normal_actual (z : K.Patch) : K.normal (K.actual z) = z := by
  apply Subtype.ext
  apply K.e.injective
  apply Subtype.ext
  rw [K.normal_eq]
  exact (K.expand_spec (K.patch_model z)).2

def coordinates : K.Strip ≃ₜ K.Patch where
  toFun := K.normal
  invFun := K.actual
  left_inv := K.actual_normal
  right_inv := K.normal_actual
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    exact K.e.symm.continuous.continuousAt.comp (f := K.wide)
      (IsInducing.subtypeVal.continuousAt_iff.mpr
        ((K.contract_near z.property).self_of_nhds.continuousAt.comp continuous_subtype_val.continuousAt))
  continuous_invFun := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    exact (K.expand_near (K.patch_model z)).self_of_nhds.continuousAt.comp (f := fun z : K.Patch => (K.e z.val).val)
      (continuous_subtype_val.comp (K.e.continuous.comp continuous_subtype_val)).continuousAt

def reflect : K.Strip ≃ₜ K.Strip :=
  K.coordinates.trans ((turnSlice K.ha K.hd K.dl K.ds K.turns).trans K.coordinates.symm)

lemma reflect_twice : Function.Involutive K.reflect := by
  intro z
  simp only [reflect,Homeomorph.trans_apply,Homeomorph.apply_symm_apply,
    turn_involutive K.ha K.hd K.dl K.ds K.turns _,Homeomorph.symm_apply_apply]

lemma reflect_normal (z : K.Strip) :
    K.normal (K.reflect z) = turnSlice K.ha K.hd K.dl K.ds K.turns (K.normal z) :=
  K.normal_actual _

variable {d : ℕ} {s : Set (Euclidean d)} {i : s}
def test (g : s → K.Strip) (i : s) := Atlas.Plot (fun y => (K.normal (g y)).val.val) i

lemma reflect_test (g : s → K.Strip) :
    K.test (K.reflect ∘ g) i ↔ K.test g i := by
  simp only [test,Function.comp_apply,K.reflect_normal]
  exact (turn_plot K.ha K.hd K.dl K.ds K.turns (K.normal ∘ g)).symm

lemma contract_small {z : Plane} (hs : |z.1| ≤ K.b) (ht : z.2 ≤ K.δ/3) :
    K.contract z = z := by
  have hx : K.X z.2 = z.2 := if_pos ht
  have hy := (at_wall K.dp K.bp ht hs).2
  simp only [contract,Y,hx,undo,if_pos ((le_abs_self _).trans hs),hy]

lemma contract_zero : K.contract 0 = 0 := K.contract_small (by simpa using K.bp.le)
  (by change 0 ≤ K.δ/3; linarith [K.dp])

lemma test_regular (g : s → K.Strip) (hn : (g i).val ≠ 0) :
    K.test g i ↔ Atlas.Plot (fun y => (g y).val) i := by
  have h0 : (K.normal (g i)).val.val ≠ 0 := by
    intro h
    have he := (turns_zero K.turns _).mpr h
    rw [K.normal_eq] at he
    apply hn
    calc
      _ = K.expand (K.contract (g i).val) := (K.contract_spec (g i).property).2.symm
      _ = K.expand (K.contract 0) := by rw [he,K.contract_zero]
      _ = 0 := (K.contract_spec (z := 0) ⟨by norm_num,by norm_num,by norm_num,
        K.dp.trans K.dl,Or.inl le_rfl⟩).2
  have h := turns_regular (x := i) (u := fun y => (K.normal (g y)).val)
    K.turns K.smooth K.back h0
  simp only [K.normal_eq] at h
  refine h.trans ⟨fun hp => ?_,fun hp => ?_⟩
  · exact Rounding.plot_comp_near hp (K.expand_near (K.contract_spec (g i).property).1)
      (Eventually.of_forall fun y => (K.contract_spec (g y).property).2)
  · exact Rounding.plot_comp_near hp (K.contract_near (g i).property) EventuallyEq.rfl

lemma contract_bottom {z : Plane} (hz : z.2 = 1) :
    K.contract z = (z.1-K.δ,K.δ) := by
  have he := K.contract_param (x := K.δ) (r := z.1) (Or.inl K.dp.le)
  rw [(at_bottom K.dp K.b z.1).1,(at_bottom K.dp K.b z.1).2,K.depth_top] at he
  exact (congrArg K.contract (show z = (z.1,1) from Prod.ext rfl hz)).trans he

lemma reflect_bottom (z : K.Strip) (hz : z.val.2 = 1) :
    (K.reflect z).val = LevelCharts.bend z.val.1 := by
  have h := turn_bottom K.ha K.hd K.dl K.ds K.turns (K.normal z) z.val.1
    ((K.normal_eq z).trans (K.contract_bottom hz))
  rw [← K.reflect_normal] at h
  have he : K.contract (K.reflect z).val = LevelCharts.bend z.val.1 := by
    rw [← K.normal_eq]
    rcases le_total 0 z.val.1 with hv|hv
    · rw [K.turns _ _ hv ⟨le_rfl,Real.pi_pos.le⟩ _ (h.trans
        (show (z.val.1,0) = ray z.val.1 0 by simp [ray]))]
      simp [ray,LevelCharts.bend,max_eq_left hv,min_eq_right hv]
    · rw [K.turns _ _ (neg_nonneg.mpr hv) ⟨Real.pi_pos.le,le_rfl⟩ _ (h.trans
        (show (z.val.1,0) = ray (-z.val.1) Real.pi by simp [ray])),
        LevelCharts.ray_end]
      simp [LevelCharts.bend,max_eq_right hv,min_eq_left hv]
  rw [← (K.contract_spec (K.reflect z).property).2,he]
  rcases le_total 0 z.val.1 with hv|hv
  · have hy : second K.b K.δ 0 z.val.1 = z.val.1 := by
      simp [second,offset_zero K.dp (show 0 ≤ K.δ/3 by linarith [K.dp]),addLength,
        slope_flat K.bp (show -z.val.1 ≤ K.b by linarith [K.bp])]
    have hu := K.expand_param K.dp.le z.val.1
    rw [hy,K.depth_zero] at hu
    simpa [LevelCharts.bend,max_eq_left hv,min_eq_right hv,footprint,addLength,
      offset_zero K.dp (show 0 ≤ K.δ/3 by linarith [K.dp])] using hu
  · have hu := K.expand_param (hv.trans K.dp.le) 0
    rw [K.second_zero hv,K.foot_zero,depth_small K.dp (hv.trans (by linarith [K.dp]))] at hu
    simpa [LevelCharts.bend,max_eq_right hv,min_eq_left hv] using hu

lemma reflect_bend (z : K.Strip) {v : ℝ} (hz : z.val = LevelCharts.bend v) :
    (K.reflect z).val = (v,1) := by
  have hp := z.property
  rw [hz] at hp
  have hv : -1 ≤ v ∧ v < K.L := by
    rcases le_total 0 v with h|h
    · exact ⟨by linarith,by simpa [LevelCharts.bend,max_eq_left h] using hp.2.2.2.1⟩
    · exact ⟨by simpa [LevelCharts.bend,min_eq_left h] using hp.1,by linarith [K.dp,K.dl]⟩
  let w : K.Strip := ⟨(v,1),by exact ⟨by norm_num,le_rfl,hv.1,hv.2,Or.inl zero_le_one⟩⟩
  have he : K.reflect w = z := Subtype.ext ((K.reflect_bottom w rfl).trans hz.symm)
  rw [← he,K.reflect_twice]

lemma compare_far (z w : K.Strip) {x y X Y : ℝ}
    (hz : K.contract z.val = (y,x)) (hw : K.contract w.val = (Y,X))
    (hf : 2*K.a ≤ |y| ∨ 2*K.a ≤ |x|) (hg : 2*K.a ≤ |Y| ∨ 2*K.a ≤ |X|)
    (hr : flip K.δ (profile K.a) (diagonal x y) = diagonal X Y) :
    K.reflect z = w := by
  apply K.coordinates.injective
  change K.normal (K.reflect z) = K.normal w
  rw [K.reflect_normal]
  apply turn_between
  · rw [K.normal_eq,hz]; exact hf
  · rw [K.normal_eq,hw]; exact hg
  · rw [K.normal_eq,K.normal_eq,hz,hw]; exact hr

lemma contract_outer {s t : ℝ} (hs : 4*K.b ≤ s) (ht : t ∈ Icc (0:ℝ) 1) :
    K.contract (s,t) = (s-K.X t,K.X t) := by
  let x := K.X t
  have hx : 0 ≤ x := K.depth_mono.le_iff_le.mp (by
    rw [K.depth_zero,show depth K.δ x = t from K.depth_X _]; exact ht.1)
  have hδ : x ≤ K.δ := K.depth_mono.le_iff_le.mp (by
    rw [K.depth_top,show depth K.δ x = t from K.depth_X _]; exact ht.2)
  let r := s-(x-offset K.δ x)
  have hr : 2*K.b ≤ r := by
    unfold r
    linarith [K.bp,K.hb,(offset_bounds (δ := K.δ) hx).1]
  have he : footprint K.b K.δ x r = s := by
    rw [footprint,addLength,slope_full K.bp hr,mul_one]
    exact sub_add_cancel _ _
  have h := K.contract_param (x := x) (r := r) (Or.inl hx)
  rw [at_exterior K.bp hr,he,show depth K.δ x = t from K.depth_X _] at h
  exact h

lemma reflect_outer (z : K.Strip) (hs : 4*K.b ≤ z.val.1) :
    (K.reflect z).val = (z.val.1,1-z.val.2) := by
  have hz := z.property
  have ht : z.val.2 ∈ Icc (0:ℝ) 1 :=
    ⟨hz.2.2.2.2.resolve_right (by linarith [K.bp]),hz.2.1⟩
  have ht' : 1-z.val.2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  let w : K.Strip := ⟨(z.val.1,1-z.val.2),⟨by dsimp; linarith [ht.2],ht'.2,hz.2.2.1,
    hz.2.2.2.1,.inl ht'.1⟩⟩
  have hX : K.X (1-z.val.2) = K.δ-K.X z.val.2 := K.depth_mono.injective
    (by rw [K.depth_X,depth_symm K.dp,K.depth_X])
  have hfar (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : 2*K.a ≤ |z.val.1-K.X t| := by
    have he : K.X t ≤ K.δ := K.depth_mono.le_iff_le.mp (by rw [K.depth_top,K.depth_X]; exact h.2)
    exact le_trans (by linarith [K.hd,K.hb,K.bp,K.ha]) (le_abs_self _)
  have hg : profile K.a z.val.1 = z.val.1 := by
    rw [profile,abs_of_nonneg (by linarith [K.bp]),slope_full K.ha
      (by linarith [K.hd,K.hb,K.bp,K.ha]),one_mul]
  have he : K.reflect z = w := K.compare_far z w (K.contract_outer hs ht)
    (K.contract_outer hs ht') (.inl (hfar _ ht)) (.inl (hfar _ ht'))
    (by rw [hX]; exact outer hg _)
  exact congrArg Subtype.val he

def axis (s : ℝ) := depth K.δ (second K.b K.δ 0 s + K.δ)

lemma axis_mono : StrictMono K.axis := fun _ _ h =>
  K.depth_mono (add_lt_add_left ((K.second_mono K.dp.le) h) K.δ)

lemma axis_bounds {s : ℝ} (hs : s ∈ Icc (-1:ℝ) 0) : K.axis s ∈ Icc (-1:ℝ) 1 := by
  have h₁ : K.axis (-1) = -1 := by
    rw [axis,(at_center K.bp (show (-1:ℝ) ≤ -(2*K.b) by linarith [K.bs])).2,
      sub_add_cancel,K.depth_neg]
  have h₂ : K.axis 0 = 1 := by rw [axis,K.second_zero le_rfl,zero_add,K.depth_top]
  exact ⟨h₁ ▸ K.axis_mono.monotone hs.1,h₂ ▸ K.axis_mono.monotone hs.2⟩

lemma reflect_axis (z : K.Strip) (hh : z.val.2 ≤ -(2*K.b)) :
    (K.reflect z).val = (z.val.2,K.axis z.val.1) := by
  have hz := z.property
  have hn : z.val.2 < 0 := by linarith [K.bp]
  have hs : z.val.1 ≤ 0 := hz.2.2.2.2.resolve_left hn.not_ge
  have hA := K.axis_bounds ⟨hz.2.2.1,hs⟩
  let w : K.Strip := ⟨(z.val.2,K.axis z.val.1),⟨hA.1,hA.2,hz.1,
    hn.trans (K.dp.trans K.dl),.inr hn.le⟩⟩
  let y := second K.b K.δ 0 z.val.1
  have hy : y ≤ 0 := ((K.second_mono K.dp.le).monotone hs).trans_eq (K.second_zero le_rfl)
  have h₁ : K.contract z.val = (y,z.val.2) := by
    have he := K.contract_param (x := z.val.2) (r := z.val.1) (.inr hs)
    rw [K.foot_of_nonpos _ hs,depth_small K.dp (by linarith [K.dp] : z.val.2 ≤ K.δ/3)] at he
    simpa only [y,second,offset_zero K.dp (by linarith [K.dp] : z.val.2 ≤ K.δ/3),
      offset_zero K.dp (by linarith [K.dp] : 0 ≤ K.δ/3)] using he
  have h₂ : K.contract w.val = (z.val.2-K.δ,y+K.δ) := by
    have he := K.contract_param (x := y+K.δ) (r := z.val.2) (.inr hn.le)
    rw [(at_center K.bp hh).1,(at_center K.bp hh).2] at he
    exact he
  have hg : profile K.a (z.val.2+y) = -(z.val.2+y) := by
    rw [profile,abs_of_nonpos (by linarith),slope_full K.ha
      (by linarith [K.hd,K.hb,K.ha]),one_mul]
  have e : K.reflect z = w := K.compare_far z w h₁ h₂
    (.inr (by linarith [K.hd,K.hb,K.ha,neg_le_abs z.val.2]))
    (.inl (by linarith [K.hd,K.hb,K.ha,neg_le_abs (z.val.2-K.δ)])) (deep hg)
  exact congrArg Subtype.val e

lemma axis_onto (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
    ∃ s ∈ Icc (-1:ℝ) 0, K.axis s = t := by
  have he : Continuous K.axis := by unfold axis depth second offset addLength slope; fun_prop
  have h₁ : K.axis (-1) = -1 := by
    rw [axis,(at_center K.bp (show (-1:ℝ) ≤ -(2*K.b) by linarith [K.bs])).2,
      sub_add_cancel,K.depth_neg]
  have h₂ : K.axis 0 = 1 := by rw [axis,K.second_zero le_rfl,zero_add,K.depth_top]
  exact intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 0) he.continuousOn
    (show t ∈ Icc (K.axis (-1)) (K.axis 0) by rwa [h₁,h₂])

lemma reflect_axis' (z : K.Strip) (hs : z.val.1 ≤ -(2*K.b)) :
    (K.reflect z).val = (Function.invFun K.axis z.val.2,z.val.1) := by
  obtain ⟨s,hs',he⟩ := K.axis_onto z.val.2 ⟨z.property.1,z.property.2.1⟩
  let w : K.Strip := ⟨(s,z.val.1),z.property.2.2.1,by dsimp; linarith [K.bp],
    hs'.1,hs'.2.trans_lt (K.dp.trans K.dl),.inr hs'.2⟩
  have hw : K.reflect w = z := Subtype.ext ((K.reflect_axis w hs).trans (Prod.ext rfl he))
  have e := congrArg K.reflect hw
  rw [K.reflect_twice] at e
  rw [← e,← he,Function.leftInverse_invFun K.axis_mono.injective s]

lemma axis_low {s : ℝ} (hs : s ≤ -(2*K.b)) : K.axis s = s := by
  rw [axis,(at_center K.bp hs).2,sub_add_cancel,depth_small K.dp (by linarith [K.bp,K.dp])]

lemma axis_smooth : ContDiff ℝ ∞ K.axis := by
  unfold axis depth second offset addLength slope
  fun_prop

lemma axis_inverse (t : ℝ) :
    Function.invFun K.axis t = -undo K.b K.δ (-(K.X t-K.δ)) := by
  let s := -undo K.b K.δ (-(K.X t-K.δ))
  have he : K.axis s = t := by
    unfold axis second s
    rw [offset_zero K.dp (by linarith [K.dp]),sub_zero,sub_zero,neg_neg,add_undo K.bp K.dp.le,
      neg_neg,sub_add_cancel,K.depth_X]
  exact (congrArg (Function.invFun K.axis) he.symm).trans
    (Function.leftInverse_invFun K.axis_mono.injective s)

lemma axis_inverse_smooth : ContDiff ℝ ∞ (Function.invFun K.axis) := by
  rw [funext K.axis_inverse,contDiff_iff_contDiffAt]
  intro t
  let g := fun u => (K.δ,-(K.X u-K.δ))
  have hg : ContDiff ℝ ∞ g := contDiff_const.prodMk (K.X_smooth.sub contDiff_const).neg
  have h := (undo_near K.bp (z := g t) (.inl K.dp.le)).self_of_nhds
  exact (h.comp t (f := g) hg.contDiffAt).neg

lemma reflect_first (z : K.Strip) (hz : z.val.2 = -1) :
    (K.reflect z).val.1 = -1 := by
  rw [K.reflect_axis z (by linarith [K.bs])]
  exact hz

lemma reflect_second (z : K.Strip) (hz : z.val.1 = -1) :
    (K.reflect z).val.2 = -1 := by
  rw [K.reflect_axis' z (by linarith [K.bs])]
  exact hz

end Scale
end IndexGeometry.TOP08.Surgery.Reverse.Slice

namespace IndexGeometry.TOP08.Surgery.Reverse
open Geometry Slice IndexGeometry.TOP08.Rounding
set_option maxHeartbeats 800000
variable {M : Space} {p q : ℕ} {A : Datum M p q} {G : Germs A} {K : Scale}

/-- The first sphere direction is forgotten precisely at h = -1,
and the second at s = -1. -/
def SameAngles (v : Plane) (z w : RingFace p q) : Prop :=
  (v.2 = -1 ∨ z.1 = w.1) ∧ (v.1 = -1 ∨ z.2 = w.2)

lemma SameAngles.swap {v : K.Strip} {z w : RingFace p q} (h : SameAngles v.val z w) :
    SameAngles (K.reflect v).val z.swap w.swap :=
  ⟨h.2.imp_left (K.reflect_second v),h.1.imp_left (K.reflect_first v)⟩

def Radius (s : ℝ) (u : S q) (y : D q) := y.val = (1+s) • u.val

lemma Radius.norm {s : ℝ} {u : S q} {y : D q} (h : Radius s u y) (hs : -1 ≤ s) :
    ‖y.val‖ = 1+s := by
  rw [h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith),
    mem_sphere_zero_iff_norm.mp u.property,mul_one]

lemma Radius.unique {s t : ℝ} {u v : S q} {y : D q} (h : Radius s u y) (h' : Radius t v y)
    (hs : -1 ≤ s) (ht : -1 ≤ t) : s = t ∧ (s = -1 ∨ u = v) := by
  have he : s = t := add_left_cancel ((h.norm hs).symm.trans (h'.norm ht))
  subst t
  rcases hs.eq_or_lt with e|e
  · exact ⟨rfl,.inl e.symm⟩
  exact ⟨rfl,.inr (scaled_inj e e (h.symm.trans h')).2⟩

lemma Radius.changeDir {s : ℝ} {u v : S q} {y : D q} (h : Radius s u y)
    (he : s = -1 ∨ u = v) : Radius s v y := by
  rcases he with rfl|rfl
  · simpa [Radius] using h
  exact h

lemma radius_exists {s : ℝ} (u : S q) (hs : s ∈ Icc (-1:ℝ) 0) : ∃ y, Radius s u y := by
  refine ⟨⟨(1+s) • u.val,?_⟩,rfl⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [hs.1]),
    mem_sphere_zero_iff_norm.mp u.property,mul_one]
  linarith [hs.2]

lemma radius_repr (y : D q) : ∃ u : S q, Radius (‖y.val‖-1) u y := by
  by_cases hy : y.val = 0
  · obtain ⟨u⟩ : Nonempty (S q) := by
      exact (NormedSpace.sphere_nonempty (x := (0 : V (q+1))) (r := 1) |>.mpr zero_le_one).coe_sort
    exact ⟨u,by simp [Radius,hy]⟩
  have hn := norm_pos_iff.mpr hy
  exact ⟨⟨‖y.val‖⁻¹ • y.val,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne'])⟩,
    by simp [Radius,smul_inv_smul₀ hn.ne']⟩

def BaseAt (G : Germs A) (z : RingFace p q) (s : ℝ) (m : M) : Prop :=
  (∃ y, Radius s z.2 y ∧ m = A.a (z.1,y)) ∨
  ∃ v : Ioo (-G.width) G.width, v.val = s ∧ 0 < s ∧ m = G.radial (z,v)

def Rep (G : Germs A) (z : RingFace p q) (v : K.Strip) (b : Trace A) : Prop :=
  (∃ (m : M) (t : unitInterval), BaseAt G z v.val.1 m ∧ t.val = 1-v.val.2 ∧ b = cylinder A (m,t)) ∨
  ∃ h : D p × D q, Radius v.val.2 z.1 h.1 ∧ Radius v.val.1 z.2 h.2 ∧ b = block A h

variable {z w : RingFace p q} {v u : K.Strip} {b : Trace A}

lemma Rep.changeDir (h : Rep G z v b) (e : SameAngles v.val z w) : Rep G w v b := by
  rcases h with ⟨m,t,h,ht,eq⟩|⟨l,h₁,h₂,eq⟩
  · have he := e.1.resolve_left (by linarith [t.property.2])
    refine .inl ⟨m,t,?_,ht,eq⟩
    rcases h with ⟨y,hy,ey⟩|⟨r,hr,hp,er⟩
    · exact .inl ⟨y,hy.changeDir e.2,by rw [← he,ey]⟩
    · have hw : z = w := Prod.ext he (e.2.resolve_left (by linarith))
      exact .inr ⟨r,hr,hp,hw ▸ er⟩
  exact .inr ⟨l,h₁.changeDir e.1,h₂.changeDir e.2,eq⟩

lemma rep_exists (h : K.L < G.width) (z : RingFace p q) (v : K.Strip) :
    ∃ b, Rep G z v b := by
  obtain ⟨hl,hu,hs,ht,hc⟩ := v.property
  rcases le_or_gt 0 v.val.2 with hx|hx
  · let t : unitInterval := ⟨1-v.val.2,by constructor <;> linarith⟩
    rcases le_or_gt v.val.1 0 with hy|hy
    · obtain ⟨y,he⟩ := radius_exists z.2 ⟨hs,hy⟩
      exact ⟨_,.inl ⟨_,t,.inl ⟨y,he,rfl⟩,rfl,rfl⟩⟩
    let r : Ioo (-G.width) G.width := ⟨v.val.1,by constructor <;> linarith [G.small.1]⟩
    exact ⟨_,.inl ⟨_,t,.inr ⟨r,rfl,hy,rfl⟩,rfl,rfl⟩⟩
  obtain ⟨x,he⟩ := radius_exists z.1 ⟨hl,hx.le⟩
  obtain ⟨y,hy⟩ := radius_exists z.2 ⟨hs,hc.resolve_left hx.not_ge⟩
  exact ⟨_,.inr ⟨(x,y),he,hy,rfl⟩⟩

lemma BaseAt.unique {s t : ℝ} {m : M} (hf : OutwardFree G)
    (h : BaseAt G z s m) (k : BaseAt G w t m) (hs : -1 ≤ s) (ht : -1 ≤ t) :
    s = t ∧ z.1 = w.1 ∧ (s = -1 ∨ z.2 = w.2) := by
  rcases h with ⟨y,hy,rfl⟩|⟨r,rfl,hr,rfl⟩ <;>
    rcases k with ⟨x,hx,e⟩|⟨l,rfl,hl,e⟩
  · have he := A.embedding.injective e
    have he' : y = x := congrArg Prod.snd he
    subst x
    obtain ⟨h₁,h₂⟩ := hy.unique hx hs ht
    exact ⟨h₁,(Prod.mk.inj he).1,h₂⟩
  · exact (hf (w,l) hl ⟨_,e⟩).elim
  · exact (hf (z,r) hr ⟨_,e.symm⟩).elim
  · have he := G.patch.1.injective e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨rfl,rfl,.inr rfl⟩

lemma BaseAt.single {s : ℝ} {m n : M} (h : BaseAt G z s m) (k : BaseAt G z s n)
    (hs : -1 ≤ s) : m = n := by
  rcases h with ⟨y,hy,rfl⟩|⟨r,rfl,hr,rfl⟩ <;>
    rcases k with ⟨x,hx,rfl⟩|⟨l,hl,hp,rfl⟩
  · have he : y = x := Subtype.ext (Eq.trans hy (Eq.symm hx))
    rw [he]
  · linarith [hy.norm hs,y.property]
  · linarith [hx.norm hs,x.property]
  · rw [show l = r from Subtype.ext hl]

def OnCylinder (G : Germs A) (z : RingFace p q) (v : K.Strip) (b : Trace A) :=
  ∃ (m : M) (t : unitInterval), BaseAt G z v.val.1 m ∧ t.val = 1-v.val.2 ∧ b = cylinder A (m,t)
def OnBlock (A : Datum M p q) (z : RingFace p q) (v : K.Strip) (b : Trace A) :=
  ∃ h : D p × D q, Radius v.val.2 z.1 h.1 ∧ Radius v.val.1 z.2 h.2 ∧ b = block A h

lemma Rep.split (h : Rep G z v b) :
    OnCylinder G z v b ∨ (v.val.2 < 0 ∧ OnBlock A z v b) := by
  rcases h with h|⟨l,hx,hy,e⟩
  · exact .inl h
  have hh : v.val.2 ≤ 0 := by linarith [hx.norm v.property.1,l.1.property]
  rcases hh.lt_or_eq with ht|ht
  · exact .inr ⟨ht,l,hx,hy,e⟩
  have he : l.1 = edge z.1 := Subtype.ext (by simpa [Radius,ht,edge] using hx)
  exact .inl ⟨_,1,.inl ⟨_,hy,rfl⟩,by simp [ht],e.trans
    ((leg_intersection A _ l).mpr ⟨(z.1,l.2),rfl,Prod.ext he rfl⟩).symm⟩

lemma Rep.single {c : Trace A} (h : Rep G z v b) (k : Rep G z v c) : b = c := by
  rcases h.split with ⟨m,t,hm,ht,rfl⟩|⟨hv,l,hx,hy,rfl⟩ <;>
    rcases k.split with ⟨n,s,hn,hs,rfl⟩|⟨hw,j,hj,hk,rfl⟩
  · rw [hm.single hn v.property.2.2.1,show t = s from Subtype.ext (ht.trans hs.symm)]
  · linarith [t.property.2]
  · linarith [s.property.2]
  · exact congrArg (block A) (Prod.ext (Subtype.ext (Eq.trans hx (Eq.symm hj)))
      (Subtype.ext (Eq.trans hy (Eq.symm hk))))

lemma OnBlock.not_cyl (h : OnBlock A z v b) (hv : v.val.2 < 0)
    (m : M × unitInterval) : cylinder A m ≠ b := by
  obtain ⟨l,h₁,h₂,rfl⟩ := h
  intro e
  obtain ⟨a,_,ha⟩ := (leg_intersection A _ _).mp e
  have he := h₁.norm v.property.1
  rw [ha] at he
  change ‖a.1.val‖ = 1 + v.val.2 at he
  linarith [mem_sphere_zero_iff_norm.mp a.1.property]

lemma Rep.unique (hf : OutwardFree G) (h : Rep G z v b) (k : Rep G w u b) :
    v = u ∧ SameAngles v.val z w := by
  rcases h.split with ⟨m,t,hm,ht,rfl⟩|⟨hv,l⟩ <;>
    rcases k.split with ⟨n,s,hn,hs,e⟩|⟨hw,j⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((trace_legs A).1.injective e)
    obtain ⟨es,he,h'⟩ := hm.unique hf hn v.property.2.2.1 u.property.2.2.1
    exact ⟨Subtype.ext (Prod.ext es (by linarith)),.inr he,h'⟩
  · exact (j.not_cyl hw _ rfl).elim
  · exact (l.not_cyl hv _ e.symm).elim
  · obtain ⟨i,hi,hi',rfl⟩ := l
    obtain ⟨a,ha,ha',e⟩ := j
    replace e := (trace_legs A).2.injective e
    subst a
    obtain ⟨h₁,e₁⟩ := hi.unique ha v.property.1 u.property.1
    obtain ⟨h₂,e₂⟩ := hi'.unique ha' v.property.2.2.1 u.property.2.2.1
    exact ⟨Subtype.ext (Prod.ext h₂ h₁),e₁,e₂⟩

lemma Rep.cylinder {m : M} {t : unitInterval} (h : Rep G z v (cylinder A (m,t))) :
    BaseAt G z v.val.1 m ∧ t.val = 1-v.val.2 := by
  rcases h.split with ⟨n,r,hn,hr,he⟩|⟨hu,hb⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((trace_legs A).1.injective he)
    exact ⟨hn,hr⟩
  exact (hb.not_cyl hu _ rfl).elim

def Far (G : Germs A) (K : Scale) (m : M) : Prop :=
  m ∉ range A.a ∧ ∀ (z : RingFace p q) (s : ℝ), BaseAt G z s m → 4*K.b < s

lemma far_of_not (m : M) (ht : ∀ z s, BaseAt G z s m → -1 ≤ s → s < K.L → False) :
    Far G K m := by
  constructor
  · rintro ⟨⟨u,y⟩,rfl⟩
    obtain ⟨v,hv⟩ := radius_repr y
    exact ht (u,v) _ (.inl ⟨y,hv,rfl⟩) (by linarith [norm_nonneg y.val])
      (by linarith [y.property,K.dp,K.dl])
  · intro z s h
    by_contra! hs
    rcases h with ⟨y,_,hy⟩|⟨r,hr,hp,e⟩
    · subst m
      obtain ⟨v,hv⟩ := radius_repr y
      exact ht (z.1,v) _ (.inl ⟨y,hv,rfl⟩) (by linarith [norm_nonneg y.val])
        (by linarith [y.property,K.dp,K.dl])
    exact ht z s (.inr ⟨r,hr,hp,e⟩) (by linarith) (by linarith [K.hl,K.bp])

lemma cover (G : Germs A) (K : Scale) (b : Trace A) :
    (∃ (z : RingFace p q) (v : K.Strip), Rep G z v b) ∨
      ∃ (m : M) (t : unitInterval), Far G K m ∧ b = cylinder A (m,t) := by
  induction b using Quot.inductionOn with
  | h b =>
    rcases b with ⟨m,t⟩|⟨x,y⟩
    · by_cases h : Far G K m
      · exact .inr ⟨m,t,h,rfl⟩
      left
      by_contra hn
      apply h
      apply far_of_not
      intro z s he hs hl
      let v : K.Strip := ⟨(s,1-t.val),⟨by dsimp; linarith [t.property.2],
        by dsimp; linarith [t.property.1],hs,hl,.inl (sub_nonneg.mpr t.property.2)⟩⟩
      exact hn ⟨z,v,Or.inl ⟨m,t,he,by simp [v],rfl⟩⟩
    · obtain ⟨u,hu⟩ := radius_repr x
      obtain ⟨v,hv⟩ := radius_repr y
      let w : K.Strip := ⟨(‖y.val‖-1,‖x.val‖-1),by
        refine ⟨?_,?_,?_,?_,.inr ?_⟩ <;> dsimp <;>
          linarith [norm_nonneg x.val,norm_nonneg y.val,x.property,y.property,K.dp,K.dl]⟩
      exact .inl ⟨(u,v),w,Or.inr ⟨(x,y),hu,hv,rfl⟩⟩

variable {N : Space} {B : Datum N q p} {J : Germs B}

/-- An identification of the exteriors away from the closed attaching disks,
including the product coordinate on the positive part of the shared ribbon. -/
structure Link (G : Germs A) (J : Germs B) (K : Scale) where
  left : K.L < G.width
  right : K.L < J.width
  free : OutwardFree G
  free' : OutwardFree J
  rel : M → N → Prop
  source : ∀ m, (∃ n, rel m n) ↔ m ∉ range A.a
  target : ∀ n, (∃ m, rel m n) ↔ n ∉ range B.a
  unique : ∀ {m n n'}, rel m n → rel m n' → n = n'
  inj : ∀ {m m' n}, rel m n → rel m' n → m = m'
  radial : ∀ (z : RingFace p q) (s : ℝ) (hs : 0 < s) (hl : s < K.L),
    rel (G.radial (z,⟨s,by constructor <;> linarith [G.small.1,left]⟩))
      (J.radial (z.swap,⟨s,by constructor <;> linarith [J.small.1,right]⟩))

namespace Link
variable (E : Link G J K)

def symm : Link J G K where
  left := E.right
  right := E.left
  free := E.free'
  free' := E.free
  rel n m := E.rel m n
  source := E.target
  target := E.source
  unique := E.inj
  inj := E.unique
  radial z := E.radial z.swap

lemma move {m : M} {n : N} (he : E.rel m n) {s : ℝ} (h : BaseAt G z s m) (hl : s < K.L) :
    BaseAt J z.swap s n := by
  rcases h with ⟨y,_,rfl⟩|⟨r,rfl,hp,rfl⟩
  · exact ((E.source _).mp ⟨_,he⟩ (mem_range_self _)).elim
  exact .inr ⟨_,rfl,hp,E.unique he (E.radial z _ hp hl)⟩

lemma far {m : M} {n : N} (he : E.rel m n) (hf : Far G K m) : Far J K n := by
  refine ⟨(E.target n).mp ⟨_,he⟩,fun z s h => ?_⟩
  by_contra! hl
  exact hl.not_gt (hf.2 _ _ (E.symm.move he h (by linarith [K.hl,K.bp])))

def Related (b : Trace A) (c : Trace B) : Prop :=
  (∃ (z : RingFace p q) (v : K.Strip), Rep G z v b ∧ Rep J z.swap (K.reflect v) c) ∨
  ∃ (m : M) (n : N) (t : unitInterval), Far G K m ∧ E.rel m n ∧
    b = cylinder A (m,t) ∧ c = cylinder B (n,unitInterval.symm t)

lemma reverse {b : Trace A} {c : Trace B} (h : E.Related b c) : E.symm.Related c b := by
  rcases h with ⟨z,v,h,k⟩|⟨m,n,t,h,e,rfl,rfl⟩
  · exact .inl ⟨z.swap,K.reflect v,k,by rw [K.reflect_twice]; exact h⟩
  · exact .inr ⟨n,m,unitInterval.symm t,E.far e h,e,rfl,by rw [unitInterval.symm_symm]⟩

lemma total (b : Trace A) : ∃ c, E.Related b c := by
  rcases cover G K b with ⟨z,v,h⟩|⟨m,t,h,rfl⟩
  · obtain ⟨c,hc⟩ := rep_exists E.right z.swap (K.reflect v)
    exact ⟨c,.inl ⟨z,v,h,hc⟩⟩
  obtain ⟨n,e⟩ := (E.source m).mpr h.1
  exact ⟨_,.inr ⟨m,n,t,h,e,rfl,rfl⟩⟩

lemma overlap {m : M} {n : N} {t : unitInterval} (hf : Far G K m) (he : E.rel m n)
    (h : Rep G z v (cylinder A (m,t))) :
    Rep J z.swap (K.reflect v) (cylinder B (n,unitInterval.symm t)) := by
  obtain ⟨hb,ht⟩ := h.cylinder
  have hr := K.reflect_outer v (hf.2 _ _ hb).le
  refine .inl ⟨n,unitInterval.symm t,?_,?_,rfl⟩
  · rw [hr]; exact E.move he hb v.property.2.2.2.1
  · rw [hr,unitInterval.coe_symm_eq,ht]

lemma single {b : Trace A} {c d : Trace B} (h : E.Related b c) (k : E.Related b d) :
    c = d := by
  rcases h with ⟨z,v,hv,hc⟩|⟨m,n,t,hf,he,rfl,rfl⟩ <;>
    rcases k with ⟨w,u,hu,hd⟩|⟨i,j,s,hg,hi,e,rfl⟩
  · obtain ⟨rfl,h⟩ := hv.unique E.free hu
    exact (hc.changeDir h.swap).single hd
  · subst b
    exact hc.single (E.overlap hg hi hv)
  · exact (E.overlap hf he hu).single hd
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((trace_legs A).1.injective e)
    rw [E.unique he hi]

def turn (b : Trace A) := (E.total b).choose
lemma turn_spec (b : Trace A) : E.Related b (E.turn b) := (E.total b).choose_spec
lemma turn_back (b : Trace A) : E.symm.turn (E.turn b) = b :=
  E.symm.single (E.symm.turn_spec _) (E.reverse (E.turn_spec b))

def equivalence : Trace A ≃ Trace B :=
  ⟨E.turn,E.symm.turn,E.turn_back,E.symm.turn_back⟩

lemma turn_rep (h : Rep G z v b) : Rep J z.swap (K.reflect v) (E.turn b) := by
  obtain ⟨c,hc⟩ := rep_exists E.right z.swap (K.reflect v)
  rw [E.single (E.turn_spec b) (show E.Related b c from .inl ⟨z,v,h,hc⟩)]
  exact hc

lemma turn_far {m : M} {n : N} (hf : Far G K m) (he : E.rel m n) (t : unitInterval) :
    E.turn (cylinder A (m,t)) = cylinder B (n,unitInterval.symm t) :=
  E.single (E.turn_spec _) (.inr ⟨m,n,t,hf,he,rfl,rfl⟩)

end Link

lemma far_open (G : Germs A) (h : K.L < G.width) : IsOpen {m : M | Far G K m} := by
  let T := Icc (0:ℝ) (4*K.b)
  let i : RingFace p q × T → LevelCharts.Band p q G.width := fun z =>
    (z.1,⟨z.2.val,by
      have hl : z.2.val ∈ Icc (0:ℝ) (4*K.b) := z.2.property
      constructor <;> linarith [hl.1,hl.2,G.small.1,K.bp,K.hl]⟩)
  have hi : Continuous i := by unfold i; fun_prop
  have : CompactSpace (D q) := by
    apply isCompact_iff_compactSpace.mp
    simpa only [Metric.closedBall,dist_zero_right] using! isCompact_closedBall (0 : V (q+1)) 1
  have : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  have he : {m : M | Far G K m} = (range A.a ∪ range (G.radial ∘ i))ᶜ := by
    ext m
    constructor
    · rintro ⟨hm,hf⟩ (h|⟨z,rfl⟩)
      · exact hm h
      have hl : z.2.val ∈ Icc (0:ℝ) (4*K.b) := z.2.property
      rcases hl.1.eq_or_lt with hz|hz
      · exact hm ⟨_,(G.agrees (i z) (edge z.1.2) (by simp [i,edge,← hz])).symm⟩
      · exact hl.2.not_gt (hf z.1 z.2.val (.inr ⟨(i z).2,rfl,hz,rfl⟩))
    · intro hm
      refine ⟨fun h => hm (.inl h),?_⟩
      rintro z s (⟨y,_,rfl⟩|⟨v,rfl,hv,rfl⟩)
      · exact (hm (.inl (mem_range_self _))).elim
      by_contra! he
      exact hm (.inr ⟨(z,⟨v.val,hv.le,he⟩),rfl⟩)
  rw [he]
  exact ((isCompact_range A.embedding.continuous).isClosed.union
    (isCompact_range (G.patch.1.continuous.comp hi)).isClosed).isOpen_compl

lemma far_boundary (H : LevelCharts.Facts G) : M.model.boundary M ⊆ {m : M | Far G K m} := by
  intro m hm
  have hn : m ∉ range A.a := fun h =>
    (M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp (A.inside h) hm
  refine ⟨hn,?_⟩
  rintro z s (⟨y,_,e⟩|⟨r,_,_,e⟩)
  · exact (hn ⟨_,e.symm⟩).elim
  subst m
  exact ((M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp (H.inside _) hm).elim

variable (P : Presentation A G) (B' : Datum P.N q p)
  (hb : B'.a = fun z => P.level (insertFace A z.swap))
  (H : LevelCharts.Facts G) (C : Compatible P B')

def Retained (m : M) (n : P.N) : Prop :=
  m ∉ range A.a ∧ outgoingMap A (P.level.symm n) = cylinder A (m,1)

lemma retained_keep (x : ↥(exterior A)) (hx : x.val ∉ range A.a) :
    Retained P x.val (P.level (keep A x)) := ⟨hx,by rw [P.level.symm_apply_apply]; rfl⟩

include hb in
lemma retained_target (n : P.N) : (∃ m, Retained P m n) ↔ n ∉ range B'.a := by
  constructor
  · rintro ⟨m,hm,he⟩ ⟨z,rfl⟩
    rw [hb,P.level.symm_apply_apply] at he
    exact hm (cylinder_meets_block (w := (z.2,edge z.1)) he.symm).1
  · obtain ⟨x,rfl⟩ := P.level.surjective n
    induction x using Quot.inductionOn with
    | h x =>
      rcases x with m|z
      · intro hn
        refine ⟨m.val,retained_keep P m ?_⟩
        rintro ⟨⟨u,y⟩,he⟩
        have hy : ‖y.val‖ = 1 :=
          y.property.eq_of_not_lt fun h => m.property ⟨(u,y),h,he⟩
        let v : S q := ⟨y.val,mem_sphere_zero_iff_norm.mpr hy⟩
        apply hn
        refine ⟨(v,edge u),?_⟩
        rw [hb]
        exact congrArg P.level (show keep A m = insertFace A (edge u,v) from
          Quot.sound ⟨(u,v),congrArg Sum.inl (Subtype.ext he.symm),rfl⟩).symm
      · intro hn
        exact (hn ⟨z.swap,by rw [hb]; rfl⟩).elim

def oldLink (h : K.L < C.width) : Link G (C.germs H hb) K where
  left := h.trans C.band.small
  right := h
  free := H.free
  free' := reversedFree P H C.band B' hb
  rel := Retained P
  source m := by
    refine ⟨fun ⟨_,h⟩ => h.1,fun hn => ?_⟩
    let x : ↥(exterior A) := ⟨m,fun ⟨u,_,e⟩ => hn ⟨u,e⟩⟩
    exact ⟨_,retained_keep P x hn⟩
  target := retained_target P B' hb
  unique := by
    intro m n n' hn hn'
    exact P.level.symm.injective (H.out.injective (hn.2.trans hn'.2.symm))
  inj := by
    intro m m' n hn hn'
    exact (Prod.mk.inj (H.cyl.injective (hn.2.symm.trans hn'.2))).1
  radial := by
    intro z s hs hl
    let v : LevelCharts.Band p q C.width := (z,⟨s,by constructor <;> linarith⟩)
    refine ⟨H.free _ hs,?_⟩
    change outgoingMap A (P.level.symm (P.level (C.band.i v))) = _
    rw [P.level.symm_apply_apply]
    exact LevelCharts.right_eq H C.band v hs

structure SmoothLink (E : Link G J K) : Prop where
  boundary : ∀ {m n}, E.rel m n → (m ∈ M.model.boundary M ↔ n ∈ N.model.boundary N)
  plots : ∀ {d : ℕ} {s : Set (Euclidean d)} (f : s → M) (g : s → N) (x : s),
    (∀ᶠ y in 𝓝 x, E.rel (f y) (g y)) →
    (charts M.presentation s f x ↔ charts N.presentation s g x)

lemma SmoothLink.symm {E : Link G J K} (he : SmoothLink E) : SmoothLink E.symm :=
  ⟨fun h => (he.boundary h).symm,fun f g x h => (he.plots g f x h).symm⟩

lemma oldLink_smooth (h : K.L < C.width) : SmoothLink (oldLink P B' hb H C h) := by
  constructor
  · intro m n hm
    change Retained P m n at hm
    rw [boundaryEq P H.free H.inside,← G.full]
    constructor
    · rintro ⟨x,rfl⟩
      refine ⟨oldPoint G x,mem_range_self _,?_⟩
      apply P.level.symm.injective
      rw [P.level.symm_apply_apply]
      exact H.out.injective hm.2.symm
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      have e := hm.2
      rw [P.level.symm_apply_apply] at e
      exact ⟨x,(Prod.mk.inj (H.cyl.injective (a₁ := (G.side.incl x,1)) e)).1⟩
  · intro d s f g x hg
    change ∀ᶠ y in 𝓝 x, Retained P (f y) (g y) at hg
    have he : (fun y => cylinder A (f y,1)) =ᶠ[𝓝 x] outgoingMap A ∘ P.level.symm ∘ g :=
      hg.mono fun _ h => h.2.symm
    have ht := CollarTransfer.topSlice G H.cyl H.cs s f x hg.self_of_nhds.1
    have hu := P.levelAtlas _ d s (P.level.symm ∘ g) x rfl
    rw [show P.level ∘ P.level.symm ∘ g = g from
      funext fun y => P.level.apply_symm_apply (g y)] at hu
    exact ht.trans ((Iff.intro (LevelCharts.plot_congr he)
      (LevelCharts.plot_congr he.symm)).trans hu)

namespace Link
variable (E : Link G J K)

lemma bottom_foot (u : S p) (y : D q) :
    E.turn (incoming A (A.a (u,y))) = block B (y,edge u) := by
  obtain ⟨v,hv⟩ := radius_repr y
  let w : K.Strip := ⟨(‖y.val‖-1,1),⟨by norm_num,le_rfl,
    by dsimp; linarith [norm_nonneg y.val],by dsimp; linarith [y.property,K.dp,K.dl],
    .inl zero_le_one⟩⟩
  have h : Rep G (u,v) w (incoming A (A.a (u,y))) :=
    .inl ⟨_,0,.inl ⟨y,hv,rfl⟩,by simp [w],rfl⟩
  have e := K.reflect_bottom w rfl
  have hy : ‖y.val‖-1 ≤ 0 := sub_nonpos.mpr y.property
  apply (E.turn_rep h).single
  refine .inr ⟨(y,edge u),?_,?_,rfl⟩
  · simpa only [e,w,LevelCharts.bend,min_eq_left hy,Prod.swap] using hv
  · simp [Radius,e,w,LevelCharts.bend,max_eq_right hy,edge]

lemma bottom_exterior {m : M} {n : N} (h : E.rel m n) :
    E.turn (incoming A m) = cylinder B (n,1) := by
  by_cases hf : Far G K m
  · simpa [incoming] using E.turn_far hf h 0
  have hnot := mt (far_of_not (G := G) (K := K) m) hf
  push Not at hnot
  obtain ⟨z,s,hs,hl,hu,_⟩ := hnot
  have hp : 0 < s := by
    rcases hs with ⟨_,_,e⟩|⟨_,_,he,_⟩
    · exact ((E.source _).mp ⟨_,h⟩ ⟨_,e.symm⟩).elim
    exact he
  let w : K.Strip := ⟨(s,1),⟨by norm_num,le_rfl,hl,hu,.inl zero_le_one⟩⟩
  have hb : Rep G z w (incoming A m) := .inl ⟨m,0,hs,by simp [w],rfl⟩
  have he := K.reflect_bottom w rfl
  apply (E.turn_rep hb).single
  refine .inl ⟨n,1,?_,?_,rfl⟩
  · simpa only [he,w,LevelCharts.bend,max_eq_left hp.le] using E.move h hs hu
  · simp [he,w,LevelCharts.bend,min_eq_right hp.le]

lemma bottom_range :
    range (E.turn ∘ incoming A) = range (outgoingMap B) := by
  apply Subset.antisymm
  · rintro _ ⟨m,rfl⟩
    by_cases h : m ∈ range A.a
    · obtain ⟨⟨u,y⟩,rfl⟩ := h
      exact ⟨insertFace B (y,u),(E.bottom_foot u y).symm⟩
    obtain ⟨n,he⟩ := (E.source m).mpr h
    exact ⟨keep B ⟨n,fun ⟨_,_,e⟩ => (E.target _).mp ⟨_,he⟩ ⟨_,e⟩⟩,(E.bottom_exterior he).symm⟩
  · rintro _ ⟨x,rfl⟩
    induction x using Quot.inductionOn with
    | h x =>
      rcases x with n|⟨y,u⟩
      · by_cases h : n.val ∈ range B.a
        · obtain ⟨⟨v,y⟩,e⟩ := h
          have hy : ‖y.val‖ = 1 := y.property.eq_of_not_lt (fun h => n.property ⟨(v,y),h,e⟩)
          let u : S p := ⟨y.val,mem_sphere_zero_iff_norm.mpr hy⟩
          refine ⟨A.a (u,edge v),(E.bottom_foot u (edge v)).trans ?_⟩
          exact ((leg_intersection B (n.val,1) (edge v,edge u)).mpr
            ⟨(v,y),Prod.ext e.symm rfl,rfl⟩).symm
        obtain ⟨m,hm⟩ := (E.target _).mpr h
        exact ⟨m,E.bottom_exterior hm⟩
      · exact ⟨A.a (u,y),E.bottom_foot u y⟩

lemma top_range : range (E.symm.turn ∘ outgoingMap B) = range (incoming A) := by
  rw [range_comp,← E.bottom_range,← range_comp]
  exact congrArg range (funext fun x => E.turn_back (incoming A x))

end Link

lemma oldLink_bottom (h : K.L < C.width) (x : Outgoing A) :
    (oldLink P B' hb H C h).symm.turn (incoming B' (P.level x)) = outgoingMap A x := by
  let E := oldLink P B' hb H C h
  by_cases hn : P.level x ∈ range B'.a
  · obtain ⟨⟨u,y⟩,e⟩ := hn
    have hx : insertFace A (y,u) = x := P.level.injective (by rw [← e,hb]; rfl)
    rw [← e,← hx]
    exact E.symm.bottom_foot u y
  obtain ⟨m,hm⟩ := (E.target _).mpr hn
  have he : outgoingMap A (P.level.symm (P.level x)) = cylinder A (m,1) :=
    (show Retained P m (P.level x) from hm).2
  rw [P.level.symm_apply_apply] at he
  exact (E.symm.bottom_exterior hm).trans he.symm

section Tests
open Atlas TraceCharts
variable {d : ℕ} {s : Set (Euclidean d)} {i : s}

def vector (u : S p) (r : ℝ) : V (p+1) := (1+r) • u.val

lemma vector_norm (u : S p) {r : ℝ} (hr : -1 ≤ r) : ‖vector u r‖ = 1+r := by
  rw [vector,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith),
    mem_sphere_zero_iff_norm.mp u.property,mul_one]

def RadialTest (u : s → S p) (r : s → ℝ) (i : s) :=
  Plot (fun y => vector (u y) (r y)) i

variable {u : s → S p} {r : s → ℝ}
lemma RadialTest.cont (h : RadialTest u r i) (hl : ∀ y, -1 ≤ r y) : ContinuousAt r i := by
  have hc := (show Plot _ i from h).cont.norm.sub (continuousAt_const (y := (1:ℝ)))
  exact hc.congr (Eventually.of_forall fun y => by
    change ‖vector (u y) (r y)‖ - 1 = r y
    rw [vector_norm _ (hl y)]; ring)

lemma radial_of_plot (hu : Plot (fun y => (u y).val) i) (hr : Plot r i) : RadialTest u r i :=
  (((plot_affine false r).mpr hr).pair hu).comp isOpen_univ trivial
    (H := fun z => z.1 • z.2) (contDiff_fst.smul contDiff_snd).contDiffOn EventuallyEq.rfl

lemma RadialTest.read (h : RadialTest u r i) (hl : ∀ y, -1 ≤ r y) (hx : r i ≠ -1) :
    Plot (fun y => (u y).val) i ∧ Plot r i := by
  have he : ∀ᶠ y in 𝓝 i, 0 < 1+r y := by
    filter_upwards [(h.cont hl).eventually (lt_mem_nhds ((hl i).lt_of_ne hx.symm))]
      with y hy using by linarith
  have hp := (plot_polar u _ he).mp h
  exact ⟨hp.1,(plot_affine false _).mp hp.2⟩

lemma RadialTest.modify (h : RadialTest u r i) (hl : ∀ y, -1 ≤ r y)
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (he : g =ᶠ[𝓝 (-1:ℝ)] id) :
    RadialTest u (g ∘ r) i := by
  by_cases hx : r i = -1
  · apply plot_congr h
    filter_upwards [(h.cont hl).eventually (show ∀ᶠ t in 𝓝 (r i), g t = t by rw [hx]; exact he)]
      with y hy using congrArg (vector (u y)) hy.symm
  obtain ⟨hu,hr⟩ := h.read hl hx
  exact radial_of_plot hu (hr.comp isOpen_univ trivial hg.contDiffOn EventuallyEq.rfl)

def Cartesian (z : s → RingFace p q) (v : s → K.Strip) (i : s) :=
  RadialTest (fun y => (z y).1) (fun y => (v y).val.2) i ∧
  RadialTest (fun y => (z y).2) (fun y => (v y).val.1) i

def Polar (z : s → RingFace p q) (v : s → K.Strip) (i : s) :=
  Plot (fun y => ((z y).1.val,(z y).2.val)) i ∧ K.test v i

def Valid (z : s → RingFace p q) (v : s → K.Strip) (i : s) :=
  Polar z v i ∨ (((v i).val.2 = -1 ∨ (v i).val.1 = -1) ∧ Cartesian z v i)

variable {z : s → RingFace p q} {v : s → K.Strip}

lemma Cartesian.valid (h : Cartesian z v i) (hn : (v i).val ≠ 0) : Valid z v i := by
  by_cases ha : (v i).val.2 = -1 ∨ (v i).val.1 = -1
  · exact .inr ⟨ha,h⟩
  obtain ⟨hp,hq⟩ := not_or.mp ha
  obtain ⟨hu,ht⟩ := h.1.read (fun y => (v y).property.1) hp
  obtain ⟨hw,hs⟩ := h.2.read (fun y => (v y).property.2.2.1) hq
  exact .inl ⟨hu.pair hw,(K.test_regular v hn).mpr (hs.pair ht)⟩

lemma Valid.cart (h : Valid z v i) (hn : (v i).val ≠ 0) : Cartesian z v i := by
  rcases h with ⟨hu,hv⟩|h
  · have e := (plot_pair _).mp ((K.test_regular v hn).mp hv)
    exact ⟨radial_of_plot ((plot_pair _).mp hu).1 e.2,radial_of_plot ((plot_pair _).mp hu).2 e.1⟩
  exact h.2

lemma Valid.reflect (h : Valid z v i) :
    Valid (Prod.swap ∘ z) (K.reflect ∘ v) i := by
  rcases h with ⟨hu,hv⟩|⟨ha,hx,hy⟩
  · obtain ⟨hp,hq⟩ := (plot_pair _).mp hu
    exact .inl ⟨hq.pair hp,(K.reflect_test v).mpr hv⟩
  have hl (y) := (v y).property.1
  have hr (y) := (v y).property.2.2.1
  have hev : K.axis =ᶠ[𝓝 (-1:ℝ)] id :=
    (gt_mem_nhds (show (-1:ℝ) < -(2*K.b) by linarith [K.bs])).mono fun _ h => K.axis_low h.le
  rcases ha with h₁|h₂
  · have ee : ∀ᶠ y in 𝓝 i, (K.reflect (v y)).val = ((v y).val.2,K.axis (v y).val.1) := by
      filter_upwards [(hx.cont hl).eventually (gt_mem_nhds
        (show (v i).val.2 < -(2*K.b) by linarith [K.bs]))] with y h using K.reflect_axis _ h.le
    refine .inr ⟨.inr (K.reflect_first _ h₁),?_,?_⟩
    · apply plot_congr (hy.modify hr K.axis K.axis_smooth hev)
      filter_upwards [ee] with y he using congrArg (vector (z y).2) (congrArg Prod.snd he.symm)
    · apply plot_congr hx
      filter_upwards [ee] with y he using congrArg (vector (z y).1) (congrArg Prod.fst he.symm)
  · have he' : Function.invFun K.axis =ᶠ[𝓝 (-1:ℝ)] id := by
      filter_upwards [hev] with y hy
      exact (congrArg (Function.invFun K.axis) hy.symm).trans
        (Function.leftInverse_invFun K.axis_mono.injective y)
    have ee : ∀ᶠ y in 𝓝 i, (K.reflect (v y)).val =
        (Function.invFun K.axis (v y).val.2,(v y).val.1) := by
      filter_upwards [(hy.cont hr).eventually (gt_mem_nhds
        (show (v i).val.1 < -(2*K.b) by linarith [K.bs]))] with y h using K.reflect_axis' _ h.le
    refine .inr ⟨.inl (K.reflect_second _ h₂),?_,?_⟩
    · apply plot_congr hy
      filter_upwards [ee] with y he using congrArg (vector (z y).2) (congrArg Prod.snd he.symm)
    · apply plot_congr (hx.modify hl _ K.axis_inverse_smooth he')
      filter_upwards [ee] with y he using congrArg (vector (z y).1) (congrArg Prod.fst he.symm)

lemma chooseNear {T : Type} {P : s → T → Prop} (h : ∀ᶠ y in 𝓝 i, ∃ w, P y w) :
    ∃ g : s → T, ∀ᶠ y in 𝓝 i, P y (g y) := by
  classical
  obtain ⟨t,_⟩ := h.self_of_nhds
  refine ⟨fun y => if he : ∃ w, P y w then he.choose else t,?_⟩
  filter_upwards [h] with y hy
  simpa only [dite_eq_left hy] using hy.choose_spec

lemma Rep.wall {z : RingFace p q} {v : K.Strip} {b : Trace A} (h : Rep G z v b)
    {y : D q} (hy : Radius v.val.1 z.2 y) :
    wallPoint A (z.1,y) (-v.val.2) b := by
  rcases h with ⟨m,t,hm,ht,rfl⟩|⟨l,hx,hl,rfl⟩
  · have e := hm.single (show BaseAt G z v.val.1 (A.a (z.1,y)) from .inl ⟨_,hy,rfl⟩)
      v.property.2.2.1
    exact .inl ⟨t,by linarith,by rw [e]⟩
  have he : l.2 = y := Subtype.ext (Eq.trans hl (Eq.symm hy))
  exact .inr ⟨l.1,by simpa [Radius] using hx,congrArg (block A) (Prod.ext rfl he)⟩

lemma BaseAt.radial {z : RingFace p q} {m : M} {u : Ioo (-G.width) G.width} {r : ℝ}
    (h : BaseAt G z r m) (e : u.val = r) : m = G.radial (z,u) := by
  subst r
  rcases h with ⟨y,hy,rfl⟩|⟨l,hl,_,rfl⟩
  · exact (G.agrees (z,u) y hy).symm
  rw [show l = u from Subtype.ext hl]

lemma Rep.corner {z : RingFace p q} {v : K.Strip} {b : Trace A}
    (h : Rep G z v b) (hs : |v.val.1| < G.width) :
    Surgery.corner A G z v.val b := by
  rcases h with ⟨m,t,hm,ht,rfl⟩|h
  · let u : Ioo (-G.width) G.width := ⟨v.val.1,abs_lt.mp hs⟩
    exact .inl ⟨u,t,rfl,ht,by rw [hm.radial (u := u) rfl]⟩
  exact .inr h

variable {f : s → Trace A}

lemma realize_vertex (h : Valid z v i) (hr : ∀ᶠ y in 𝓝 i, Rep G (z y) (v y) (f y))
    (h0 : (v i).val = 0) : mainPlots G s f i := by
  rcases h with ⟨hz,hv⟩|⟨ha,_⟩
  · let u := fun y => (K.normal (v y)).val
    have hu : Plot (fun y => (u y).val) i := hv
    have hu0 : (u i).val = 0 := (turns_zero K.turns _).mp
      ((K.normal_eq _).trans (by rw [h0,K.contract_zero]))
    have cv : ContinuousAt (fun y => (v y).val) i := by
      have h₁ : ContinuousAt u i := IsInducing.subtypeVal.continuousAt_iff.mpr hu.cont
      have h₂ : ContinuousAt (K.normal ∘ v) i :=
        IsInducing.subtypeVal.continuousAt_iff.mpr h₁
      have h₃ : ContinuousAt v i := K.coordinates.isEmbedding.continuousAt_iff.mpr h₂
      exact continuous_subtype_val.continuousAt.comp h₃
    refine .inr (.inr (.inr ((sector_iff K.turns G.small.1).mpr ⟨z,u,hz,hu0,hu,?_⟩)))
    filter_upwards [hr,cv.fst.abs.eventually (gt_mem_nhds
      (show |(v i).val.1| < min G.width K.b by rw [h0]; simpa using lt_min G.small.1 K.bp)),
      cv.snd.eventually (gt_mem_nhds (show (v i).val.2 < K.δ/3 by
        rw [h0]; change (0:ℝ) < K.δ/3; linarith [K.dp]))] with y hy hs ht
    change |(v y).val.1| < min G.width K.b at hs
    change Surgery.corner A G _ (K.e (K.normal (v y)).val).val _
    rw [K.normal_eq,K.contract_small (lt_min_iff.mp hs).2.le (le_of_lt ht)]
    exact hy.corner (lt_min_iff.mp hs).1
  · simp [h0] at ha

lemma realize_block (h : Cartesian z v i) (hr : ∀ᶠ y in 𝓝 i, Rep G (z y) (v y) (f y))
    (hh : (v i).val.2 < 0) : mainPlots G s f i := by
  have hc := h.1.cont (fun y => (v y).property.1)
  have he : ∀ᶠ y in 𝓝 i, OnBlock A (z y) (v y) (f y) := by
    filter_upwards [hr,hc.eventually (gt_mem_nhds hh)] with y hy hneg
    rcases hy with ⟨m,t,_,ht,_⟩|hy
    · change (v y).val.2 < 0 at hneg
      linarith [t.property.2]
    exact hy
  obtain ⟨g,hg⟩ := chooseNear he
  have hx := hg.self_of_nhds.1.norm (v i).property.1
  refine .inr (.inl ⟨g,by linarith,?_,hg.mono fun _ h => h.2.2⟩)
  exact plot_congr ((show Plot _ i from h.1).pair h.2)
    (hg.mono fun y hy => Prod.ext (Eq.symm hy.1) (Eq.symm hy.2.1))

lemma realize_wall (h : Cartesian z v i) (hr : ∀ᶠ y in 𝓝 i, Rep G (z y) (v y) (f y))
    (hh : (v i).val.2 = 0) (hs : (v i).val.1 < 0) : mainPlots G s f i := by
  have hc := h.2.cont (fun y => (v y).property.2.2.1)
  have he : ∀ᶠ y in 𝓝 i, ∃ l, Radius (v y).val.1 (z y).2 l := by
    filter_upwards [hc.eventually (gt_mem_nhds hs)] with y hy
    exact radius_exists _ ⟨(v y).property.2.2.1,le_of_lt hy⟩
  obtain ⟨g,hg⟩ := chooseNear he
  have hu := hg.self_of_nhds.norm (v i).property.2.2.1
  obtain ⟨hz,ht⟩ := h.1.read (fun y => (v y).property.1) (by linarith)
  have hy : Plot (fun y => (g y).val) i := plot_congr h.2 (hg.mono fun _ hy => Eq.symm hy)
  refine .inr (.inr (.inl ⟨fun y => ((z y).1,g y),fun y => -(v y).val.2,?_,neg_eq_zero.mpr hh,
    hz.pair (hy.pair ((plot_neg _).mpr ht)),?_⟩))
  · change ‖(g i).val‖ < 1
    linarith
  filter_upwards [hr,hg] with y hr' hg' using hr'.wall hg'

lemma base_plots (H : LevelCharts.Facts G) {m : s → M}
    (hr : ∀ᶠ y in 𝓝 i, BaseAt G (z y) (v y).val.1 (m y))
    (hw : K.L < G.width) (hz : Plot (fun y => (z y).1.val) i)
    (hs : RadialTest (fun y => (z y).2) (fun y => (v y).val.1) i) :
    charts M.presentation s m i ∧ m i ∈ M.model.interior M := by
  have hi : m i ∈ M.model.interior M := by
    rcases hr.self_of_nhds with ⟨y,_,e⟩|⟨r,_,_,e⟩
    · rw [e]; exact A.inside (mem_range_self _)
    · rw [e]; exact H.inside _
  refine ⟨?_,hi⟩
  have hc := hs.cont (fun y => (v y).property.2.2.1)
  rcases lt_or_ge (v i).val.1 0 with hl|hl
  · have he : ∀ᶠ y in 𝓝 i, ∃ l, Radius (v y).val.1 (z y).2 l ∧ m y = A.a ((z y).1,l) := by
      filter_upwards [hr,hc.eventually (gt_mem_nhds hl)] with y hy hy'
      exact hy.resolve_right (fun ⟨_,_,h,_⟩ => (not_lt_of_ge (le_of_lt hy')) h)
    obtain ⟨g,hg⟩ := chooseNear he
    have hp : Plot (fun y => (g y).val) i := plot_congr hs (hg.mono fun _ h => Eq.symm h.1)
    exact CollarTransfer.chart_congr
      ((attaching_plots A _ d s (fun y => ((z y).1,g y)) i rfl).mp (hz.pair hp))
      (hg.mono fun _ h => h.2.symm)
  have h0 : (v i).val.1 ∈ Ioo (-G.width) G.width :=
    ⟨by linarith [G.small.1],(v i).property.2.2.2.1.trans hw⟩
  have he : ∀ᶠ y in 𝓝 i, ∃ l : Ioo (-G.width) G.width, l.val = (v y).val.1 :=
    (hc.eventually (isOpen_Ioo.eventually_mem h0)).mono fun y h => ⟨⟨_,h⟩,rfl⟩
  obtain ⟨g,hg⟩ := chooseNear he
  obtain ⟨hp,hv⟩ := hs.read (fun y => (v y).property.2.2.1) (by linarith)
  have hu : Plot (fun y => (g y).val) i := plot_congr hv (hg.mono fun _ h => h.symm)
  exact CollarTransfer.chart_congr
    ((G.patch.2 _ d s (fun y => (z y,g y)) i rfl).mp (hz.pair (hp.pair hu)))
    ((hr.and hg).mono fun _ h => (h.1.radial h.2).symm)

lemma realize (H : LevelCharts.Facts G) (hw : K.L < G.width)
    (h : Valid z v i) (hr : ∀ᶠ y in 𝓝 i, Rep G (z y) (v y) (f y)) :
    mainPlots G s f i := by
  by_cases h0 : (v i).val = 0
  · exact realize_vertex h hr h0
  have hv := h.cart h0
  rcases lt_or_ge (v i).val.2 0 with hn|hn
  · exact realize_block hv hr hn
  have hh : (v i).val.2 = 0 → 0 < (v i).val.1 ∨ (v i).val.1 < 0 :=
    fun h => (ne_iff_lt_or_gt.mp (fun e => h0 (Prod.ext e h))).symm
  by_cases ho : (v i).val.2 = 0 ∧ (v i).val.1 < 0
  · exact realize_wall hv hr ho.1 ho.2
  have hp : (v i).val.2 = 0 → 0 < (v i).val.1 :=
    fun h => (hh h).resolve_right fun h' => ho ⟨h,h'⟩
  have hc : ∀ᶠ y in 𝓝 i, 0 ≤ (v y).val.2 := by
    rcases hn.eq_or_lt with h|h
    · have hu := hv.2.cont (fun y => (v y).property.2.2.1)
      filter_upwards [hu.eventually (lt_mem_nhds (hp h.symm))] with y hy
      exact (v y).property.2.2.2.2.resolve_right (not_le_of_gt hy)
    exact ((hv.1.cont (fun y => (v y).property.1)).eventually (lt_mem_nhds h)).mono fun _ hy => le_of_lt hy
  have he : ∀ᶠ y in 𝓝 i, ∃ l : M × unitInterval, BaseAt G (z y) (v y).val.1 l.1 ∧
      l.2.val = 1-(v y).val.2 ∧ f y = cylinder A l := by
    filter_upwards [hr,hc] with y hy hy'
    obtain ⟨m,t,hm,ht,e⟩ := hy.split.resolve_right (fun h => h.1.not_ge hy')
    exact ⟨(m,t),hm,ht,e⟩
  obtain ⟨l,hl⟩ := chooseNear he
  obtain ⟨hz,ht⟩ := hv.1.read (fun y => (v y).property.1) (by linarith)
  obtain ⟨hm,hi⟩ := base_plots (m := fun y => (l y).1) H (hl.mono fun _ h => h.1) hw hz hv.2
  have hu : Plot (fun y => (l y).2.val) i :=
    plot_congr ((plot_affine true _).mpr ht) (hl.mono fun _ h => h.2.1.symm)
  refine .inl ⟨l,?_,fun h => ((M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp hi h).elim,
    ⟨hm,hu⟩,hl.mono fun _ h => h.2.2⟩
  intro h
  have h₁ := hl.self_of_nhds
  have he : (l i).2.val = 1 := congrArg Subtype.val h
  have hs := hp (by linarith [h₁.2.1])
  rcases h₁.1 with ⟨y,hy,_⟩|⟨u,hu,hs',e⟩
  · linarith [hy.norm (v i).property.2.2.1,y.property]
  rw [e]
  exact H.free _ (hu.symm ▸ hs')

def Lift (G : Germs A) (K : Scale) (f : s → Trace A) (i : s) : Prop :=
  ∃ (z : s → RingFace p q) (v : s → K.Strip), Valid z v i ∧
    ∀ᶠ y in 𝓝 i, Rep G (z y) (v y) (f y)

lemma lift_from_cart (z : s → RingFace p q) (w : s → Plane)
    (hw : ∀ᶠ y in 𝓝 i, K.Physical (w y)) (hn : w i ≠ 0)
    (hx : RadialTest (fun y => (z y).1) (fun y => (w y).2) i)
    (hy : RadialTest (fun y => (z y).2) (fun y => (w y).1) i)
    (he : ∀ᶠ y in 𝓝 i, ∀ h : K.Physical (w y), Rep G (z y) (K := K) ⟨w y,h⟩ (f y)) :
    Lift G K f i := by
  classical
  let v : s → K.Strip := fun y => if h : K.Physical (w y) then ⟨w y,h⟩ else ⟨w i,hw.self_of_nhds⟩
  have hv : ∀ᶠ y in 𝓝 i, (v y).val = w y :=
    hw.mono fun y h => by simp only [v,dite_eq_left h]
  have hc : Cartesian z v i := by
    constructor
    · exact plot_congr hx (hv.mono fun y h => congrArg (vector (z y).1) (congrArg Prod.snd h.symm))
    · exact plot_congr hy (hv.mono fun y h => congrArg (vector (z y).2) (congrArg Prod.fst h.symm))
  refine ⟨z,v,hc.valid (hv.self_of_nhds.trans_ne hn),?_⟩
  filter_upwards [he,hw] with y e h
  simpa only [v,dite_eq_left h] using e h

lemma lift_block (G : Germs A) (K : Scale) (h : newSmooth A s f i) : Lift G K f i := by
  obtain ⟨g,hg,hp,he⟩ := h
  choose u hu using fun y => radius_repr (g y).1
  choose w hw using fun y => radius_repr (g y).2
  let l : s → Plane := fun y => (‖(g y).2.val‖-1,‖(g y).1.val‖-1)
  have hi : l i ≠ 0 := fun e => by
    have eq : ‖(g i).1.val‖-1 = 0 := congrArg Prod.snd e
    linarith
  have ht : Plot (fun y => ((g y).1.val,(g y).2.val)) i := hp
  apply lift_from_cart (fun y => (u y,w y)) l _ hi
  · exact plot_congr ((plot_pair _).mp ht).1 (Eventually.of_forall fun y => hu y)
  · exact plot_congr ((plot_pair _).mp ht).2 (Eventually.of_forall fun y => hw y)
  · exact he.mono fun y e _ => .inr ⟨g y,hu y,hw y,e⟩
  · filter_upwards with y
    refine ⟨?_,?_,?_,?_,.inr ?_⟩ <;> dsimp [l] <;>
      linarith [(g y).1.property,(g y).2.property,norm_nonneg (g y).1.val,
        norm_nonneg (g y).2.val,K.dp,K.dl]

lemma lift_wall (G : Germs A) (K : Scale) (h : wallSmooth A s f i) : Lift G K f i := by
  obtain ⟨g,r,hg,hr,hp,he⟩ := h
  choose u hu using fun y => radius_repr (g y).2
  let l : s → Plane := fun y => (‖(g y).2.val‖-1,-r y)
  have hi : l i ≠ 0 := fun e => by
    have eq : ‖(g i).2.val‖-1 = 0 := congrArg Prod.fst e
    linarith
  have ht : Plot (fun y => ((g y).1.val,(g y).2.val,r y)) i := hp
  obtain ⟨hz,hs⟩ := (plot_pair _).mp ht
  obtain ⟨hy,hu'⟩ := (plot_pair _).mp hs
  apply lift_from_cart (fun y => ((g y).1,u y)) l _ hi
  · exact radial_of_plot hz ((plot_neg _).mpr hu')
  · exact plot_congr hy (Eventually.of_forall fun y => hu y)
  · filter_upwards [he] with y ey
    intro h
    rcases ey with ⟨t,ht,et⟩|⟨x,hx,ex⟩
    · exact .inl ⟨_,t,.inl ⟨_,hu y,rfl⟩,by simpa [l] using ht,et⟩
    · exact .inr ⟨(x,(g y).2),hx,hu y,ex⟩
  · filter_upwards [hu'.cont.eventually (isOpen_Ioo.eventually_mem
      (show r i ∈ Ioo (-1:ℝ) 1 by rw [hr]; constructor <;> norm_num))] with y hy'
    refine ⟨?_,?_,?_,?_,.inr ?_⟩ <;> dsimp [l] <;>
      linarith [(g y).2.property,norm_nonneg (g y).2.val,K.dp,K.dl,hy'.1,hy'.2]

lemma corner_rep {z : RingFace p q} {v : K.Strip} {b : Trace A}
    (h : corner A G z v.val b) : Rep G z v b := by
  rcases h with ⟨r,t,hr,ht,rfl⟩|h
  · refine .inl ⟨_,t,?_,ht,rfl⟩
    rcases le_or_gt v.val.1 0 with hl|hl
    · obtain ⟨y,hy⟩ := radius_exists z.2 ⟨v.property.2.2.1,hl⟩
      exact .inl ⟨y,hy,G.agrees _ y (by simpa [hr] using (show y.val = _ from hy))⟩
    exact .inr ⟨r,hr,hl,rfl⟩
  exact .inr h

lemma lift_corner (K : Scale)
    (h : sector (ambient (fun z => (z.1.val,z.2.val))) (3/2) G.width (corner A G) s f i) :
    Lift G K f i := by
  obtain ⟨g,u,hg,h0,hp,he⟩ := (sector_iff K.turns G.small.1).mp h
  obtain ⟨hc,hu⟩ := turn_cont K.turns hp h0
  let w := fun y => (K.e (u y)).val
  have h₀ : w i = 0 := hu
  have hb : ∀ᶠ y in 𝓝 i, K.Physical (w y) ∧ K.contract (w y) = w y := by
    have hv : w i ∈ Ioo (-1:ℝ) K.L ×ˢ Ioo (-1:ℝ) (K.δ/3) := by
      rw [h₀]
      exact ⟨⟨by norm_num,K.dp.trans K.dl⟩,by norm_num,by change 0 < K.δ/3; linarith [K.dp]⟩
    filter_upwards [hc.eventually ((isOpen_Ioo.prod isOpen_Ioo).eventually_mem hv),
      hc.fst.abs.eventually (gt_mem_nhds (show |(w i).1| < K.b by rw [h₀]; simpa using K.bp))]
      with y hy ht
    change w y ∈ Ioo (-1:ℝ) K.L ×ˢ Ioo (-1:ℝ) (K.δ/3) at hy
    exact ⟨⟨hy.2.1.le,hy.2.2.le.trans (by linarith [K.ds]),hy.1.1.le,hy.1.2,
      (K.e (u y)).property⟩,K.contract_small (le_of_lt ht) hy.2.2.le⟩
  obtain ⟨v,hv⟩ := chooseNear (T := K.Strip) (P := fun y v => v.val = w y)
    (hb.mono fun y h => ⟨⟨_,h.1⟩,rfl⟩)
  refine ⟨g,v,.inl ⟨hg,plot_congr hp ?_⟩,?_⟩
  · filter_upwards [hb,hv] with y hy ey
    apply congrArg Subtype.val
    apply K.e.injective
    apply Subtype.ext
    rw [K.normal_eq,ey,hy.2]
  · filter_upwards [he,hv] with y hy ey
    apply corner_rep
    rw [ey]
    exact hy

lemma lift_base (hw : K.L < G.width) {g : s → M} (hg : charts M.presentation s g i)
    (hn : ¬ Far G K (g i)) :
    ∃ (z : s → RingFace p q) (r : s → ℝ),
      Plot (fun y => (z y).1.val) i ∧ RadialTest (fun y => (z y).2) r i ∧
      (∀ᶠ y in 𝓝 i, BaseAt G (z y) (r y) (g y) ∧ -1 ≤ r y ∧ r y < K.L) ∧
      (r i ≤ 0 → g i ∈ range A.a) := by
  by_cases hm : g i ∈ A.a '' {z | ‖z.2.val‖ < 1}
  · have ho : IsOpen (A.a '' {z | ‖z.2.val‖ < 1}) := isClosed_compl_iff.mp (exterior_closed A)
    have he := hg.1.eventually (ho.eventually_mem hm)
    obtain ⟨w,h⟩ := chooseNear (P := fun y (u : Foot p q) => ‖u.2.val‖ < 1 ∧ A.a u = g y) he
    have hp : Plot (fun y => ((w y).1.val,(w y).2.val)) i :=
      (attaching_plots A _ d s w i rfl).mpr
        (CollarTransfer.chart_congr hg (h.mono fun _ hy => hy.2.symm))
    choose u hu using fun y => radius_repr (w y).2
    refine ⟨fun y => ((w y).1,u y),fun y => ‖(w y).2.val‖-1,((plot_pair _).mp hp).1,
      plot_congr ((plot_pair _).mp hp).2 (Eventually.of_forall hu),?_,
      fun _ => ⟨_,h.self_of_nhds.2⟩⟩
    filter_upwards [h] with y hy
    exact ⟨.inl ⟨_,hu y,hy.2.symm⟩,by linarith [norm_nonneg (w y).2.val],
      by linarith [hy.1,K.dp,K.dl]⟩
  have ht := mt (far_of_not (G := G) (K := K) (g i)) hn
  push Not at ht
  obtain ⟨z,r,hr,hl,hu,_⟩ := ht
  have h0 : 0 ≤ r := by
    by_contra! hneg
    rcases hr with ⟨y,hy,eq⟩|⟨_,_,h,_⟩
    · exact hm ⟨(z.1,y),by change ‖y.val‖ < 1; linarith [hy.norm hl],eq.symm⟩
    linarith
  let a : Ioo (-G.width) G.width := ⟨r,by constructor <;> linarith [G.small.1]⟩
  have he : g i = G.radial (z,a) := hr.radial rfl
  obtain ⟨w,h⟩ := chooseNear (hg.1.eventually
    (G.patch.1.isOpen_range.eventually_mem (show g i ∈ range G.radial from ⟨_,he.symm⟩)))
  have hw' : w i = (z,a) := G.patch.1.injective (h.self_of_nhds.trans he)
  have hp : Plot (fun y => ((w y).1.1.val,(w y).1.2.val,(w y).2.val)) i :=
    (G.patch.2 _ d s w i rfl).mpr (CollarTransfer.chart_congr hg (h.mono fun _ hy => hy.symm))
  obtain ⟨hx,hy⟩ := (plot_pair _).mp hp
  obtain ⟨hv,ht⟩ := (plot_pair _).mp hy
  refine ⟨fun y => (w y).1,fun y => (w y).2.val,hx,radial_of_plot hv ht,?_,?_⟩
  · filter_upwards [h,ht.cont.eventually (gt_mem_nhds
      (show (w i).2.val < K.L by rw [hw']; exact hu))] with y ey hy
    have hl' : -1 ≤ (w y).2.val := by linarith [(w y).2.property.1,G.small.2]
    refine ⟨?_,hl',hy⟩
    rcases le_or_gt (w y).2.val 0 with ht'|ht'
    · obtain ⟨u,hu⟩ := radius_exists (w y).1.2 ⟨hl',ht'⟩
      exact .inl ⟨u,hu,ey.symm.trans (G.agrees _ _ hu)⟩
    exact .inr ⟨_,rfl,ht',ey.symm⟩
  · change (w i).2.val ≤ 0 → g i ∈ range A.a
    rw [hw']
    intro ht'
    obtain ⟨u,hu⟩ := radius_exists z.2 ⟨hl,ht'⟩
    exact ⟨_,(G.agrees (z,a) u hu).symm.trans he.symm⟩


lemma lift_old (hw : K.L < G.width) {g : s → M × unitInterval}
    (safe : (g i).2 = 1 → (g i).1 ∉ range A.a)
    (hg : pair (charts M.presentation) (ambient Subtype.val) s g i)
    (he : f =ᶠ[𝓝 i] cylinder A ∘ g) (hn : ¬ Far G K (g i).1) : Lift G K f i := by
  obtain ⟨z,r,hz,hr,h,hs⟩ := lift_base hw hg.1 hn
  let l := fun y => (r y,1-(g y).2.val)
  have ht : Plot (fun y => (g y).2.val) i := hg.2
  have hi : l i ≠ 0 := by
    intro e
    have hr0 : r i = 0 := congrArg Prod.fst e
    have ht0 : 1-(g i).2.val = 0 := congrArg Prod.snd e
    exact safe (Subtype.ext (show (g i).2.val = 1 by linarith)) (hs hr0.le)
  apply lift_from_cart z l _ hi (radial_of_plot hz ((plot_affine true _).mpr ht)) hr
  · filter_upwards [h,he] with y hy ey
    intro _
    exact .inl ⟨_,(g y).2,hy.1,by simp [l],ey⟩
  · filter_upwards [h] with y hy
    exact ⟨by dsimp [l]; linarith [(g y).2.property.2],by dsimp [l]; linarith [(g y).2.property.1],
      hy.2.1,hy.2.2,.inl (sub_nonneg.mpr (g y).2.property.2)⟩

variable {E : Link G J K}
lemma turn_main (H : LevelCharts.Facts J) (hE : SmoothLink E)
    (hf : mainPlots G s f i) : mainPlots J s (E.turn ∘ f) i := by
  have pass (h : Lift G K f i) : mainPlots J s (E.turn ∘ f) i := by
    obtain ⟨z,v,hv,he⟩ := h
    exact realize H E.right hv.reflect (he.mono fun _ h => E.turn_rep h)
  rcases hf with ⟨g,safe,reg,hg,he⟩|hb|hw|hc
  · by_cases hn : Far G K (g i).1
    · have hfar := hg.1.1.eventually ((far_open G E.left).eventually_mem hn)
      obtain ⟨l,hl⟩ := chooseNear (P := fun y n => E.rel (g y).1 n)
        (hfar.mono fun y hy => (E.source _).mpr hy.1)
      have hm := (hE.plots (Prod.fst ∘ g) l i hl).mp hg.1
      have ht : Plot (fun y => (g y).2.val) i := hg.2
      refine .inl ⟨fun y => (l y,unitInterval.symm (g y).2),
        fun _ => (E.target _).mp ⟨_,hl.self_of_nhds⟩,?_,
        ⟨hm,(plot_affine true _).mpr ht⟩,?_⟩
      · intro h
        obtain ⟨h₁,h₂⟩ := reg ((hE.boundary hl.self_of_nhds).mpr h)
        simpa [unitInterval.symm_eq_zero,unitInterval.symm_eq_one] using And.intro h₂ h₁
      filter_upwards [he,hfar,hl] with y ey hy ly
      exact (congrArg E.turn ey).trans (E.turn_far hy ly (g y).2)
    exact pass (lift_old E.left safe hg he hn)
  · exact pass (lift_block G K hb)
  · exact pass (lift_wall G K hw)
  · exact pass (lift_corner K hc)

end Tests

/-- Plot preservation on presentations implies continuity, also when the
map has initially been defined just as a function of quotient points. -/
lemma trace_continuous (P : Presentation A G) (Q : Presentation B J)
    (t : Trace A → Trace B)
    (ht : ∀ {d : ℕ} {s : Set (Euclidean d)} (f : s → Trace A) (x : s),
      tracePlots A G s f x → tracePlots B J s (t ∘ f) x) :
    Continuous t := by
  let g := Q.body ∘ t ∘ P.body.symm
  have hg : GEO12.Smooth P.W Q.W g := by
    intro y
    apply smooth_of_testing
    intro d s f x _ h
    have he := P.traceAtlas _ d s (P.body.symm ∘ f) x rfl
    rw [show P.body ∘ P.body.symm ∘ f = f from funext fun z => P.body.apply_symm_apply _] at he
    exact (Q.traceAtlas _ d s (t ∘ P.body.symm ∘ f) x rfl).mp (ht _ _ (he.mpr h))
  have eq : Q.body.symm ∘ g ∘ P.body = t := by
    funext z
    simp [g]
  rw [← eq]
  exact Q.body.symm.continuous.comp (hg.continuous.comp P.body.continuous)

def traceHomeo (P : Presentation A G) (Q : Presentation B J) (t : Trace B ≃ Trace A)
    (ht : ∀ z, matchesAt (tracePlots B J) (tracePlots A G) t z) :
    Trace B ≃ₜ Trace A where
  toEquiv := t
  continuous_toFun := trace_continuous Q P t (by
    intro d s f x
    exact (ht _ d s f x rfl).mp)
  continuous_invFun := trace_continuous P Q t.symm (by
    intro d s f x h
    apply (ht _ d s (t.symm ∘ f) x rfl).mpr
    rwa [show t ∘ t.symm ∘ f = f from funext fun y => t.apply_symm_apply _])

lemma main_match (H : LevelCharts.Facts G) (H' : LevelCharts.Facts J)
    {E : Link G J K} (hE : SmoothLink E) :
    ∀ z, matchesAt (mainPlots J) (mainPlots G) E.equivalence.symm z := by
  intro z d s f x _
  constructor
  · exact turn_main H hE.symm
  · intro h
    have he := turn_main H' hE h
    rw [show E.turn ∘ E.equivalence.symm ∘ f = f from
      funext fun y => E.equivalence.apply_symm_apply _] at he
    exact he

theorem turn (h : K.L < C.width) :
    ∃ t : Trace B' ≃ₜ Trace A, Reflects P B' t.toEquiv ∧
      (∀ z, matchesAt (mainPlots (C.germs H hb)) (mainPlots G) t z) ∧
      (∀ x, t (incoming B' (P.level x)) = outgoingMap A x) ∧
      range (t ∘ outgoingMap B') = range (incoming A) := by
  let E := oldLink P B' hb H C h
  let t := E.equivalence.symm
  have hs : Reflects P B' t := by
    refine ⟨{m | Far G K m},far_open G E.left,far_boundary H,?_⟩
    intro x hx b
    have hr : E.rel x.val (P.level (keep A x)) := retained_keep P x hx.1
    exact E.symm.turn_far (E.far hr hx) hr b
  obtain ⟨H',_⟩ := ribbon E.free' (reversedInside P H C.band B' hb)
  have ht := main_match H H' (oldLink_smooth P B' hb H C h)
  have hp : ∀ z, matchesAt (tracePlots B' (C.germs H hb)) (tracePlots A G) t z := by
    intro z d s f x hx
    exact (splitTrace _ _ _).trans ((or_congr (ht z d s f x hx)
      (side_iff C H hb hs)).trans (splitTrace _ _ _).symm)
  obtain ⟨Q⟩ := C.present H hb
  exact ⟨traceHomeo P Q t hp,hs,ht,oldLink_bottom P B' hb H C h,E.top_range⟩

end IndexGeometry.TOP08.Surgery.Reverse

namespace IndexGeometry.TOP08.Surgery

/-- Reverse the rounded handle with the full swapped attaching face fixed. -/
theorem dualComparison : dualComparisonType := by
  apply Reverse.dualComparison_of_turn
  intro M p q A G P B hb H C
  obtain ⟨K,hK⟩ := Reverse.Slice.Scale.exists_below C.band.pos
  exact Reverse.turn P B hb H C hK

end IndexGeometry.TOP08.Surgery
