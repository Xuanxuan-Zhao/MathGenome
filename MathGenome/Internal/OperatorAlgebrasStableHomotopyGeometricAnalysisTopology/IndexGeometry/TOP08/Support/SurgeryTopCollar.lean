import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SurgeryTopCollar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Rounding
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RoundingAngles
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped ContDiff Topology
open Set Filter Topology JointTopology.HandleData
namespace IndexGeometry.TOP08.SurgeryTopCollar
open Surgery NormalMapSpec PDSpec

abbrev Output.Collar : CollarType := @IndexGeometry.TOP08.SurgeryTopCollar.Collar
set_option maxHeartbeats 1200000
variable {M : Geometry.Space} {p r : ℕ} {A : Datum M p r}
  {G : Germs A} {P : Presentation A G}

open TraceCharts (NN nonneg nonneg_open)

def base : NN := ⟨0,mem_Ici.mpr le_rfl⟩

/-- Extend local product charts on the zero section to a single strip.
The predicate carries all additional local requirements. -/
theorem uniform_strip {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (f : X × NN → Y) (Q : X × NN → Prop)
    (inj : Function.Injective (fun x => f (x,base)))
    (localInj : ∀ x, ∃ u ∈ 𝓝 (x,base), InjOn f u)
    (good : ∀ x, ∀ᶠ z in 𝓝 (x,base), map f (𝓝 z) = 𝓝 (f z) ∧ Q z) :
    ∃ a : ℝ, (0 < a ∧ a < 1/2) ∧
      IsOpenEmbedding (f ∘ Prod.map id (@nonneg a)) ∧
      ∀ z : X × Ico (0:ℝ) a, Q (z.1,nonneg z.2) := by
  let S := (univ : Set X) ×ˢ ({base} : Set NN)
  have hi : InjOn f S := by
    rintro ⟨x,t⟩ ⟨_,ht⟩ ⟨y,u⟩ ⟨_,hu⟩
    change t = base at ht
    change u = base at hu
    subst t u
    exact fun e => Prod.ext (inj e) rfl
  obtain ⟨U,ho,hs,hu⟩ := hi.exists_isOpen_superset
    (isCompact_univ.prod isCompact_singleton)
    (by rintro ⟨x,t⟩ ⟨_,ht⟩; change t = base at ht; subst t; exact (good x).self_of_nhds.1.le)
    (by rintro ⟨x,t⟩ ⟨_,ht⟩; change t = base at ht; subst t; exact localInj x)
  let V := {z | map f (𝓝 z) = 𝓝 (f z) ∧ Q z}
  have hv : S ⊆ U ∩ interior V := by
    refine subset_inter hs ?_
    rintro ⟨x,t⟩ ⟨_,ht⟩
    change t = base at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (good x)
  obtain ⟨_,v,_,op,allX,hb,hv'⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton (ho.inter isOpen_interior) hv
  obtain ⟨b,hb',sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (hb (mem_singleton base)))
  let a := min b (1/4)
  let j := Prod.map (id : X → X) (@nonneg a)
  have hj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap (nonneg_open a)
  have into (z : X × Ico (0:ℝ) a) : j z ∈ U ∩ V := by
    apply inter_subset_inter_right _ interior_subset
    apply hv'
    refine ⟨allX (mem_univ _),sub ?_⟩
    change dist (nonneg z.2) base < b
    rw [Subtype.dist_eq,Real.dist_eq]
    change |z.2.val - 0| < b
    rw [sub_zero,abs_of_nonneg z.2.property.1]
    exact z.2.property.2.trans_le (min_le_left _ _)
  have hn (z) : map (f ∘ j) (𝓝 z) = 𝓝 ((f ∘ j) z) := by
    rw [← map_map,hj.map_nhds_eq]
    exact (into z).2.1
  refine ⟨a,⟨lt_min hb' (by norm_num),lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩,
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_iff_continuousAt.mpr fun z => (hn z).le)
      (fun x y e => hj.injective (hu (into x).1 (into y).1 e))
      (isOpenMap_iff_nhds_le.mpr fun z => (hn z).ge),fun z => (into z).2.2⟩

def face (P : Presentation A G) (y : P.N) := outgoingMap A (P.level.symm y)

lemma face_inj (P : Presentation A G) : Function.Injective (face P) :=
  (Rounding.outgoing_closed A).injective.comp P.level.symm.injective

lemma old_face (H : Surgery.Rounding.Ends G P) (x : G.B) :
    face P (H.old.incl x) = cylinder A (G.side.incl x,1) := by
  apply P.body.injective
  exact (congrFun H.rightEq _).symm.trans
    ((congrArg P.marking.incl (H.join x).2.symm).trans (congrFun H.sideEq _))

def oldSide (A : Datum M p r) := cylinder A '' {u | u.1 ∈ bd M}

lemma face_side (H : Surgery.Rounding.Ends G P) (y : P.N) :
    face P y ∈ oldSide A ↔ y ∈ bd P.N := by
  change _ ↔ y ∈ P.N.model.boundary P.N
  rw [← H.full]
  constructor
  · rintro ⟨⟨m,t⟩,hm,e⟩
    change m ∈ M.model.boundary M at hm
    rw [← G.full] at hm
    obtain ⟨x,rfl⟩ := hm
    have ht : t = 1 := by
      by_contra h
      have h1 : cylinder A (G.side.incl x,t) ∈ range (outgoingMap A) :=
        ⟨P.level.symm y,e.symm⟩
      obtain ⟨b,hb⟩ := h1
      induction b using Quot.inductionOn with
      | _ b =>
        rcases b with u|v
        · exact h (congrArg Prod.snd ((Rounding.trace_legs A).1.injective hb.symm))
        · obtain ⟨w,hw,_⟩ := (Rounding.leg_intersection A _ _).mp hb.symm
          exact h (congrArg Prod.snd hw)
    subst t
    exact ⟨x,face_inj P ((old_face H x).trans e)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨(G.side.incl x,1),show G.side.incl x ∈ M.model.boundary M from
      G.full ▸ mem_range_self _,(old_face H x).symm⟩

def oldIncl (P : Presentation A G) {U : Set M} (h : Disjoint U (range A.a)) (x : U) :=
  P.level (LevelCharts.old A ⟨x.val,disjoint_left.mp h x.property⟩)

lemma old_start (P : Presentation A G) {U : Set M} (h : Disjoint U (range A.a)) (x : U) :
    face P (oldIncl P h x) = cylinder A (x.val,1) := by
  unfold face oldIncl
  rw [Homeomorph.symm_apply_apply]
  rfl

lemma old_open (P : Presentation A G) {U : Set M} (ho : IsOpen U)
    (h : Disjoint U (range A.a)) : IsOpenEmbedding (oldIncl P h) := by
  have ef : IsEmbedding (face P) :=
    (Rounding.outgoing_closed A).isEmbedding.comp P.level.symm.isEmbedding
  refine ⟨ef.of_comp_iff.mp ?_,?_⟩
  · rw [show face P ∘ oldIncl P h = fun x => cylinder A (x.val,1) from funext (old_start P h)]
    exact (Rounding.trace_legs A).1.isEmbedding.comp
      ((Rounding.slice_closed 1).isEmbedding.comp IsEmbedding.subtypeVal)
  · have eq : range (oldIncl P h) = face P ⁻¹'
        ((cylinder A '' {z | z.1 ∈ Uᶜ}) ∪ range (block A))ᶜ := by
      ext y
      constructor
      · rintro ⟨x,rfl⟩
        rw [mem_preimage,old_start]
        rintro (⟨z,hz,e⟩|⟨z,e⟩)
        · exact hz (by rw [(Rounding.trace_legs A).1.injective e]; exact x.property)
        · obtain ⟨w,hw,_⟩ := (Rounding.leg_intersection A _ _).mp e.symm
          exact disjoint_left.mp h x.property ⟨w,(congrArg Prod.fst hw).symm⟩
      · intro hy
        change face P y ∉ _ ∪ _ at hy
        generalize he : P.level.symm y = b
        unfold face at hy
        rw [he] at hy
        induction b using Quot.inductionOn with
        | _ b =>
          rcases b with u|v
          · have hu : u.val ∈ U := by
              by_contra hn
              exact hy (.inl ⟨(u.val,1),hn,rfl⟩)
            refine ⟨⟨u.val,hu⟩,face_inj P ?_⟩
            rw [old_start,face,he]
            rfl
          · exact False.elim (hy (.inr ⟨(v.1,edge v.2),rfl⟩))
    rw [eq]
    exact (((Rounding.trace_legs A).1.isClosedMap _ (ho.isClosed_compl.preimage continuous_fst)).union
      (Rounding.trace_legs A).2.isClosed_range).isOpen_compl.preimage ef.continuous

/-- Test continuous germs before restricting to an injective neighborhood. -/
def localMatch (P : Presentation A G) (f : P.N × NN → Surgery.Trace A)
    (z : P.N × NN) : Prop :=
  ∀ (d : ℕ) (s : Set (SmoothManifolds.ModelData.Euclidean d)) (g : s → P.N × NN) (x : s),
    g x = z → ContinuousAt g x →
    (pair (charts P.N.presentation) (ambient Subtype.val) s g x ↔
      charts P.W.presentation s (P.body ∘ f ∘ g) x)

/-- Conditions only on germs along the outgoing face. Global injectivity
and separation from the incoming face follow by compactness. -/
structure LocalProduct (P : Presentation A G) where
  f : P.N × NN → Surgery.Trace A
  start : ∀ y, f (y,base) = face P y
  inj : ∀ y, ∃ u ∈ 𝓝 (y,base), InjOn f u
  openAt : ∀ y, ∀ᶠ z in 𝓝 (y,base), map f (𝓝 z) = 𝓝 (f z)
  smooth : ∀ y, ∀ᶠ z in 𝓝 (y,base), z.1 ∉ bd P.N →
    localMatch P f z
  U : Set M
  isOpen : IsOpen U
  contains : bd M ⊆ U
  avoids : Disjoint U (range A.a)
  product : ∀ y, ∀ᶠ z in 𝓝 (y,base), ∀ x : U, z.1 = oldIncl P avoids x →
    ∃ t : unitInterval, t.val = 1-z.2.val ∧ f z = cylinder A (x.val,t)

lemma old_full (H : Surgery.Rounding.Ends G P) {U : Set M} (hc : bd M ⊆ U)
    (h : Disjoint U (range A.a)) : bd P.N ⊆ range (oldIncl P h) := by
  change P.N.model.boundary P.N ⊆ _
  rw [← H.full]
  rintro _ ⟨x,rfl⟩
  have hx : G.side.incl x ∈ M.model.boundary M := G.full ▸ mem_range_self _
  exact ⟨⟨_,hc hx⟩,face_inj P ((old_start P h _).trans (old_face H x).symm)⟩

lemma old_boundary (H : Surgery.Rounding.Ends G P) {U : Set M} (h : Disjoint U (range A.a))
    (x : U) : oldIncl P h x ∈ bd P.N ↔ x.val ∈ bd M := by
  rw [← face_side H,old_start]
  constructor
  · rintro ⟨z,hz,e⟩
    rw [(Rounding.trace_legs A).1.injective e] at hz
    exact hz
  · exact fun hx => ⟨_,hx,rfl⟩

lemma oldSide_closed (A : Datum M p r) : IsClosed (oldSide A) := by
  apply (Rounding.trace_legs A).1.isClosedMap
  have h : IsClosed (M.model.boundary M) := M.model.isClosed_boundary (n := ∞) (by simp)
  exact h.preimage continuous_fst

theorem of_local [CompactSpace M] (H : Surgery.Rounding.Ends G P) (L : LocalProduct P) :
    Nonempty (Collar G P H) := by
  letI : CompactSpace P.N := (H.compact inferInstance).1
  letI : T2Space (Surgery.Trace A) := P.body.isEmbedding.t2Space
  let i := oldIncl P L.avoids
  have hi : IsOpenEmbedding i := old_open P L.isOpen L.avoids
  have full : bd P.N ⊆ range i := old_full H L.contains L.avoids
  have bdEq : ∀ x, i x ∈ bd P.N ↔ x.val ∈ bd M := old_boundary H L.avoids
  let Q := fun z : P.N × NN =>
    L.f z ∉ range (incoming A) ∧
    (L.f z ∈ oldSide A ↔ z.1 ∈ bd P.N) ∧
    (z.1 ∉ bd P.N → localMatch P L.f z) ∧
    ∀ x : L.U, z.1 = i x → ∃ t : unitInterval, t.val = 1-z.2.val ∧ L.f z = cylinder A (x.val,t)
  have good (y : P.N) : ∀ᶠ z in 𝓝 (y,base), map L.f (𝓝 z) = 𝓝 (L.f z) ∧ Q z := by
    have c : ContinuousAt L.f (y,base) := (L.openAt y).self_of_nhds.le
    have hm : L.f (y,base) ∉ range (incoming A) := by
      rw [L.start]
      exact fun h => disjoint_left.mp (Rounding.ends_disjoint A) h (mem_range_self _)
    have hs : ∀ᶠ z in 𝓝 (y,base), L.f z ∈ oldSide A → z.1 ∈ range i := by
      by_cases hy : y ∈ bd P.N
      · filter_upwards [continuous_fst.continuousAt (hi.isOpen_range.mem_nhds (full hy))]
          with z hz using fun _ => hz
      · have hn : L.f (y,base) ∉ oldSide A := by rw [L.start,face_side H]; exact hy
        filter_upwards [c ((oldSide_closed A).isOpen_compl.mem_nhds hn)] with z hz
        exact fun h => False.elim (hz h)
    filter_upwards [L.openAt y,L.smooth y,L.product y,hs,
      c ((Rounding.incoming_closed A).isClosed_range.isOpen_compl.mem_nhds hm)]
      with z ho sm pr side sep
    refine ⟨ho,sep,⟨?_,?_⟩,sm,pr⟩
    · intro hz
      obtain ⟨x,hx⟩ := side hz
      obtain ⟨t,_,ht⟩ := pr x hx.symm
      rw [← hx,bdEq]
      rw [ht] at hz
      obtain ⟨w,hw,eq⟩ := hz
      rw [(Rounding.trace_legs A).1.injective eq] at hw
      exact hw
    · intro hz
      obtain ⟨x,hx⟩ := full hz
      obtain ⟨t,_,ht⟩ := pr x hx.symm
      rw [← hx,bdEq] at hz
      exact ⟨(x.val,t),hz,ht.symm⟩
  have inj : Function.Injective (fun y => L.f (y,base)) := by
    intro x y h
    exact face_inj P ((L.start x).symm.trans (h.trans (L.start y)))
  obtain ⟨a,ha,emb,g⟩ := uniform_strip L.f Q inj L.inj good
  refine ⟨⟨a,ha,_,emb,fun y => L.start y,?_,?_,L.U,L.isOpen,L.contains,L.avoids,
    i,hi,full,bdEq,?_,?_⟩⟩
  · rw [disjoint_left]
    rintro _ ⟨z,rfl⟩
    exact (g z).1
  · intro z hz d s f x hx
    let j := Prod.map (id : P.N → P.N) (@nonneg a)
    have cj : Continuous j := (IsOpenEmbedding.id.prodMap (nonneg_open a)).continuous
    have test := (g z).2.2.1 hz d s (j ∘ f) x (congrArg j hx)
    constructor
    · intro h
      have ht : Atlas.Plot (fun y => (f y).2.val) x := h.2
      have cf : ContinuousAt f x :=
        h.1.1.prodMk_nhds (IsInducing.subtypeVal.continuousAt_iff.mpr ht.cont)
      exact (test (cj.continuousAt.comp cf)).mp h
    · intro h
      have cf : ContinuousAt f x :=
        (P.body.isEmbedding.comp emb.isEmbedding).continuousAt_iff.mpr h.1
      exact (test (cj.continuousAt.comp cf)).mpr h
  · intro x t
    obtain ⟨u,hu,e⟩ := (g (i x,t)).2.2.2 x rfl
    exact e.trans (congrArg (fun v => cylinder A (x.val,v)) (Subtype.ext hu))
  · ext z
    exact (g z).2.1

theorem existence_of_local
    (build : ∀ {M : Geometry.Space} [CompactSpace M] {p r : ℕ} {A : Datum M p r}
      (G : Germs A), Rounding.OutwardFree G → (∀ z, G.radial z ∈ M.model.interior M) →
      ∀ P : Presentation A G, Surgery.Rounding.Ends G P → Nonempty (LocalProduct P)) :
    existence := by
  intro X n p r Y z R A _
  letI : CompactSpace R.rep.M := R.rep.compact
  obtain ⟨G,hi,hf⟩ := Rounding.germs A
  obtain ⟨P,hb⟩ := Rounding.presentation_of_local_models G (range (Rounding.oldPoint G))
    (Rounding.level_models G hf hi) (Rounding.trace_models G hf hi)
  obtain ⟨old,hfull,hold⟩ := Rounding.old_marking G P hb
  obtain ⟨b,he⟩ := Rounding.preserved_collar G P old hfull hold
  have orient := Surgery.Rounding.orientation A G hf hi P (Rounding.trace_legs A).1
    (Rounding.trace_legs A).2 (Rounding.outgoing_closed A)
    (fun z => (Rounding.leg_intersection A _ _).mpr ⟨z,rfl,rfl⟩)
    (Rounding.incoming_embedding G P) (Rounding.outgoing_embedding G P)
  obtain ⟨H⟩ := Rounding.ends_of_collar G P old hfull b he orient
  obtain ⟨L⟩ := build G hf hi P H
  exact ⟨G,P,H,of_local H L⟩

open TraceCharts (Tick clock clock_open)

/-- A chart can be specified by embedding a common parameter space in
the source and target. All comparisons are made on this space. -/
structure Patch (P : Presentation A G) where
  Z : Type
  [top : TopologicalSpace Z]
  j : Z → P.N × NN
  k : Z → Surgery.Trace A
  source : IsOpenEmbedding j
  target : IsOpenEmbedding k
  test : ∀ {d : ℕ} (s : Set (SmoothManifolds.ModelData.Euclidean d))
    (g : s → Z) (x : s), (j (g x)).1 ∉ bd P.N →
    (pair (charts P.N.presentation) (ambient Subtype.val) s (j ∘ g) x ↔
     charts P.W.presentation s (P.body ∘ k ∘ g) x)

attribute [instance] Patch.top

theorem Patch.local_properties (B : Patch P) (f : P.N × NN → Surgery.Trace A)
    (e : f ∘ B.j = B.k) (y : P.N) (hy : (y,base) ∈ range B.j) :
    (∃ u ∈ 𝓝 (y,base), InjOn f u) ∧
    (∀ᶠ z in 𝓝 (y,base), map f (𝓝 z) = 𝓝 (f z)) ∧
    (∀ᶠ z in 𝓝 (y,base), z.1 ∉ bd P.N → localMatch P f z) := by
  have h := B.source.isOpen_range.mem_nhds hy
  refine ⟨⟨_,h,?_⟩,?_,?_⟩
  · rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ eq
    exact congrArg B.j (B.target.injective ((congrFun e u).symm.trans (eq.trans (congrFun e v))))
  · filter_upwards [h] with z hz
    obtain ⟨v,rfl⟩ := hz
    rw [← B.source.map_nhds_eq,map_map,e,B.target.map_nhds_eq]
    exact congrArg nhds (congrFun e v).symm
  · filter_upwards [h] with z hz
    intro hn d s g x hx cg
    classical
    obtain ⟨v,hv⟩ := hz
    letI : Nonempty B.Z := ⟨v⟩
    let u := Function.invFun B.j ∘ g
    have eq : B.j ∘ u =ᶠ[𝓝 x] g := by
      filter_upwards [cg (B.source.isOpen_range.mem_nhds (show g x ∈ range B.j from
        ⟨v,hv.trans hx.symm⟩))] with t ht
      exact Function.invFun_eq ht
    have hux : B.j (u x) = z := eq.eq_of_nhds.trans hx
    have test := B.test s u x (by rw [hux]; exact hn)
    have et : P.body ∘ B.k ∘ u =ᶠ[𝓝 x] P.body ∘ f ∘ g := by
      rw [← e]
      exact eq.fun_comp (P.body ∘ f)
    constructor
    · intro hp
      exact TraceCharts.charts_local P.W (test.mp
        ⟨TraceCharts.charts_local P.N hp.1 (eq.symm.fun_comp Prod.fst),
          TraceCharts.ambient_local Subtype.val hp.2 (eq.symm.fun_comp Prod.snd)⟩) et
    · intro hp
      have hl := test.mpr (TraceCharts.charts_local P.W hp et.symm)
      exact ⟨TraceCharts.charts_local P.N hl.1 (eq.fun_comp Prod.fst),
        TraceCharts.ambient_local Subtype.val hl.2 (eq.fun_comp Prod.snd)⟩

lemma face_test (P : Presentation A G)
    {d : ℕ} {s : Set (SmoothManifolds.ModelData.Euclidean d)}
    (g : s → P.N) (x : s) :
    charts P.N.presentation s g x ↔ tracePlots A G s (face P ∘ g) x := by
  have h := P.levelAtlas _ d s (P.level.symm ∘ g) x rfl
  rw [← Function.comp_assoc,Homeomorph.self_comp_symm,Function.id_comp] at h
  exact h.symm

def cylinderPatch (H : Surgery.Rounding.Ends G P)
    {U : Set M} (ho : IsOpen U) (ha : Disjoint U (range A.a)) : Patch P where
  Z := U × Tick
  j := Prod.map (oldIncl P ha) (@nonneg 1)
  k := cylinder A ∘ Prod.map Subtype.val (clock true)
  source := (old_open P ho ha).prodMap (nonneg_open 1)
  target := by
    apply TraceCharts.leg_open (Rounding.trace_legs A).1.isEmbedding
      (Rounding.trace_legs A).2.isClosed_range (TraceCharts.legs A)
      (ho.isOpenEmbedding_subtypeVal.prodMap (clock_open true))
    intro z
    exact (TraceCharts.safe_iff (Rounding.leg_intersection A) _).mp
      (fun _ => disjoint_left.mp ha z.1.property)
  test := by
    intro d s g x hx
    let m : s → M := fun t => (g t).1.val
    let u := fun t => (m t,clock true (g t).2)
    have hn : m x ∉ bd M := fun h => hx ((old_boundary H ha (g x).1).mpr h)
    have hsafe : m x ∉ range A.a := disjoint_left.mp ha (g x).1.property
    have ht := TraceCharts.regular_test (G := G) (x := x) (g := u)
      (Rounding.trace_legs A).1.injective (Rounding.leg_intersection A)
      (fun _ => hsafe) (fun h => False.elim (hn h))
    have h := face_test P (fun t => oldIncl P ha (g t).1) x
    rw [show face P ∘ (fun t => oldIncl P ha (g t).1) = fun t => cylinder A (m t,1)
      from funext fun t => old_start P ha _] at h
    have top := CollarTransfer.topSlice G (Rounding.trace_legs A).1
      (by intro d s x f; exact Rounding.cylinder_cases G) s m x hsafe
    exact (and_congr (h.trans top.symm)
      (TraceCharts.plot_depth (x := x) true (fun t => (g t).2.val)).symm).trans
        (ht.symm.trans (P.traceAtlas _ d s (cylinder A ∘ u) x rfl))

open TraceCharts (Ball ballDisk collarDisk)

def freshIncl (P : Presentation A G) (x : Ball p × S r) :=
  P.level (insertFace A (ballDisk x.1,x.2))

lemma fresh_start (P : Presentation A G) (x : Ball p × S r) :
    face P (freshIncl P x) = block A (ballDisk x.1,edge x.2) := by
  unfold face freshIncl
  rw [Homeomorph.symm_apply_apply]
  rfl

lemma fresh_open (P : Presentation A G) : IsOpenEmbedding (freshIncl P) := by
  have ef : IsEmbedding (face P) :=
    (Rounding.outgoing_closed A).isEmbedding.comp P.level.symm.isEmbedding
  refine ⟨ef.of_comp_iff.mp ?_,?_⟩
  · rw [show face P ∘ freshIncl P = fun x => block A (ballDisk x.1,edge x.2)
      from funext (fresh_start P)]
    exact (Rounding.trace_legs A).2.isEmbedding.comp
      ((TraceCharts.ball_open p).isEmbedding.prodMap (Rounding.edge_closed r).isEmbedding)
  · have eq : range (freshIncl P) = face P ⁻¹' (range (cylinder A))ᶜ := by
      ext y
      constructor
      · rintro ⟨x,rfl⟩
        rw [mem_preimage,fresh_start]
        rintro ⟨z,e⟩
        exact TraceCharts.loose_not_cyl (Rounding.leg_intersection A)
          (a := (ballDisk x.1,edge x.2)) x.1.property e
      · intro hy
        change face P y ∉ range (cylinder A) at hy
        generalize he : P.level.symm y = b
        unfold face at hy
        rw [he] at hy
        induction b using Quot.inductionOn with
        | _ b =>
          rcases b with u|⟨v,w⟩
          · exact False.elim (hy ⟨(u.val,1),rfl⟩)
          rcases v.property.eq_or_lt with hv|hv
          · let z : S p := ⟨v.val,mem_sphere_zero_iff_norm.mpr hv⟩
            exact False.elim (hy ⟨(A.a (z,edge w),1),(Rounding.leg_intersection A _ (v,edge w)).mpr
              ⟨(z,edge w),rfl,rfl⟩⟩)
          · refine ⟨(⟨v.val,hv⟩,w),face_inj P ?_⟩
            rw [fresh_start,face,he]
            rfl
    rw [eq]
    exact (Rounding.trace_legs A).1.isClosed_range.isOpen_compl.preimage ef.continuous

def handlePatch (P : Presentation A G) : Patch P where
  Z := (Ball p × S r) × Tick
  j := Prod.map (freshIncl P) (@nonneg 1)
  k := fun z => block A (ballDisk z.1.1,collarDisk (z.1.2,z.2))
  source := (fresh_open P).prodMap (nonneg_open 1)
  target := (TraceCharts.block_open (Rounding.trace_legs A).1 (Rounding.trace_legs A).2
    (Rounding.leg_intersection A)).comp
      ((IsOpenEmbedding.id.prodMap (TraceCharts.collar_open r)).comp
        (Homeomorph.prodAssoc (Ball p) (S r) Tick).isOpenEmbedding)
  test := by
    intro d s g x _
    let u := fun y => (ballDisk (g y).1.1,collarDisk ((g y).1.2,(g y).2))
    let v := fun y => (ballDisk (g y).1.1,edge (g y).1.2)
    have h := face_test P (fun t => freshIncl P (g t).1) x
    rw [show face P ∘ (fun t => freshIncl P (g t).1) = block A ∘ v
      from funext fun t => fresh_start P _] at h
    have hv := TraceCharts.handle_test (G := G) (x := x) (g := v)
      (Rounding.trace_legs A).2.injective (Rounding.leg_intersection A) (g x).1.1.property
    have hu := TraceCharts.handle_test (G := G) (x := x) (g := u)
      (Rounding.trace_legs A).2.injective (Rounding.leg_intersection A) (g x).1.1.property
    refine (and_congr (h.trans hv) Iff.rfl).trans (Iff.trans ?_
      (hu.symm.trans (P.traceAtlas _ d s (block A ∘ u) x rfl)))
    change (Atlas.Plot (fun y => ((g y).1.1.val,(g y).1.2.val)) x ∧
      Atlas.Plot (fun y => (g y).2.val) x) ↔
      Atlas.Plot (fun y => ((g y).1.1.val,(1-(g y).2.val) • (g y).1.2.val)) x
    rw [TraceCharts.plot_pair,TraceCharts.plot_pair,
      TraceCharts.plot_polar (fun y => (g y).1.2) (fun y => 1-(g y).2.val)
        (Eventually.of_forall fun y => sub_pos.mpr (g y).2.property.2),
      show Atlas.Plot (fun y => 1-(g y).2.val) x ↔ _ from
        TraceCharts.plot_affine true (fun y => (g y).2.val),and_assoc]

def Patch.restrict (B : Patch P) {V : Set B.Z} (ho : IsOpen V) : Patch P where
  Z := V
  j := B.j ∘ Subtype.val
  k := B.k ∘ Subtype.val
  source := B.source.comp ho.isOpenEmbedding_subtypeVal
  target := B.target.comp ho.isOpenEmbedding_subtypeVal
  test := fun s g x => B.test s (Subtype.val ∘ g) x

def Agrees (f : P.N × NN → Surgery.Trace A) (y : P.N) : Prop :=
  ∃ (B : Patch P) (v : B.Z), B.j v = (y,base) ∧
    ∀ᶠ w in 𝓝 v, f (B.j w) = B.k w

theorem of_patches (f : P.N × NN → Surgery.Trace A)
    (h0 : ∀ y, f (y,base) = face P y)
    (charts : ∀ y, Agrees (P := P) f y)
    {U : Set M} (ho : IsOpen U) (hc : bd M ⊆ U) (ha : Disjoint U (range A.a))
    (prod : ∀ (x : U) (s : Tick),
      f (oldIncl P ha x,nonneg s) = cylinder A (x.val,clock true s)) :
    Nonempty (LocalProduct P) := by
  have aux (y : P.N) :
      (∃ u ∈ 𝓝 (y,base), InjOn f u) ∧
      (∀ᶠ z in 𝓝 (y,base), map f (𝓝 z) = 𝓝 (f z)) ∧
      (∀ᶠ z in 𝓝 (y,base), z.1 ∉ bd P.N → localMatch P f z) := by
    obtain ⟨B,v,hv,he⟩ := charts y
    obtain ⟨V,hs,hV,hmem⟩ := mem_nhds_iff.mp he
    exact (B.restrict hV).local_properties f (funext fun w => hs w.property)
      y ⟨⟨v,hmem⟩,hv⟩
  refine ⟨⟨f,h0,fun y => (aux y).1,fun y => (aux y).2.1,fun y => (aux y).2.2,
    U,ho,hc,ha,?_⟩⟩
  intro y
  have ht : ∀ᶠ z in 𝓝 (y,base), z.2.val < 1 :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.eventually
      (gt_mem_nhds (show base.val < 1 from zero_lt_one))
  filter_upwards [ht] with z hz x hx
  let t : Tick := ⟨z.2.val,mem_Ici.mp z.2.property,hz⟩
  exact ⟨clock true t,rfl,(congrArg f (show z = (oldIncl P ha x,nonneg t) from Prod.ext hx rfl)).trans (prod x t)⟩

open LevelCharts (Band Ribbon Region Facts)
open Angles (Upper Wide ExtendsSmoothly)
open TraceCharts (Box Turns toWide)
open Atlas (Plot)

theorem facts (G : Germs A) (hf : Rounding.OutwardFree G)
    (hi : ∀ z, G.radial z ∈ M.model.interior M) : Facts G :=
  ⟨hf,hi,(Rounding.trace_legs A).1,(Rounding.trace_legs A).2,Rounding.outgoing_closed A,
   Rounding.leg_intersection A,by intro d s x f; exact Rounding.cylinder_cases G,
   fun h k => Rounding.corner_unique G h k,Rounding.corner_outgoing G hf⟩

variable {w : ℝ}

structure Sector (G : Germs A) (w : ℝ) where
  H : Facts G
  R : Ribbon G w
  raw : RingFace p r × Region w → Surgery.Trace A
  emb : IsOpenEmbedding raw
  relation : ∀ x, corner A G x.1 x.2.val (raw x)
  a : Upper ≃ₜ Wide
  turns : Turns a (3/2)
  forward : ExtendsSmoothly a
  backward : ExtendsSmoothly a.symm

theorem sector_exists (G : Germs A) (hf : Rounding.OutwardFree G)
    (hi : ∀ z, G.radial z ∈ M.model.interior M) (hw : 0 < w) (hs : w < G.width) :
    Nonempty (Sector G w) := by
  obtain ⟨j,hj,ej⟩ := Rounding.open_sector G hf w hw hs
  have h := facts G hf hi
  obtain ⟨i,ei,ri⟩ := LevelCharts.band_open h hw hs j hj ej
  obtain ⟨a,ha,hf',hi',_⟩ := TraceCharts.wide_map
  exact ⟨⟨h,⟨hw,hs,i,ei,ri⟩,j,hj,ej,a,ha,hf',hi'⟩⟩

variable (C : Sector G w)
abbrev Slice (w : ℝ) := ↥(Ioo (-w) w) × NN

def Sector.read (u : Region w) := C.a.symm (toWide u)

lemma Sector.raw_test {d : ℕ} {s : Set (SmoothManifolds.ModelData.Euclidean d)}
    (g : s → RingFace p r × Region w) (x : s) (cg : ContinuousAt g x) :
    charts P.W.presentation s (P.body ∘ C.raw ∘ g) x ↔
      Plot (fun y => ((g y).1.1.val,(g y).1.2.val)) x ∧
      Plot (fun y => (C.read (g y).2).val) x := by
  have eq (v : Region w) : (C.a (C.read v)).val = v.val :=
    congrArg Subtype.val (C.a.apply_symm_apply _)
  have hw (v : Region w) : Box G.width (C.a (C.read v)).val := by
    rw [eq]
    exact ⟨v.property.1.trans C.R.small,v.property.2.1.trans C.R.small⟩
  have hj : TraceCharts.CornerInj G := by
    intro z u v b t h k
    exact Rounding.corner_injective G ⟨abs_lt.mp h.1,abs_lt.mp h.2⟩
      ⟨abs_lt.mp k.1,abs_lt.mp k.2⟩
  have cr : Continuous C.read :=
    C.a.symm.continuous.comp (TraceCharts.wide_open w).continuous
  exact (P.traceAtlas _ d s (C.raw ∘ g) x rfl).symm.trans
    (TraceCharts.rim_plot (x := x) C.H.cyl.injective C.H.blk.injective C.H.meet
      (Rounding.attaching_plots A) (fun _ _ _ _ => Rounding.corner_unique G) hj
      C.H.free C.H.inside C.turns C.forward C.backward (z := fun y => (g y).1)
      (u := C.read ∘ Prod.snd ∘ g) (f := C.raw ∘ g) (fun y => hw (g y).2)
      (cr.continuousAt.comp cg.snd) (fun y => by
        simp only [Function.comp_apply,eq]; exact C.relation _))

def Sector.band (P : Presentation A G) (C : Sector G w) (z : Band p r w) :=
  P.level (C.R.i z)

lemma Sector.band_test (P : Presentation A G)
    {d : ℕ} {s : Set (SmoothManifolds.ModelData.Euclidean d)}
    (g : s → Band p r w) (x : s) :
    charts P.N.presentation s (C.band P ∘ g) x ↔
      Plot (fun y => ((g y).1.1.val,(g y).1.2.val)) x ∧ Plot (fun y => (g y).2.val) x := by
  refine (P.levelAtlas _ d s (C.R.i ∘ g) x rfl).symm.trans
    ((LevelCharts.band_plot (x := x) C.H C.R g).trans ?_)
  change Plot (fun y => ((g y).1.1.val,(g y).1.2.val,(g y).2.val)) x ↔ _
  rw [TraceCharts.plot_pair,TraceCharts.plot_pair,TraceCharts.plot_pair,and_assoc]

/-- The common domain can be arbitrarily thin in the depth direction. -/
structure SliceChart (C : Sector G w) where
  V : Set (Slice w)
  op : IsOpen V
  into : V → Region w
  emb : IsOpenEmbedding into
  test : ∀ {d : ℕ} (s : Set (SmoothManifolds.ModelData.Euclidean d))
    (g : s → V) (x : s), ContinuousAt g x →
    (Plot (fun y => (C.read (into (g y))).val) x ↔
      Plot (fun y => (g y).val.1.val) x ∧ Plot (fun y => (g y).val.2.val) x)

def rimPatch (P : Presentation A G) (C : Sector G w) (T : SliceChart C) : Patch P where
  Z := RingFace p r × T.V
  j := fun z => (C.band P (z.1,z.2.val.1),z.2.val.2)
  k := fun z => C.raw (z.1,T.into z.2)
  source := by
    have h : IsOpenEmbedding (C.band P) := P.level.isOpenEmbedding.comp C.R.emb
    exact (h.prodMap IsOpenEmbedding.id).comp
      ((Homeomorph.prodAssoc (RingFace p r) (↥(Ioo (-w) w)) NN).symm.isOpenEmbedding.comp
        (IsOpenEmbedding.id.prodMap T.op.isOpenEmbedding_subtypeVal))
  target := C.emb.comp (IsOpenEmbedding.id.prodMap T.emb)
  test := by
    intro d s g x _
    let a := fun y => ((g y).1,(g y).2.val.1)
    let b := fun y => ((g y).1,T.into (g y).2)
    have h₁ := C.band_test P a x
    have h₂ (cg : ContinuousAt g x) := C.raw_test (P := P) b x
      (cg.fst.prodMk_nhds (T.emb.continuous.continuousAt.comp cg.snd))
    have eq (cg : ContinuousAt g x) :
        (charts P.N.presentation s (C.band P ∘ a) x ∧ Plot (fun y => (g y).2.val.2.val) x) ↔
        charts P.W.presentation s (P.body ∘ C.raw ∘ b) x := by
      rw [h₁,h₂ cg]
      exact (and_assoc.trans (and_congr_right fun _ =>
        (T.test s (Prod.snd ∘ g) x cg.snd).symm))
    constructor
    · intro h
      have ht : Plot (fun y => (g y).2.val.2.val) x := h.2
      have cb : ContinuousAt a x :=
        (P.level.isEmbedding.comp C.R.emb.isEmbedding).continuousAt_iff.mpr h.1.1
      have cg : ContinuousAt g x := cb.fst.prodMk_nhds
        (IsEmbedding.subtypeVal.continuousAt_iff.mpr
          (cb.snd.prodMk_nhds (IsEmbedding.subtypeVal.continuousAt_iff.mpr ht.cont)))
      exact (eq cg).mp h
    · intro h
      have cg : ContinuousAt g x :=
        (P.body.isEmbedding.comp (C.emb.isEmbedding.comp
          (IsEmbedding.id.prodMap T.emb.isEmbedding))).continuousAt_iff.mpr h.1
      exact (eq cg).mpr h

def upperPoint (z : Slice w) : Upper := ⟨(z.1.val,z.2.val),z.2.property⟩

lemma upper_open (w : ℝ) : IsOpenEmbedding (@upperPoint w) := by
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal),?_⟩
  have e : range (@upperPoint w) = {u : Upper | u.val.1 ∈ Ioo (-w) w} := by
    ext u
    constructor
    · rintro ⟨z,rfl⟩
      exact z.1.property
    · exact fun h => ⟨(⟨u.val.1,h⟩,⟨u.val.2,u.property⟩),rfl⟩
  rw [e]
  exact isOpen_Ioo.preimage continuous_subtype_val.fst

lemma Sector.axis (x : Ioo (-w) w) :
    (C.a (upperPoint (x,base))).val = LevelCharts.bend x.val := by
  rcases le_total 0 x.val with h|h
  · rw [C.turns x.val 0 h ⟨le_rfl,Real.pi_pos.le⟩ _ (by simp [upperPoint,base,ray])]
    simp [LevelCharts.bend,ray,max_eq_left h,min_eq_right h]
  · rw [C.turns (-x.val) Real.pi (neg_nonneg.mpr h) ⟨Real.pi_pos.le,le_rfl⟩ _
      (by simp [upperPoint,base,ray]),LevelCharts.ray_end]
    simp [LevelCharts.bend,max_eq_right h,min_eq_left h]

def centerDomain (C : Sector G w) : Set (Slice w) :=
  {z | Box w (C.a (upperPoint z)).val}

lemma center_axis (C : Sector G w) (x : Ioo (-w) w) : (x,base) ∈ centerDomain C := by
  change Box w (C.a (upperPoint (x,base))).val
  rw [C.axis]
  rcases le_total 0 x.val with h|h
  · simp [Box,LevelCharts.bend,max_eq_left h,min_eq_right h,abs_of_nonneg h,x.property.2,C.R.pos]
  · simp [Box,LevelCharts.bend,max_eq_right h,min_eq_left h,abs_of_nonpos h,
      neg_lt.mpr x.property.1,C.R.pos]

def safe (A : Datum M p r) : Set M := (range A.a)ᶜ
lemma safe_open (A : Datum M p r) : IsOpen (safe A) := by
  letI : CompactSpace (D r) := by
    apply isCompact_iff_compactSpace.mp
    simpa only [Metric.closedBall,dist_zero_right] using! isCompact_closedBall (0 : V (r+1)) 1
  exact (isCompact_range A.embedding.continuous).isClosed.isOpen_compl

lemma safe_disjoint (A : Datum M p r) : Disjoint (safe A) (range A.a) := disjoint_compl_left

def outside (P : Presentation A G) := oldIncl P (safe_disjoint A)

lemma outside_start (P : Presentation A G) (x : safe A) :
    face P (outside P x) = cylinder A (x.val,1) := old_start P _ _

lemma outside_ne_fresh (P : Presentation A G) (x : safe A) (y : Ball p × S r) :
    outside P x ≠ freshIncl P y := by
  intro h
  have e := congrArg (face P) h
  rw [outside_start,fresh_start] at e
  exact TraceCharts.loose_not_cyl (Rounding.leg_intersection A)
    (a := (ballDisk y.1,edge y.2)) y.1.property e

def lipPoint (C : Sector G w) (z : RingFace p r) : Band p r w :=
  (z,⟨0,neg_lt_zero.mpr C.R.pos,C.R.pos⟩)

lemma band_start (P : Presentation A G) (C : Sector G w) (x : Band p r w) :
    face P (C.band P x) = outgoingMap A (C.R.i x) := by
  unfold face Sector.band
  rw [Homeomorph.symm_apply_apply]

lemma cover (P : Presentation A G) (C : Sector G w) (y : P.N) :
    y ∈ range (outside P) ∨ y ∈ range (freshIncl P) ∨
      ∃ z, C.band P (lipPoint C z) = y := by
  have lip (z : RingFace p r) (e : face P y = cylinder A (A.a (z.1,edge z.2),1)) :
      ∃ z, C.band P (lipPoint C z) = y := by
    refine ⟨z,face_inj P ?_⟩
    rw [band_start,e]
    exact LevelCharts.ribbon_zero C.R _ rfl C.H
  suffices y ∈ range (outside P) ∨ y ∈ range (freshIncl P) ∨
      ∃ z : RingFace p r, face P y = cylinder A (A.a (z.1,edge z.2),1) by
    exact this.imp_right (Or.imp_right fun ⟨z,hz⟩ => lip z hz)
  unfold face
  generalize he : P.level.symm y = b
  induction b using Quot.inductionOn with
  | _ b =>
    rcases b with u|⟨v,t⟩
    · by_cases hu : u.val ∈ range A.a
      · obtain ⟨z,ez⟩ := hu
        have hn : ‖z.2.val‖ = 1 :=
          z.2.property.eq_of_not_lt (fun h => u.property ⟨z,h,ez⟩)
        let a : S r := ⟨z.2.val,mem_sphere_zero_iff_norm.mpr hn⟩
        exact .inr (.inr ⟨(z.1,a),congrArg (fun m => cylinder A (m,1)) ez.symm⟩)
      · refine .inl ⟨⟨u.val,hu⟩,face_inj P ?_⟩
        rw [outside_start,face,he]
        rfl
    · rcases v.property.eq_or_lt with hv|hv
      · let a : S p := ⟨v.val,mem_sphere_zero_iff_norm.mpr hv⟩
        exact .inr (.inr ⟨(a,t),((C.H.meet _ (v,edge t)).mpr ⟨(a,edge t),rfl,rfl⟩).symm⟩)
      · refine .inr (.inl ⟨(⟨v.val,hv⟩,t),face_inj P ?_⟩)
        rw [fresh_start,face,he]
        rfl

def coreBand (P : Presentation A G) (C : Sector G w) (b : ℝ) :=
  C.band P '' {x | |x.2.val| ≤ b}

lemma core_closed (P : Presentation A G) (C : Sector G w) {b : ℝ} (hb : b < w) :
    IsClosed (coreBand P C b) := by
  let t : Icc (-b) b → Ioo (-w) w :=
    fun x => ⟨x.val,(neg_lt_neg hb).trans_le x.property.1,x.property.2.trans_lt hb⟩
  let j := Prod.map (id : RingFace p r → RingFace p r) t
  have eq : {x : Band p r w | |x.2.val| ≤ b} = range j := by
    ext x
    constructor
    · exact fun hx => ⟨(x.1,⟨x.2.val,abs_le.mp hx⟩),rfl⟩
    · rintro ⟨z,rfl⟩
      exact abs_le.mpr z.2.property
  unfold coreBand
  rw [eq,← range_comp]
  have hj : Continuous j := continuous_id.prodMap (continuous_subtype_val.subtype_mk _)
  exact (isCompact_range (P.level.continuous.comp (C.R.emb.continuous.comp hj))).isClosed

lemma band_interior (P : Presentation A G) (C : Sector G w) (H : Surgery.Rounding.Ends G P)
    (x : Band p r w) : C.band P x ∉ bd P.N := by
  rw [← face_side H,band_start]
  rintro ⟨⟨m,t⟩,hm,he⟩
  have no (v : M) (hv : v ∈ M.model.interior M)
      (e : cylinder A (m,t) = cylinder A (v,1)) : False := by
    have h : m = v := congrArg Prod.fst (C.H.cyl.injective e)
    subst v
    exact (M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp hv hm
  rcases lt_trichotomy x.2.val 0 with h|h|h
  · rw [LevelCharts.left_eq C.H C.R x h] at he
    exact TraceCharts.loose_not_cyl C.H.meet
      (a := (LevelCharts.leftDisk x,edge x.1.2)) (LevelCharts.left_val _ h C.R).2 he
  · rw [LevelCharts.ribbon_zero C.R _ h C.H] at he
    exact no _ (A.inside (mem_range_self _)) he
  · rw [LevelCharts.right_eq C.H C.R x h] at he
    exact no _ (C.H.inside _) he

structure Transition (C : Sector G w) extends SliceChart C where
  b : ℝ
  pos : 0 < b
  small : b < w
  axis : ∀ x, (x,base) ∈ V
  start : ∀ x, (into ⟨(x,base),axis x⟩).val = LevelCharts.bend x.val
  right : ∀ z : V, b < z.val.1.val → (into z).val = (z.val.1.val,z.val.2.val)
  left : ∀ z : V, z.val.1.val < -b → (into z).val = (-z.val.2.val,z.val.1.val)

def insideMap (P : Presentation A G) (C : Sector G w) (T : Transition C) :=
  rimPatch P C T.toSliceChart

variable (T : Transition C)

lemma rim_start (P : Presentation A G) (z : RingFace p r) (x : Ioo (-w) w) :
    C.raw (z,T.into ⟨(x,base),T.axis x⟩) = face P (C.band P (z,x)) := by
  rw [band_start]
  apply C.H.single (C.relation _)
  change corner A G z (T.into ⟨(x,base),T.axis x⟩).val _
  rw [T.start]
  exact C.R.relation (z,x)

lemma rim_right (P : Presentation A G) (z : RingFace p r) (u : T.V) (s : Tick)
    (hs : u.val.2 = nonneg s) (h : T.b < u.val.1.val) :
    ∃ x : safe A, C.band P (z,u.val.1) = outside P x ∧
      C.raw (z,T.into u) = cylinder A (x.val,clock true s) := by
  let y : Band p r w := (z,u.val.1)
  have hp : 0 < y.2.val := T.pos.trans h
  let a := LevelCharts.widen C.R y
  refine ⟨⟨G.radial a,C.H.free a hp⟩,face_inj P ?_,?_⟩
  · rw [outside_start,band_start]
    exact LevelCharts.right_eq C.H C.R y hp
  · apply C.H.single (C.relation _)
    change corner A G z (T.into u).val _
    rw [T.right u h]
    exact .inl ⟨a.2,clock true s,rfl,by rw [hs]; rfl,rfl⟩

lemma rim_left (P : Presentation A G) (z : RingFace p r) (u : T.V) (s : Tick)
    (hs : u.val.2 = nonneg s) (h : u.val.1.val < -T.b) :
    ∃ x : Ball p × S r, C.band P (z,u.val.1) = freshIncl P x ∧
      C.raw (z,T.into u) = block A (ballDisk x.1,collarDisk (x.2,s)) := by
  let y : Band p r w := (z,u.val.1)
  have hn : y.2.val < 0 := h.trans (neg_lt_zero.mpr T.pos)
  have hv := LevelCharts.left_val y hn C.R
  refine ⟨(⟨_,hv.2⟩,z.2),face_inj P ?_,?_⟩
  · rw [fresh_start,band_start]
    exact LevelCharts.left_eq C.H C.R y hn
  · apply C.H.single (C.relation _)
    change corner A G z (T.into u).val _
    rw [T.left u h]
    exact .inr ⟨(LevelCharts.leftDisk y,collarDisk (z.2,s)),hv.1,
      by rw [hs]; simp [collarDisk,nonneg,sub_eq_add_neg],rfl⟩

open scoped Classical in
def choosePatch (B : Patch P) (f : P.N × NN → Surgery.Trace A) (z : P.N × NN) :=
  if h : z ∈ range B.j then B.k h.choose else f z

lemma choose_in (B : Patch P) (f : P.N × NN → Surgery.Trace A) (v : B.Z) :
    choosePatch B f (B.j v) = B.k v := by
  unfold choosePatch
  split
  · next h => exact congrArg B.k (B.source.injective h.choose_spec)
  · next h => exact False.elim (h (mem_range_self _))

lemma choose_out (B : Patch P) (f : P.N × NN → Surgery.Trace A) (z : P.N × NN)
    (h : ∀ v, B.j v = z → B.k v = f z) : choosePatch B f z = f z := by
  unfold choosePatch
  split
  · next e => exact h _ e.choose_spec
  · rfl

def ordinary (H : Surgery.Rounding.Ends G P) :=
  choosePatch (cylinderPatch H (safe_open A) (safe_disjoint A))
    (choosePatch (handlePatch P) (fun z => face P z.1))

lemma ordinary_old (H : Surgery.Rounding.Ends G P) (x : safe A) (s : Tick) :
    ordinary H (outside P x,nonneg s) = cylinder A (x.val,clock true s) :=
  choose_in (cylinderPatch H (safe_open A) (safe_disjoint A)) _ (x,s)

lemma ordinary_new (H : Surgery.Rounding.Ends G P) (x : Ball p × S r) (s : Tick) :
    ordinary H (freshIncl P x,nonneg s) = block A (ballDisk x.1,collarDisk (x.2,s)) := by
  unfold ordinary
  refine (choose_out _ _ _ ?_).trans (choose_in (handlePatch P) _ (x,s))
  intro v e
  exact False.elim (outside_ne_fresh P v.1 x (congrArg Prod.fst e))

/-- Give the rim chart priority. Outside the closed central band both
sides of the rim chart agree exactly with the ordinary product formulas. -/
def merged (H : Surgery.Rounding.Ends G P) (T : Transition C) :=
  choosePatch (insideMap P C T) (ordinary H)

lemma merged_in (H : Surgery.Rounding.Ends G P) (z : RingFace p r) (u : T.V) :
    merged C H T (C.band P (z,u.val.1),u.val.2) = C.raw (z,T.into u) :=
  choose_in (insideMap P C T) (ordinary H) (z,u)

lemma merged_out (H : Surgery.Rounding.Ends G P) (y : P.N) (s : Tick)
    (hy : y ∉ coreBand P C T.b) :
    merged C H T (y,nonneg s) = ordinary H (y,nonneg s) := by
  apply choose_out
  rintro ⟨z,u⟩ e
  change (C.band P (z,u.val.1),u.val.2) = (y,nonneg s) at e
  obtain ⟨rfl,hs⟩ := Prod.mk.inj e
  have hn : T.b < |u.val.1.val| := lt_of_not_ge fun h => hy ⟨(z,u.val.1),h,rfl⟩
  change C.raw (z,T.into u) = _
  rcases lt_abs.mp hn with h|h
  · obtain ⟨x,hx,hk⟩ := rim_right C T P z u s hs h
    rw [hx,hk,ordinary_old]
  · obtain ⟨x,hx,hk⟩ := rim_left C T P z u s hs (lt_neg.mpr h)
    rw [hx,hk,ordinary_new]

def zeroTick : Tick := ⟨0,le_rfl,zero_lt_one⟩

theorem merged_charts (H : Surgery.Rounding.Ends G P) (y : P.N) :
    merged C H T (y,base) = face P y ∧ Agrees (P := P) (merged C H T) y := by
  by_cases hy : y ∈ range (C.band P)
  · obtain ⟨⟨z,x⟩,rfl⟩ := hy
    let u : T.V := ⟨(x,base),T.axis x⟩
    exact ⟨(merged_in C T H z u).trans (rim_start C T P z x),
      insideMap P C T,(z,u),rfl,Eventually.of_forall fun v => merged_in C T H v.1 v.2⟩
  have hc : y ∉ coreBand P C T.b := fun ⟨x,_,e⟩ => hy ⟨x,e⟩
  have op := (core_closed P C T.small).isOpen_compl
  have hz : merged C H T (y,base) = ordinary H (y,nonneg zeroTick) :=
    merged_out C T H y zeroTick hc
  rcases cover P C y with ⟨x,rfl⟩|⟨x,rfl⟩|⟨z,hz'⟩
  · constructor
    · rw [hz,ordinary_old,outside_start]
      exact congrArg (fun t => cylinder A (x.val,t))
        (Subtype.ext (by simp [clock,TraceCharts.depth,zeroTick]))
    · let B := cylinderPatch H (safe_open A) (safe_disjoint A)
      refine ⟨B,(x,zeroTick),rfl,?_⟩
      have c : Continuous (fun z : safe A × Tick => outside P z.1) :=
        (old_open P (safe_open A) (safe_disjoint A)).continuous.comp continuous_fst
      filter_upwards [c.continuousAt (op.mem_nhds hc)] with v hv
      exact (merged_out C T H _ v.2 hv).trans (ordinary_old H v.1 v.2)
  · constructor
    · rw [hz,ordinary_new,fresh_start]
      have e : collarDisk (x.2,zeroTick) = edge x.2 := by
        apply Subtype.ext
        simp [collarDisk,zeroTick,edge]
      rw [e]
    · refine ⟨handlePatch P,(x,zeroTick),rfl,?_⟩
      have c : Continuous (fun z : (Ball p × S r) × Tick => freshIncl P z.1) :=
        (fresh_open P).continuous.comp continuous_fst
      filter_upwards [c.continuousAt (op.mem_nhds hc)] with v hv
      exact (merged_out C T H _ v.2 hv).trans (ordinary_new H v.1 v.2)
  · exact False.elim (hy ⟨_,hz'⟩)

include C T in
theorem local_of_transition (H : Surgery.Rounding.Ends G P) :
    Nonempty (LocalProduct P) := by
  let U := (outside P) ⁻¹' (coreBand P C T.b)ᶜ
  have hU : IsOpen U := (core_closed P C T.small).isOpen_compl.preimage
    (old_open P (safe_open A) (safe_disjoint A)).continuous
  let W := Subtype.val '' U
  have hw : IsOpen W := (safe_open A).isOpenEmbedding_subtypeVal.isOpenMap U hU
  have ha : Disjoint W (range A.a) := by
    rw [disjoint_left]
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hc : bd M ⊆ W := by
    intro x hx
    have h : x ∈ safe A := fun he =>
      (M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp (A.inside he) hx
    refine ⟨⟨x,h⟩,?_,rfl⟩
    have hb := (old_boundary H (safe_disjoint A) ⟨x,h⟩).mpr hx
    rintro ⟨z,_,hz⟩
    exact band_interior P C H z (hz.symm ▸ (show outside P ⟨x,h⟩ ∈ bd P.N from hb))
  refine of_patches (merged C H T) (fun y => (merged_charts C T H y).1)
    (fun y => (merged_charts C T H y).2) hw hc ha ?_
  rintro ⟨_,x,hx,rfl⟩ s
  exact (merged_out C T H (outside P x) s hx).trans (ordinary_old H x s)

theorem existence_of_transition
    (build : ∀ {M : Geometry.Space} {p r : ℕ} {A : Datum M p r} {G : Germs A}
      {w : ℝ} (C : Sector G w), Nonempty (Transition C)) : existence := by
  apply existence_of_local
  intro M _ p r A G hf hi P H
  obtain ⟨w,hw,hg⟩ := exists_between G.small.1
  obtain ⟨C⟩ := sector_exists G hf hi hw hg
  obtain ⟨T⟩ := build C
  exact local_of_transition C T H
open scoped Real

namespace Polar
open private z rot c angle reprZ zray smoothRot smoothZ turn turn_ray from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RoundingAngles

def rate (b r : ℝ) := 1 - Real.smoothTransition (2*r/b - 1) / 3

lemma rate_bounds (b r : ℝ) : 2/3 ≤ rate b r ∧ rate b r ≤ 1 := by
  unfold rate
  constructor <;> linarith [Real.smoothTransition.nonneg (2*r/b-1),
    Real.smoothTransition.le_one (2*r/b-1)]

lemma rate_large {b r : ℝ} (hb : 0 < b) (hr : b ≤ r) : rate b r = 2/3 := by
  unfold rate
  rw [Real.smoothTransition.one_of_one_le (by
    have : (2:ℝ) ≤ 2*r/b := (le_div_iff₀ hb).mpr (by linarith)
    linarith)]
  norm_num

def mult (b : ℝ) (inv : Bool) (r : ℝ) :=
  if inv then (rate b r)⁻¹ else rate b r

lemma bounds (b : ℝ) (i : Bool) (r : ℝ) :
    0 < mult b i r ∧ mult b i r ≤ 3/2 := by
  obtain ⟨h,k⟩ := rate_bounds b r
  have hp : 0 < rate b r := by linarith
  cases i
  · exact ⟨hp,by change rate b r ≤ _; linarith⟩
  · exact ⟨inv_pos.mpr hp,(inv_le_iff_one_le_mul₀ hp).mpr (by linarith)⟩

lemma mult_cancel (b : ℝ) (i : Bool) (r t : ℝ) :
    mult b (!i) r * (mult b i r * t) = t := by
  have hp : rate b r ≠ 0 := (bounds b false r).1.ne'
  cases i
  · exact inv_mul_cancel_left₀ hp t
  · exact mul_inv_cancel_left₀ hp t

def flipX (i : Bool) (u : Plane) : Plane := (if i then -u.1 else u.1,u.2)
lemma twice (i : Bool) (u : Plane) : flipX i (flipX i u) = u := by
  cases i <;> simp [flipX]

def scale (b : ℝ) (inv : Bool) (u : Plane) := turn (mult b inv ‖z u‖) u

lemma norm_ray {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖z (ray r t)‖ = r := by
  rw [zray,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_of_nonneg hr]

lemma scale_ray (b : ℝ) (inv : Bool) {r t : ℝ} (hr : 0 ≤ r) (ht : t ∈ Icc 0 π) :
    scale b inv (ray r t) = ray r (mult b inv r * t) := by
  rw [scale,norm_ray hr,turn_ray _ hr ⟨ht.1,by linarith [ht.2,Real.pi_pos]⟩]

lemma patch_mem {u : Plane} (hx : 0 < u.1) (hy : 0 ≤ u.2) :
    rot u ∈ Complex.slitPlane := by
  have hp : z u ≠ 0 := fun e => hx.ne' (congrArg Complex.re e)
  have ha : (z u).arg ∈ Icc 0 (3 * π / 2) :=
    ⟨Complex.arg_nonneg_iff.mpr hy,by linarith [Complex.arg_le_pi (z u),Real.pi_pos]⟩
  have h : rot u ∈ Complex.slitPlane := by
    have k := (angle (norm_pos_iff.mpr hp) ha).2
    rwa [← reprZ u] at k
  exact h

lemma smooth_scale (b : ℝ) (i : Bool) {u : Plane} (hp : z u ≠ 0)
    (h : rot u ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ (scale b i) u := by
  have hl : ContDiffAt ℝ ∞ (fun v => Complex.log (rot v)) u :=
    ((Complex.contDiffAt_log h).restrict_scalars ℝ).comp u smoothRot.contDiffAt
  have hc : ContDiffAt ℝ ∞ (fun v => (rot v).arg) u := by
    simp_rw [← Complex.log_im]
    exact Complex.imCLM.contDiff.contDiffAt.comp u hl
  have hr := smoothZ.contDiffAt.norm ℂ hp
  have hk : ContDiffAt ℝ ∞ (fun v => rate b ‖z v‖) u := by
    unfold rate
    have : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    fun_prop
  have hm : ContDiffAt ℝ ∞ (fun v => mult b i ‖z v‖) u := by
    cases i
    · exact hk
    · exact hk.inv (bounds b false _).1.ne'
  unfold scale turn ray
  fun_prop

def side (u : Plane) : Bool := decide (u.1 < 0)

/-- Reflect the negative ray onto the positive one before scaling angles.
The sign choice becomes irrelevant in the disk where the rate is one. -/
def changeAngle (b : ℝ) (i : Bool) (u : Plane) :=
  flipX (side u) (scale b i (flipX (side u) u))

lemma polar (u : Upper) :
    ∃ r t : ℝ, 0 ≤ r ∧ t ∈ Icc 0 (π/2) ∧ flipX (side u.val) u.val = ray r t := by
  let v := flipX (side u.val) u.val
  have hx : 0 ≤ v.1 := by
    simp only [v,flipX,side,decide_eq_true_eq]
    split <;> linarith
  exact ⟨_,_,norm_nonneg _,⟨Complex.arg_nonneg_iff.mpr u.property,
    Complex.arg_le_pi_div_two_iff.mpr (.inl hx)⟩,reprZ v⟩

lemma scaled_angle (b : ℝ) (i : Bool) {r t : ℝ} (h : t ∈ Icc 0 (π/2)) :
    mult b i r * t ∈ Icc 0 π := by
  obtain ⟨hp,hl⟩ := bounds b i r
  exact ⟨mul_nonneg hp.le h.1,(mul_le_mul_of_nonneg_right hl h.1).trans
    (by linarith [h.2,Real.pi_pos])⟩

lemma angle_nonneg (b : ℝ) (i : Bool) (u : Upper) : 0 ≤ (changeAngle b i u.val).2 := by
  obtain ⟨r,t,hr,ht,he⟩ := polar u
  have h := scaled_angle b i (r := r) ht
  rw [changeAngle,he,scale_ray _ _ hr ⟨ht.1,by linarith [ht.2,Real.pi_pos]⟩]
  exact mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2)

def adjust (b : ℝ) (i : Bool) (u : Upper) : Upper :=
  ⟨changeAngle b i u.val,angle_nonneg b i u⟩

lemma axis_fixed (b : ℝ) (i : Bool) (u : Upper) (h : u.val.2 = 0) : adjust b i u = u := by
  have he : flipX (side u.val) u.val = ray |u.val.1| 0 := by
    simp only [flipX,side,decide_eq_true_eq,ray,Real.cos_zero,Real.sin_zero,mul_one,mul_zero,h]
    split
    · next ht => rw [abs_of_neg ht]
    · next ht => rw [abs_of_nonneg (not_lt.mp ht)]
  apply Subtype.ext
  change changeAngle b i u.val = u.val
  rw [changeAngle,he,scale_ray _ _ (abs_nonneg _) ⟨le_rfl,Real.pi_pos.le⟩,mul_zero,← he,twice]

lemma adjust_small {b : ℝ} (hb : 0 < b) (i : Bool) (u : Upper)
    (h : ‖z u.val‖ < b/2) : adjust b i u = u := by
  obtain ⟨r,t,hr,ht,he⟩ := polar u
  have hn : ‖z (flipX (side u.val) u.val)‖ = ‖z u.val‖ := by
    simp only [Complex.norm_def,Complex.normSq_apply,z,flipX]
    split <;> ring_nf
  rw [he,norm_ray hr] at hn
  have hk : rate b r = 1 := by
    unfold rate
    rw [Real.smoothTransition.zero_of_nonpos (by
      have := (div_le_iff₀ hb).mpr (show 2*r ≤ 1*b by linarith)
      linarith),zero_div,sub_zero]
  have hm : mult b i r = 1 := by cases i <;> simp [mult,hk]
  apply Subtype.ext
  change changeAngle b i u.val = u.val
  rw [changeAngle,he,scale_ray _ _ hr ⟨ht.1,by linarith [ht.2,Real.pi_pos]⟩,
    hm,one_mul,← he,twice]

def SmoothAt (f : Upper → Upper) (u : Upper) : Prop :=
  ∃ (U : Set Plane) (g : Plane → Plane), IsOpen U ∧ u.val ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
    ∀ᶠ v in 𝓝 u, g v.val = (f v).val

lemma SmoothAt.cont {f : Upper → Upper} {u : Upper} (h : SmoothAt f u) :
    ContinuousAt f u := by
  obtain ⟨U,g,ho,hu,hd,he⟩ := h
  apply IsEmbedding.subtypeVal.continuousAt_iff.mpr
  exact ((hd.continuousOn.continuousAt (ho.mem_nhds hu)).comp
    continuous_subtype_val.continuousAt).congr he

lemma smooth_open (f : Upper → Upper) : IsOpen {u | SmoothAt f u} := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨U,g,ho,hu,hd,he⟩
  filter_upwards [continuous_subtype_val.continuousAt (ho.mem_nhds hu),
    eventually_eventually_nhds.mpr he] with v hv ev
  exact ⟨U,g,ho,hv,hd,ev⟩

lemma flip_smooth (i : Bool) : ContDiff ℝ ∞ (flipX i) := by
  unfold flipX; cases i <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

lemma side_near (u : Upper) (hx : u.val.1 ≠ 0) : ∀ᶠ v in 𝓝 u, side v.val = side u.val := by
  have hc : ContinuousAt (fun v : Upper => v.val.1) u :=
    continuous_subtype_val.fst.continuousAt
  rcases hx.lt_or_gt with h|h
  · filter_upwards [hc.eventually (gt_mem_nhds h)] with v hv
    simp [side,h,show v.val.1 < 0 from hv]
  · filter_upwards [hc.eventually (lt_mem_nhds h)] with v hv
    simp [side,h.not_gt,(show 0 < v.val.1 from hv).not_gt]

lemma smooth_axis {b : ℝ} (hb : 0 < b) (i : Bool) (u : Upper) (hu : u.val.2 = 0) :
    SmoothAt (adjust b i) u := by
  by_cases hx : u.val.1 = 0
  · have hn : ‖z u.val‖ < b/2 := by
      rw [show z u.val = 0 from Complex.ext hx hu,norm_zero]
      linarith
    refine ⟨univ,id,isOpen_univ,trivial,contDiff_id.contDiffOn,?_⟩
    filter_upwards [((smoothZ.continuous.comp continuous_subtype_val).norm.continuousAt
      (gt_mem_nhds hn))] with v hv
    exact congrArg Subtype.val (adjust_small hb i v hv).symm
  let k := side u.val
  have hp : 0 < (flipX k u.val).1 := by
    simp only [flipX,k,side,decide_eq_true_eq]
    split <;> grind
  let U := {v | z (flipX k v) ≠ 0 ∧ rot (flipX k v) ∈ Complex.slitPlane}
  have ho : IsOpen U := (isOpen_ne_fun (smoothZ.continuous.comp (flip_smooth k).continuous)
    continuous_const).inter (Complex.isOpen_slitPlane.preimage
      (smoothRot.continuous.comp (flip_smooth k).continuous))
  refine ⟨U,fun v => flipX k (scale b i (flipX k v)),ho,
    ⟨fun e => hp.ne' (congrArg Complex.re e),patch_mem hp u.property⟩,?_,?_⟩
  · intro v hv
    exact ((flip_smooth k).contDiffAt.comp v
      ((smooth_scale b i hv.1 hv.2).comp v (flip_smooth k).contDiffAt)).contDiffWithinAt
  · filter_upwards [side_near u hx] with v hv
    simp only [adjust,changeAngle,hv,k]

lemma cancel_side (b : ℝ) (i : Bool) (u : Upper)
    (hs : side (adjust b i u).val = side u.val) :
    adjust b (!i) (adjust b i u) = u := by
  obtain ⟨r,t,hr,ht,he⟩ := polar u
  apply Subtype.ext
  change changeAngle b (!i) (adjust b i u).val = u.val
  rw [changeAngle,hs]
  change flipX _ (scale _ _ (flipX _ (changeAngle b i u.val))) = _
  rw [changeAngle,twice,he,scale_ray _ _ hr ⟨ht.1,by linarith [ht.2,Real.pi_pos]⟩,
    scale_ray _ _ hr (scaled_angle b i ht),mult_cancel,← he,twice]

lemma cancel_near {b : ℝ} (hb : 0 < b) (i : Bool) (u : Upper) (hu : u.val.2 = 0) :
    ∀ᶠ v in 𝓝 u, adjust b (!i) (adjust b i v) = v := by
  apply Eventually.mono _ (fun v => cancel_side b i v)
  by_cases hx : u.val.1 = 0
  · have hn : ‖z u.val‖ < b/2 := by
      rw [show z u.val = 0 from Complex.ext hx hu,norm_zero]
      linarith
    filter_upwards [((smoothZ.continuous.comp continuous_subtype_val).norm.continuousAt
      (gt_mem_nhds hn))] with v hv
    rw [adjust_small hb i v hv]
  have hc : Tendsto (adjust b i) (𝓝 u) (𝓝 u) := by
    simpa only [ContinuousAt,axis_fixed b i u hu] using (smooth_axis hb i u hu).cont
  filter_upwards [hc.eventually (side_near u hx),side_near u hx] with v hv h
  exact hv.trans h.symm

/-- The adjusted angle need only give local coordinates near the horizontal
axis. The reciprocal rate gives the inverse there since radius is fixed. -/
def Good (b : ℝ) (u : Upper) : Prop :=
  SmoothAt (adjust b false) u ∧ SmoothAt (adjust b true) (adjust b false u) ∧
  adjust b true (adjust b false u) = u ∧
  ∀ᶠ v in 𝓝 (adjust b false u), adjust b false (adjust b true v) = v

lemma good_axis {b : ℝ} (hb : 0 < b) (u : Upper) (hu : u.val.2 = 0) :
    u ∈ interior {x | Good b x} := by
  have hs := smooth_axis hb false u hu
  have hc : Tendsto (adjust b false) (𝓝 u) (𝓝 u) := by
    simpa only [ContinuousAt,axis_fixed b false u hu] using hs.cont
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [(smooth_open _).mem_nhds hs, hc ((smooth_open _).mem_nhds
    (smooth_axis hb true u hu)),cancel_near hb false u hu,
    hc.eventually (eventually_eventually_nhds.mpr (cancel_near hb true u hu))]
    with v hf hg he hk
  exact ⟨hf,hg,he,hk⟩

lemma Good.map_eq {b : ℝ} {u : Upper} (h : Good b u) :
    map (adjust b false) (𝓝 u) = 𝓝 (adjust b false u) := by
  apply le_antisymm h.1.cont
  have hc := h.2.1.cont
  rw [ContinuousAt,h.2.2.1] at hc
  have ht := Filter.map_mono (m := adjust b false) hc
  rw [map_map,Filter.map_congr (show adjust b false ∘ adjust b true =ᶠ[𝓝 (adjust b false u)] id
    from h.2.2.2),Filter.map_id] at ht
  exact ht

variable (a : Upper ≃ₜ Wide)
def AngleLaw := ∀ r t : ℝ, 0 ≤ r → t ∈ Icc 0 π → ∀ u : Upper,
    u.val = ray r t → (a u).val = ray r (3/2*t)

lemma product_angle (ha : AngleLaw a) {b : ℝ} (hb : 0 < b) (u : Upper)
    (h : b < |u.val.1|) :
    (a (adjust b false u)).val =
      if u.val.1 < 0 then (-u.val.2,u.val.1) else u.val := by
  obtain ⟨r,t,hr,ht,he⟩ := polar u
  have hrb : b ≤ r := by
    have e : |u.val.1| = r * Real.cos t := by
      have h1 := congrArg Prod.fst he
      simp only [flipX,side,decide_eq_true_eq,ray] at h1
      split at h1
      · next hx => rwa [abs_of_neg hx]
      · next hx => rwa [abs_of_nonneg (not_lt.mp hx)]
    rw [e] at h
    exact h.le.trans (mul_le_of_le_one_right hr (Real.cos_le_one t))
  have hm : mult b false r = 2/3 := rate_large hb hrb
  have ha' : (adjust b false u).val = flipX (side u.val) (ray r (2/3*t)) := by
    change changeAngle b false u.val = _
    rw [changeAngle,he,scale_ray _ _ hr ⟨ht.1,by linarith [ht.2,Real.pi_pos]⟩,hm]
  split
  · next hx =>
    have hs : side u.val = true := by simp [side,hx]
    rw [hs] at he ha'
    have hv : (adjust b false u).val = ray r (π - 2/3*t) := by
      rw [ha']
      simp [ray,flipX,Real.cos_pi_sub,Real.sin_pi_sub]
    rw [ha _ _ hr ⟨by linarith [ht.2,Real.pi_pos],by linarith [ht.1]⟩ _ hv,
      show (3:ℝ)/2 * (π - 2/3*t) = π + (π/2 - t) by ring]
    have e := congrArg (flipX true) he
    rw [twice] at e
    rw [e]
    simp [ray,flipX,Real.cos_add,Real.sin_add,Real.sin_pi_div_two_sub,Real.cos_pi_div_two_sub]
  · next hx =>
    have hs : side u.val = false := by simp [side,hx]
    rw [hs] at he ha'
    rw [ha r (2/3*t) hr ⟨by linarith [ht.1],by linarith [ht.2,Real.pi_pos]⟩ _ ha',
      show (3:ℝ)/2 * (2/3*t) = t by ring]
    exact he.symm

end Polar

open Polar

def window (C : Sector G w) (b : ℝ) : Set (Slice w) :=
  interior {z | Good b (upperPoint z) ∧
    Box w (C.a (adjust b false (upperPoint z))).val}

lemma window_axis {b : ℝ} (hb : 0 < b) (x : Ioo (-w) w) :
    (x,base) ∈ window C b := by
  let u := upperPoint (x,base)
  have hu : u.val.2 = 0 := rfl
  have ha : ContinuousAt (adjust b false) (upperPoint (x,base)) :=
    (smooth_axis hb false u hu).cont
  have hp : ContinuousAt (adjust b false ∘ upperPoint) (x,base) :=
    ha.comp (upper_open w).continuous.continuousAt
  have hc : ContinuousAt (fun z : Slice w => (C.a (adjust b false (upperPoint z))).val)
      (x,base) := continuous_subtype_val.continuousAt.comp
    (C.a.continuous.continuousAt.comp hp)
  have hbox : Box w (C.a (adjust b false u)).val := by
    rw [axis_fixed b false u hu]
    exact center_axis C x
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(upper_open w).continuous.continuousAt
    (mem_interior_iff_mem_nhds.mp (good_axis hb u hu)),
    hc.fst.abs.eventually (gt_mem_nhds hbox.1),hc.snd.abs.eventually (gt_mem_nhds hbox.2)]
    with z hg h₁ h₂
  exact ⟨hg,h₁,h₂⟩

variable {b : ℝ}

lemma window_good (z : window C b) : Good b (upperPoint z.val) :=
  (show Good b (upperPoint z.val) ∧ Box w (C.a (adjust b false (upperPoint z.val))).val from
    interior_subset (s := {v : Slice w | Good b (upperPoint v) ∧
      Box w (C.a (adjust b false (upperPoint v))).val}) (a := z.val) z.property).1

def adjusted (z : window C b) := adjust b false (upperPoint z.val)

lemma adjusted_open (C : Sector G w) (b : ℝ) : IsOpenEmbedding (adjusted C (b := b)) := by
  let j := (upperPoint (w := w)) ∘ (Subtype.val : window C b → _)
  have hj : IsOpenEmbedding j := (upper_open w).comp isOpen_interior.isOpenEmbedding_subtypeVal
  have he (z : window C b) : map (adjusted C) (𝓝 z) = 𝓝 (adjusted C z) := by
    change map (adjust b false ∘ j) _ = _
    rw [← map_map,hj.map_nhds_eq]
    exact (window_good C z).map_eq
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr fun z => (he z).le) _
    (isOpenMap_iff_nhds_le.mpr fun z => (he z).ge)
  intro x y h
  exact hj.injective ((window_good C x).2.2.1.symm.trans
    ((congrArg (adjust b true) h).trans (window_good C y).2.2.1))

def intoSector (z : window C b) : Region w :=
  let h : Good b (upperPoint z.val) ∧ Box w (C.a (adjusted C z)).val :=
    interior_subset (s := {v : Slice w | Good b (upperPoint v) ∧
      Box w (C.a (adjust b false (upperPoint v))).val}) (a := z.val) z.property
  ⟨(C.a (adjusted C z)).val,h.2.1,h.2.2,(C.a (adjusted C z)).property⟩

lemma smooth_plot {d : ℕ} {s : Set (SmoothManifolds.ModelData.Euclidean d)}
    {x : s} {f : Upper → Upper} {g : s → Upper} (hf : SmoothAt f (g x))
    (hg : Plot (fun y => (g y).val) x) : Plot (fun y => (f (g y)).val) x := by
  obtain ⟨U,F,ho,hu,hd,he⟩ := hf
  have hc : ContinuousAt g x := IsEmbedding.subtypeVal.continuousAt_iff.mpr hg.cont
  exact hg.comp ho hu hd (hc.eventually he)

def interpolation (C : Sector G w) {b : ℝ} (hb : 0 < b) (hw : b < w) :
    Transition C where
  V := window C b
  op := isOpen_interior
  into := intoSector C
  emb := IsOpenEmbedding.of_comp _ (TraceCharts.wide_open w)
    (C.a.isOpenEmbedding.comp (adjusted_open C b))
  test := by
    intro d s g x _
    let u := fun y => upperPoint (g y).val
    change Plot (fun y => (C.a.symm (C.a (adjust b false (u y)))).val) x ↔ _
    simp only [Homeomorph.symm_apply_apply]
    refine Iff.trans ?_ (TraceCharts.plot_pair (fun y => (u y).val))
    have h := window_good C (g x)
    constructor
    · intro hp
      have ht := smooth_plot (g := adjust b false ∘ u) (x := x) h.2.1 hp
      exact TraceCharts.plot_congr ht (Eventually.of_forall fun y =>
        congrArg Subtype.val (window_good C (g y)).2.2.1)
    · exact smooth_plot (g := u) h.1
  b := b
  pos := hb
  small := hw
  axis := window_axis C hb
  start := by
    intro x
    change (C.a (adjust b false (upperPoint (x,base)))).val = _
    rw [axis_fixed _ _ _ rfl,C.axis]
  right := by
    intro z hz
    have h : 0 < z.val.1.val := hb.trans hz
    have e := product_angle C.a C.turns hb (upperPoint z.val)
      (by change b < |z.val.1.val|; rwa [abs_of_pos h])
    rw [if_neg (show ¬(upperPoint z.val).val.1 < 0 from h.not_gt)] at e
    exact e
  left := by
    intro z hz
    have h := hz.trans (neg_lt_zero.mpr hb)
    have e := product_angle C.a C.turns hb (upperPoint z.val)
      (by change b < |z.val.1.val|; rw [abs_of_neg h]; linarith)
    rw [if_pos (show (upperPoint z.val).val.1 < 0 from h)] at e
    exact e

/-- Product collar on the outgoing end, with cylinder time unchanged
near the original boundary. -/
theorem exists_collar : existence := by
  apply existence_of_transition
  intro M p r A G w C
  obtain ⟨b,hb,hw⟩ := exists_between C.R.pos
  exact ⟨interpolation C hb hw⟩

end IndexGeometry.TOP08.SurgeryTopCollar
