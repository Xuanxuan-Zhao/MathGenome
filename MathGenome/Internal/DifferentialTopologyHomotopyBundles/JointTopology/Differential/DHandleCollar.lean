import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DHandleCollar
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHandleField
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSlabFlow
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.BoundaryRegularLevels
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.SmoothHandle
open SmoothManifolds ModelData HandleData HandleBlock Set Topology Filter
  TangentBundleData VectorFieldData MaximalFlowData Absorption
open scoped ContDiff
universe u
set_option maxHeartbeats 800000
namespace Tube
open private height reverseTime hitLeast times from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSlabFlow

variable {m n l : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold n a M} {T : Manifold m b N} {X : Body.{u} l}
abbrev Good (X : Body.{u} l) (S : Manifold n a M) (g : X.X → M) (x : X.X) :=
  ManifoldContDiffAt (⊤ : ℕ∞) X.smooth.smoothStructure.val S.smoothStructure.val g x

lemma goodIff (g : X.X → M) (x : X.X) :
    Good X S g x ↔ ∀ c ∈ X.smooth.smoothStructure.val, x ∈ c.source →
      charts S (ModelData.modelSet l X.kind) (g ∘ c.symm) (c x) := by
  constructor
  · intro h c hc hx
    have he := c.symm.continuousAt (c.map_source hx)
    refine ⟨ContinuousAt.comp (by simpa [c.left_inv hx] using h.1) he,?_⟩
    intro e he' hy
    simp only [Function.comp_apply,c.left_inv hx] at hy
    obtain ⟨U,o,m,F,s,eq⟩ := h.2 c hc e he' hx hy
    refine ⟨U,o,m,F,s,?_⟩
    filter_upwards [c.open_target.mem_nhds (c.map_source hx),
      (show Tendsto c.symm (𝓝 (c x)) (𝓝 x) by simpa [c.left_inv hx] using he.tendsto).eventually eq]
      with y h1 h2
    change F (c (c.symm y)).val = _ at h2
    rwa [c.right_inv h1] at h2
  intro h
  have aux (c) (hc : c ∈ X.smooth.smoothStructure.val) (hx : x ∈ c.source) :
      (c.symm ∘ c) =ᶠ[𝓝 x] id :=
    (c.open_source.eventually_mem hx).mono fun _ hy => c.left_inv hy
  constructor
  · obtain ⟨c,hc,hx⟩ := X.smooth.smoothStructure.property.1.1 x
    exact ((h c hc hx).1.comp (c.continuousAt hx)).congr
      ((aux c hc hx).mono fun _ hy => congrArg g hy)
  intro c hc e he hx hy
  obtain ⟨U,o,m,F,s,eq⟩ := (h c hc hx).2 e he (by simpa [c.left_inv hx] using hy)
  refine ⟨U,o,m,F,s,?_⟩
  filter_upwards [(c.continuousAt hx).eventually eq,aux c hc hx] with y h1 h2
  exact h1.trans (congrArg (fun z => (e (g z)).val) h2)

lemma transport {i : N → M} (h : ∀ z, matchesAt (charts T) (charts S) i z)
    (g : X.X → N) (x : X.X) : Good X T g x ↔ Good X S (i ∘ g) x := by
  rw [goodIff,goodIff]
  exact forall_congr' fun c => forall_congr' fun _ => forall_congr' fun _ =>
    h _ _ _ _ _ rfl

/-- Natural face coordinates are projections of ambient coordinates, even for plots on subsets. -/
lemma bdPlots (S : Manifold n a M)
    (T : Manifold (n-1) .euclidean (boundary S))
    (h : BoundaryRegularLevelData.IsNaturalBoundaryStructure S T) (z : boundary S) :
    matchesAt (charts T) (charts S) Subtype.val z := by
  cases n with
  | zero => exact False.elim ((Set.ext_iff.mp (intrinsicBoundary_zero S) z.val).mp z.property)
  | succ n =>
    intro m s g x _
    constructor
    · rintro ⟨hg,hg'⟩
      refine ⟨continuousAt_subtype_val.comp hg,?_⟩
      intro c hc hx
      obtain ⟨e,he,hy⟩ := T.smoothStructure.property.1.1 (g x)
      exact (LocalCoordinateExtension.precomp (h := g)
        ((h.1 (g x)).2 e he c hc hy hx) hg rfl).comp (ι := Subtype.val) (hg' e he hy)
    rintro ⟨hg,hg'⟩
    have cont : ContinuousAt g x := tendsto_subtype_rng.mpr hg
    refine ⟨cont,?_⟩
    intro e he hy
    obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 (g x).val
    obtain ⟨d,hd,ha⟩ := h.2 c hc ⟨⟨g x,hx⟩⟩
    have hm : g x ∈ d.source := by rw [ha.1]; exact hx
    have tr := chartContDiffAt_of_compatible (T.smoothStructure.property.1.2 d hd e he) hm hy
    apply (LocalCoordinateExtension.precomp (h := g) tr cont rfl).comp (ι := Subtype.val)
    obtain ⟨U,o,m',F,sF,eq⟩ := hg' c hc hx
    refine ⟨U,o,m',fun y i => F y i.castSucc,
      contDiffOn_pi.mpr (fun i => (contDiffOn_pi.mp sF) i.castSucc),?_⟩
    filter_upwards [eq,cont.eventually (d.open_source.eventually_mem hm)] with y h1 h2
    funext i
    exact (congrFun h1 i.castSucc).trans (ha.2.2 _ h2 i).symm

variable {k q : ℕ} {f : M → ℝ} {p : M} {L : LocalModel S f p k q}
  {ε d : ℝ} {C : Cut L ε} (D : Stages L ε C) (R : FlowData L ε C)

structure Base where
  B : Closed.{u} (n-1)
  j : B.X → R.U
  emb : IsEmbedding j
  image : range j = Subtype.val ⁻¹' frontier C.Y
  test : ∀ (X : Body.{u} n) (g : X.X → B.X) x,
    BaseGerm B X g x ↔ Good X R.manifold (j ∘ g) x

lemma faceMem {A : Set M} (W : Domain S A) (x : W.body.X) :
    x ∈ boundary W.body.smooth ↔ W.i x ∈ (A ∩ boundary S) ∪ frontier A := by
  rw [← W.face]
  exact ⟨fun h => mem_image_of_mem _ h, fun ⟨y,hy,e⟩ => W.emb.injective e ▸ hy⟩

lemma inDomain {A : Set M} (W : Domain S A) (x : W.body.X) : W.i x ∈ A :=
  by exact W.image.subset (mem_range_self x)

-- Restrict the boundary of W to the open flow domain to remove the original boundary of M.
include D in
lemma baseExists : Nonempty (Base R) := by
  obtain ⟨T,hT⟩ := BoundaryRegularLevels.natural_boundary_exists D.W.body.smooth
  let V : Set (boundary D.W.body.smooth) := (D.W.i ∘ Subtype.val) ⁻¹' R.U
  obtain ⟨J⟩ := Field.inducedExists (S := T)
    (show IsOpen V from R.isOpen.preimage (D.W.emb.continuous.comp continuous_subtype_val))
    (by rw [show boundary T = ∅ from intrinsicBoundary_euclidean T]; simp)
  let j : V → R.U := fun x => ⟨D.W.i x.val.val,x.property⟩
  have emb : IsEmbedding j :=
    (IsEmbedding.of_comp (g := Subtype.val)
      ((D.W.emb.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _) continuous_subtype_val
      (D.W.emb.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)))
  have im : range j = Subtype.val ⁻¹' frontier C.Y := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ((faceMem D.W _).mp x.val.property).resolve_left
        (fun h => disjoint_left.mp R.interior x.property h.2)
    intro hy
    have hm : y.val ∈ C.Y := by
      change y.val ∈ frontier C.Y at hy
      rw [C.lower] at hy
      exact hy.1
    rw [← D.W.image] at hm
    obtain ⟨x,hx⟩ := hm
    have hb := (faceMem D.W x).mpr (Or.inr (hx.symm ▸ (show y.val ∈ frontier C.Y from hy)))
    exact ⟨⟨⟨x,hb⟩,show D.W.i x ∈ R.U by rw [hx]; exact y.property⟩,Subtype.ext hx⟩
  have hc : CompactSpace V := by
    apply isCompact_univ_iff.mp
    rw [emb.isCompact_iff,image_univ,im]
    exact R.data.face
  let B : Closed.{u} (n-1) := ⟨⟨V,.euclidean,J.E⟩,hc,intrinsicBoundary_euclidean J.E⟩
  refine ⟨⟨B,j,emb,im,?_⟩⟩
  intro X g x
  exact (transport J.plots g x).trans (((transport (bdPlots _ _ hT) _ x).trans
    (transport D.W.induced _ x)).trans (transport R.induced (j ∘ g) x).symm)


lemma scalarCont {t : X.X → ℝ} {x} (h : Scalar X t x) : ContinuousAt t x := by
  obtain ⟨e,he,hx⟩ := X.smooth.smoothStructure.property.1.1 x
  obtain ⟨U,o,m,F,s,eq⟩ := h e he hx
  exact ((s.continuousOn.continuousAt (o.mem_nhds m)).comp (f := fun z => (e z).val)
    (continuousAt_subtype_val.comp (e.continuousAt hx))).congr eq

lemma subScalar {t s : X.X → ℝ} {x} (h : Scalar X t x) (k : Scalar X s x) :
    Scalar X (fun y => t y - s y) x := by
  intro c hc hx
  obtain ⟨U,o,m,F,u,e⟩ := h c hc hx
  obtain ⟨V,p,n,G,v,d⟩ := k c hc hx
  exact ⟨U ∩ V,o.inter p,⟨m,n⟩,fun z => F z - G z,
    (u.mono inter_subset_left).sub (v.mono inter_subset_right), e.sub d⟩

lemma constScalar (X : Body.{u} l) (x : X.X) (t : ℝ) : Scalar X (fun _ => t) x :=
  fun _ _ _ => ⟨univ,isOpen_univ,mem_univ _,fun _ => t,contDiffOn_const,EventuallyEq.rfl⟩

lemma pullScalar {g : X.X → M} {x} (h : Good X S g x) {t : X.X → ℝ}
    (k : ∀ e ∈ S.smoothStructure.val, g x ∈ e.source →
      ∃ (F : ModelData.Euclidean n → ℝ) (U : Set (ModelData.Euclidean n)), IsOpen U ∧ (e (g x)).val ∈ U ∧
        ContDiffOn ℝ ∞ F U ∧ ∀ᶠ y in 𝓝 x, F (e (g y)).val = t y) :
    Scalar X t x := by
  intro c hc hx
  obtain ⟨e,he,hy⟩ := S.smoothStructure.property.1.1 (g x)
  obtain ⟨F,U,o,m,s,d⟩ := k e he hy
  obtain ⟨V,p,r,G,v,a⟩ := h.2 c hc e he hx hy
  have hm : G (c x).val ∈ U := by rw [show G (c x).val = _ from a.eq_of_nhds]; exact m
  exact ⟨V ∩ G ⁻¹' U,v.continuousOn.isOpen_inter_preimage p o,⟨r,hm⟩,F ∘ G,
    s.comp (v.mono inter_subset_left) (fun _ hz => hz.2),
    (a.fun_comp F).trans d⟩

lemma flowing {g : X.X → R.U} {x} (h : Good X R.manifold g x)
    {t : X.X → ℝ} (k : Scalar X t x) (ht : t x ∈ (R.F.interval (g x)).carrier) :
    Good X R.manifold (fun y => R.F.curve (g y) (t y)) x := by
  have sm := (Flow.flow.2.1 _ _ _ _ R.maximal).2 (t x,g x) ht
  have ct : ContinuousAt (fun y => (t y,g y)) x := (scalarCont k).prodMk_nhds h.1
  refine ⟨sm.1.comp (f := fun y => (t y,g y)) ct,?_⟩
  intro c hc e he hx hy
  obtain ⟨a,ha,hm⟩ := R.manifold.smoothStructure.property.1.1 (g x)
  obtain ⟨U,o,m,F,s,d⟩ := sm.2 a ha e he hm hy
  obtain ⟨V,p,r,G,v,u⟩ := h.2 c hc a ha hx hm
  obtain ⟨W,w,b,H,q,j⟩ := k c hc hx
  let A := fun z => (H z,G z)
  have hs : ContDiffOn ℝ ∞ A (W ∩ V) :=
    (q.mono inter_subset_left).prodMk (v.mono inter_subset_right)
  have ha' : ∀ᶠ y in 𝓝 x, A (c y).val = (t y,(a (g y)).val) :=
    (j.and u).mono fun _ h => Prod.ext h.1 h.2
  refine ⟨(W ∩ V) ∩ A ⁻¹' U,hs.continuousOn.isOpen_inter_preimage (w.inter p) o,
    ⟨⟨b,r⟩,show A (c x).val ∈ U by rw [ha'.self_of_nhds]; exact m⟩,F ∘ A,
    s.comp (hs.mono inter_subset_left) (fun _ hz => hz.2),?_⟩
  filter_upwards [ha',ct.eventually d] with y h1 h2
  exact (congrArg F h1).trans h2

variable {R} (Z : Base R)
namespace Base
def len (z : Z.B.X) := f p + ε - f (Z.j z).val
def ray (z : Z.B.X) (t : ℝ) := R.F.curve (Z.j z) t

lemma lower (z : Z.B.X) : (Z.j z).val ∈ frontier C.Y :=
  Z.image.subset (mem_range_self z)

lemma positive (z : Z.B.X) : 0 < Z.len z := sub_pos.mpr (R.data.below _ (Z.lower z))

lemma smoothLen (X : Body.{u} n) (g : X.X → Z.B.X) (x) (h : BaseGerm Z.B X g x) :
    Scalar X (Z.len ∘ g) x := by
  apply subScalar (constScalar X x (f p + ε)) (s := fun y => f (Z.j (g y)).val)
  apply pullScalar ((Z.test X g x).mp h)
  intro e he hx
  obtain ⟨U,o,m,F,s,d⟩ := ((scalarContDiffAt_iff _ _ _ _).mp
    (R.data.smooth (Z.j (g x)))).2 e he hx
  exact ⟨F,U,o,m,s,d.comp_tendsto ((Z.test X g x).mp h).1⟩

lemma start (z : Z.B.X) : Z.ray z 0 = Z.j z := (R.maximal _).2.1

/-- Both reverse times are least shell times of the same orbit. -/
lemma unique {z w : Z.B.X} {t s : ℝ} (ht : t ∈ (R.F.interval (Z.j z)).carrier)
    (hs : s ∈ (R.F.interval (Z.j w)).carrier) (e : Z.ray z t = Z.ray w s) :
    z = w ∧ t = s := by
  obtain ⟨a,b⟩ := reverseTime R.maximal _ ht
  obtain ⟨c,d⟩ := reverseTime R.maximal _ hs
  unfold ray at e
  rw [e] at a b
  have ht' := hitLeast R.maximal R.data _ a (b.symm ▸
    (show Z.j z ∈ Subtype.val ⁻¹' frontier C.Y from Z.lower z))
  have hs' := hitLeast R.maximal R.data _ c (d.symm ▸
    (show Z.j w ∈ Subtype.val ⁻¹' frontier C.Y from Z.lower w))
  have eq := neg_injective (ht'.unique hs')
  subst s
  exact ⟨Z.emb.injective (b.symm.trans d),rfl⟩

lemma shell (x : R.U) (hx : x.val ∈ C.K) :
    ∃ z t, t ∈ Icc 0 (Z.len z) ∧ Z.ray z t = x := by
  obtain ⟨E,hE,_⟩ := (Shell.coordinates _ _ R.maximal _ _ _ _ R.data).2
  obtain ⟨a,ha⟩ := E.surjective ⟨x,hx⟩
  obtain ⟨z,hz⟩ := Z.image.symm.subset a.property.1
  refine ⟨z,a.val.1,?_,?_⟩
  · unfold len
    rw [hz]
    exact a.property.2
  unfold ray
  rw [hz]
  exact (hE a).2.2.1.symm.trans (congrArg Subtype.val ha)

open private tubeMem from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSlabFlow

lemma posMem (z : Z.B.X) {t} (ht : t ∈ Icc 0 (Z.len z)) :
    t ∈ (R.F.interval (Z.j z)).carrier ∧ (Z.ray z t).val ∈ C.K :=
  tubeMem R.maximal R.data ⟨(t,Z.j z),Z.lower z,ht⟩

lemma onShell (z : Z.B.X) {t} (h : t ∈ (R.F.interval (Z.j z)).carrier)
    (ht : t ≤ Z.len z) : (Z.ray z t).val ∈ C.K ↔ 0 ≤ t := by
  refine ⟨fun hk => ?_,fun he => (Z.posMem z ⟨he,ht⟩).2⟩
  have hb : R.F.curve (Z.j z) 0 ∈ Subtype.val ⁻¹' frontier C.Y := by
    rw [(R.maximal _).2.1]
    exact Z.lower z
  exact (hitLeast R.maximal R.data _ (R.maximal _).1 hb).2 ⟨h,hk⟩

lemma onFace (z : Z.B.X) {t} (h : t ∈ (R.F.interval (Z.j z)).carrier) :
    (Z.ray z t).val ∈ frontier C.Y ↔ t = 0 := by
  refine ⟨fun hb => ?_,by rintro rfl; rw [Z.start]; exact Z.lower z⟩
  obtain ⟨w,hw⟩ := Z.image.symm.subset (show Z.ray z t ∈ Subtype.val ⁻¹' frontier C.Y from hb)
  exact (Z.unique h (R.maximal _).1 (hw.symm.trans (Z.start w).symm)).2

lemma speed (z : Z.B.X) {t} (h : t ∈ (R.F.interval (Z.j z)).carrier) :
    f (Z.ray z t).val = f (Z.j z).val + t := height R.maximal R.data _ h

lemma onY (z : Z.B.X) {t} (h : t ∈ (R.F.interval (Z.j z)).carrier)
    (ht : t ≤ Z.len z) : (Z.ray z t).val ∈ C.Y ↔ t ≤ 0 := by
  constructor
  · intro hy
    by_contra! hp
    have hf : (Z.ray z t).val ∈ frontier C.Y := C.lower.symm.subset
      ⟨hy,(Z.onShell z h ht).mpr hp.le⟩
    exact hp.ne' ((Z.onFace z h).mp hf)
  intro he
  rcases he.eq_or_lt with rfl|hl
  · exact (C.lower.subset ((Z.onFace z h).mpr rfl)).1
  have hu : (Z.ray z t).val ∈ C.Y ∪ C.K := by
    rw [C.cover]
    change f _ ≤ _
    rw [Z.speed z h]
    rw [add_comm]; exact le_sub_iff_add_le.mp ht
  exact hu.resolve_right (fun hk => hl.not_ge ((Z.onShell z h ht).mp hk))

lemma shellTime {g : X.X → R.U} {x} (h : Good X R.manifold g x)
    (hk : ∀ᶠ y in 𝓝 x, (g y).val ∈ C.K) :
    ∃ t : X.X → ℝ, Scalar X t x ∧ ∀ᶠ y in 𝓝 x,
      -(t y) ∈ (R.F.interval (g y)).carrier ∧
      (R.F.curve (g y) (-(t y))).val ∈ frontier C.Y := by
  classical
  obtain ⟨E,_,hi⟩ := (Shell.coordinates _ _ R.maximal _ _ _ _ R.data).2
  let K : Set R.U := Subtype.val ⁻¹' C.K
  let q : X.X → K := fun y => if a : g y ∈ K then ⟨g y,a⟩ else ⟨g x,hk.self_of_nhds⟩
  have eq : ∀ᶠ y in 𝓝 x, (q y).val = g y :=
    hk.mono fun y hy => by simp only [q,dite_eq_left (show g y ∈ K from hy)]
  have ct : ContinuousAt q x := tendsto_subtype_rng.mpr (h.1.congr (eq.mono fun _ a => a.symm))
  refine ⟨fun y => (E.symm (q y)).val.1,pullScalar h ?_,?_⟩
  · intro e he hx
    obtain ⟨F,U,o,m,s,d⟩ := (hi (q x)).2.2.2 e he (by rw [eq.self_of_nhds]; exact hx)
    refine ⟨F,U,o,by rwa [← eq.self_of_nhds],s,?_⟩
    filter_upwards [ct.eventually d,eq] with y h1 h2
    rwa [← h2]
  filter_upwards [eq] with y hy
  rw [← hy]
  refine ⟨(hi (q y)).1,?_⟩
  rw [← (hi (q y)).2.2.1]
  exact (E.symm (q y)).property.1

/-- At positive times stay put. At nonpositive times move to the middle of the
    shell fiber, so all nearby points flow into the shell by the same shift. -/
lemma shift {g : X.X → R.U} {x} (h : Good X R.manifold g x)
    (hg : ∀ᶠ y in 𝓝 x, f (g y).val ≤ f p + ε)
    (z : Z.B.X) (t : ℝ) (ht : t ∈ (R.F.interval (Z.j z)).carrier)
    (e : g x = Z.ray z t) (hle : t ≤ Z.len z) :
    ∃ r : ℝ, r ∈ (R.F.interval (g x)).carrier ∧
      ∀ᶠ y in 𝓝 x, (R.F.curve (g y) r).val ∈ C.K := by
  by_cases hp : 0 < t
  · have a : (g x).val ∈ C.K := e.symm ▸ (Z.onShell z ht hle).mpr hp.le
    have b : (g x).val ∉ frontier C.Y := by rw [e,Z.onFace z ht]; exact hp.ne'
    refine ⟨0,(R.maximal _).1,?_⟩
    filter_upwards [h.1.eventually (R.data.away _ a b),hg] with y hy hf
    rw [(R.maximal _).2.1]
    exact hy.mpr hf
  let r := Z.len z / 2 - t
  have hr : t + r ∈ Icc 0 (Z.len z) := by
    dsimp [r]; constructor <;> linarith [Z.positive z]
  obtain ⟨a,b⟩ := Z.posMem z hr
  obtain ⟨i,j⟩ := Flow.flow.2.2.1 _ _ _ _ R.maximal _ _ ht
  have h0 : r ∈ (R.F.interval (g x)).carrier := by rw [e,ray,i]; exact a
  have he : R.F.curve (g x) r = Z.ray z (t+r) := by rw [e,ray,j _ a]; rfl
  have ct := (flowing R h (constScalar X x r) h0).1
  have hn : (R.F.curve (g x) r).val ∉ frontier C.Y := by
    rw [he,Z.onFace z a]; dsimp [r]; linarith [Z.positive z]
  have hb : f (R.F.curve (g x) r).val < f p + ε := by
    rw [he,Z.speed z a]
    have := Z.positive z
    dsimp [r,len] at *
    linarith
  refine ⟨r,h0,?_⟩
  filter_upwards [ct.eventually (R.data.away _ (by dsimp only; rw [he]; exact b) hn),
    (R.data.continuous.continuousAt.comp ct).eventually (gt_mem_nhds hb)] with y hy hf
  exact hy.mpr hf.le

/-- Subtract the fixed shift from the smooth shell time and reverse the flow to
    recover the base. The choice of a default base is local to a nonempty patch. -/
lemma inverse {X : Body.{u} n} {g : X.X → R.U} {x} (h : Good X R.manifold g x)
    (hg : ∀ᶠ y in 𝓝 x, f (g y).val ≤ f p + ε)
    (z : Z.B.X) (t : ℝ) (ht : t ∈ (R.F.interval (Z.j z)).carrier)
    (e : g x = Z.ray z t) (hle : t ≤ Z.len z) :
    ∃ (b : X.X → Z.B.X) (s : X.X → ℝ), BaseGerm Z.B X b x ∧ Scalar X s x ∧ s x = t ∧
      ∀ᶠ y in 𝓝 x, s y ∈ (R.F.interval (Z.j (b y))).carrier ∧
        g y = Z.ray (b y) (s y) ∧ s y ≤ Z.len (b y) := by
  obtain ⟨r,hr,hk⟩ := Z.shift h hg z t ht e hle
  obtain ⟨u,hu,ha⟩ := shellTime (R := R) (flowing R h (constScalar X x r) hr) hk
  let s := fun y => u y - r
  have hs : Scalar X s x := subScalar hu (constScalar X x r)
  let v := fun y => R.F.curve (g y) (-s y)
  have hv : ∀ᶠ y in 𝓝 x, -s y ∈ (R.F.interval (g y)).carrier ∧ v y ∈ range Z.j := by
    have ct : ContinuousAt (fun y => (r,g y)) x := continuousAt_const.prodMk_nhds h.1
    filter_upwards [ha,ct.eventually ((Flow.flow.2.1 _ _ _ _ R.maximal).1.eventually_mem
      (show (r,g x) ∈ flowDomain R.F from hr))] with y hy hdom
    obtain ⟨i,j⟩ := Flow.flow.2.2.1 _ _ _ _ R.maximal (g y) r hdom
    have hi := hy.1
    rw [i] at hi
    have eq : -s y = r + -u y := by dsimp [s]; ring
    unfold v
    rw [eq,← j _ hi,Z.image]
    exact ⟨hi,hy.2⟩
  let : Nonempty Z.B.X := ⟨z⟩
  let b := Function.invFun Z.j ∘ v
  have eb : (Z.j ∘ b) =ᶠ[𝓝 x] v :=
    hv.mono fun _ hy => Function.invFun_eq hy.2
  have hb : BaseGerm Z.B X b x := by
    apply (Z.test X b x).mpr
    have hn : Scalar X (fun y => -s y) x := by
      simpa only [zero_sub] using subScalar (constScalar X x 0) hs
    exact manifoldContDiffAt_congr (flowing R h hn hv.self_of_nhds.1) eb.symm
  have rep : ∀ᶠ y in 𝓝 x, s y ∈ (R.F.interval (Z.j (b y))).carrier ∧
      g y = Z.ray (b y) (s y) ∧ s y ≤ Z.len (b y) := by
    filter_upwards [hv,eb,hg] with y hy he hf
    obtain ⟨i,j⟩ := reverseTime R.maximal _ hy.1
    rw [neg_neg] at i j
    change Z.j (b y) = R.F.curve (g y) (-s y) at he
    rw [← he] at i j
    refine ⟨i,j.symm,?_⟩
    rw [← show Z.ray (b y) (s y) = g y from j,Z.speed _ i] at hf
    unfold len
    linarith
  exact ⟨b,s,hb,hs,(Z.unique rep.self_of_nhds.1 ht
    (rep.self_of_nhds.2.1.symm.trans e)).2,rep⟩

structure Width where
  w : ℝ
  pos : 0 < w
  valid : ∀ z t, t ∈ Ioc (-w) (Z.len z) → t ∈ (R.F.interval (Z.j z)).carrier

lemma widthExists (h : ε < d) : ∃ W : Width Z, W.w < d - ε := by
  obtain ⟨δ,hd,hδ⟩ := (Flow.continuation _ _ R.maximal _ R.data.face).1
  obtain ⟨w,hw,hb⟩ := exists_between (lt_min hd (sub_pos.mpr h))
  refine ⟨⟨w,hw,?_⟩,(lt_min_iff.mp hb).2⟩
  intro z t ht
  rcases le_total 0 t with hp|hn
  · exact (Z.posMem z ⟨hp,ht.2⟩).1
  have hz : R.F.curve (Z.j z) 0 ∈ Subtype.val ⁻¹' frontier C.Y := by
    rw [(R.maximal _).2.1]; exact Z.lower z
  exact (R.F.interval _).ordConnected.out (hδ _ _ (R.maximal _).1 hz).2
    (R.maximal _).1 (show t ∈ Icc (0-δ) 0 from ⟨by linarith [ht.1,(lt_min_iff.mp hb).1],hn⟩)

variable {Z} (W : Width Z)
open MorseData

lemma patch {A : Set M} (P : Domain S A) (top : Z.B.X → ℝ)
    (sub : A ⊆ sublevel f (f p + ε))
    (bounds : ∀ z, 0 ≤ top z ∧ top z ≤ Z.len z)
    (side : ∀ z t, t ∈ Ioc (-W.w) (Z.len z) →
      ((Z.ray z t).val ∈ A ↔ t ≤ top z))
    (face : ∀ z t, t ∈ Ioc (-W.w) (top z) →
      ((Z.ray z t).val ∈ frontier A ↔ t = top z)) :
    ∃ J : Patch Z.B P.body W.w top, ∀ z t, t ∈ Ioc (-W.w) (top z) →
      P.i (J.j z t) = (Z.ray z t).val := by
  classical
  have ext (z t) (h : t ∈ Ioc (-W.w) (top z)) : t ∈ Ioc (-W.w) (Z.len z) :=
    ⟨h.1,h.2.trans (bounds z).2⟩
  have existsJ (z t) : ∃ y, t ∈ Ioc (-W.w) (top z) → P.i y = (Z.ray z t).val := by
    by_cases h : t ∈ Ioc (-W.w) (top z)
    · obtain ⟨y,hy⟩ := P.image.symm.subset ((side z t (ext z t h)).mpr h.2)
      exact ⟨y,fun _ => hy⟩
    have h0 : (0 : ℝ) ∈ Ioc (-W.w) (top z) := ⟨neg_lt_zero.mpr W.pos,(bounds z).1⟩
    obtain ⟨y,_⟩ := P.image.symm.subset ((side z 0 (ext z 0 h0)).mpr h0.2)
    exact ⟨y,fun a => (h a).elim⟩
  choose j hj using existsJ
  refine ⟨⟨j,?_,?_,?_⟩,hj⟩
  · intro z t w s ht hs eq
    apply Z.unique (W.valid _ _ (ext _ _ ht)) (W.valid _ _ (ext _ _ hs))
    exact Subtype.ext (by rw [← hj _ _ ht,← hj _ _ hs,eq])
  · intro z t ht
    rw [faceMem,hj _ _ ht,mem_union,face _ _ ht,or_iff_right]
    exact fun h => disjoint_left.mp R.interior (Z.ray z t).property h.2
  intro X g x hh
  rw [show Germ X P.body g x ↔ Good X S (P.i ∘ g) x from transport P.induced g x]
  constructor
  · rintro h
    obtain ⟨z,t,ht,e⟩ := hh
    let v : X.X → R.U := fun y =>
      if a : P.i (g y) ∈ R.U then ⟨_,a⟩ else Z.ray z t
    have he : P.i (g x) = (Z.ray z t).val := by rw [e,hj _ _ ht]
    have ev : (Subtype.val ∘ v) =ᶠ[𝓝 x] P.i ∘ g := by
      filter_upwards [h.1.eventually (R.isOpen.eventually_mem
        (show (P.i ∘ g) x ∈ R.U by simp only [Function.comp_apply,he]; exact (Z.ray z t).property))]
        with y hy
      exact congrArg Subtype.val (dite_eq_left (show P.i (g y) ∈ R.U from hy))
    have hv := (transport R.induced v x).mpr (manifoldContDiffAt_congr h ev.symm)
    have hg : ∀ᶠ y in 𝓝 x, f (v y).val ≤ f p + ε := by
      filter_upwards [ev] with y hy
      change (v y).val = P.i (g y) at hy
      rw [hy]
      exact sub (inDomain P _)
    obtain ⟨b,s,hb,hs,eq,rep⟩ := Z.inverse hv hg z t (W.valid _ _ (ext _ _ ht))
      (Subtype.ext (ev.eq_of_nhds.trans he)) (ext _ _ ht).2
    refine ⟨b,s,hb,hs,?_⟩
    filter_upwards [rep,ev,(scalarCont hs).eventually (lt_mem_nhds
      (show -W.w < s x by rw [eq]; exact ht.1))] with y hy ey hlt
    have eq' : P.i (g y) = (Z.ray (b y) (s y)).val :=
      ey.symm.trans (congrArg Subtype.val hy.2.1)
    have hm : s y ∈ Ioc (-W.w) (top (b y)) :=
      ⟨hlt,(side _ _ ⟨hlt,hy.2.2⟩).mp (by rw [← eq']; exact inDomain P _)⟩
    exact ⟨hm,P.emb.injective (eq'.trans (hj _ _ hm).symm)⟩
  rintro ⟨b,s,hb,hs,rep⟩
  have h := flowing R ((Z.test _ _ _).mp hb) hs
    (W.valid _ _ (ext _ _ rep.self_of_nhds.1))
  apply manifoldContDiffAt_congr ((transport R.induced _ x).mp h)
  filter_upwards [rep] with y hy
  exact (hj _ _ hy.1).symm.trans (congrArg P.i hy.2.symm)

lemma topFace (I : Input L ε d) (y : R.U) :
    y.val ∈ frontier (sublevel f (f p + ε)) ↔ f y.val = f p + ε := by
  have hf := HandleBlock.scalarCont I.smooth
  have hc : IsClosed (sublevel f (f p + ε)) := isClosed_le hf continuous_const
  rw [frontier,hc.closure_eq]
  constructor
  · rintro ⟨h,h'⟩
    exact le_antisymm h (le_of_not_gt fun he => h' (mem_interior_iff_mem_nhds.mpr
      ((hf.continuousAt.eventually (gt_mem_nhds he)).mono fun _ hy => hy.le)))
  intro h
  refine ⟨h.le,fun hi => ?_⟩
  obtain ⟨z,hz,he⟩ := ((Field.rising R.maximal (fun z => f z.val) R.data.speed y).and_eventually
    (continuousAt_subtype_val.eventually (mem_interior_iff_mem_nhds.mp hi))).exists
  exact (not_lt.mpr (show f z.val ≤ f p + ε from he)) (h.ge.trans_lt hz)

/-- Closed half of the inner collar adjacent to the old face. -/
def band : Set M := {x | ∃ z t, t ∈ Icc (-W.w/2) 0 ∧ x = (Z.ray z t).val}

lemma short {t} (ht : t ∈ Icc (-W.w/2) 0) : t ∈ Ioc (-W.w) 0 :=
  ⟨by linarith [W.pos,ht.1],ht.2⟩

lemma extendTime (z : Z.B.X) {t} (ht : t ∈ Ioc (-W.w) 0) :
    t ∈ Ioc (-W.w) (Z.len z) := ⟨ht.1,ht.2.trans (Z.positive z).le⟩

lemma bandClosed : IsClosed (band W) := by
  let := S.topologicalManifold.hausdorff
  let := Z.B.closed.1
  let A := (univ : Set Z.B.X) ×ˢ Icc (-W.w/2) 0
  let g := fun x : Z.B.X × ℝ => (Z.ray x.1 x.2).val
  have eq : band W = g '' A := by
    ext x
    constructor
    · rintro ⟨z,t,h,rfl⟩
      exact ⟨(z,t),⟨mem_univ _,h⟩,rfl⟩
    rintro ⟨⟨z,t⟩,h,rfl⟩
    exact ⟨z,t,h.2,rfl⟩
  rw [eq]
  apply ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn _).isClosed
  intro x hx
  have ht := W.valid x.1 x.2 (extendTime W _ (short W hx.2))
  have hf := ((Flow.flow.2.1 _ _ _ _ R.maximal).2 (x.2,Z.j x.1) ht).1
  have ct : ContinuousAt (fun y : Z.B.X × ℝ => (y.2,Z.j y.1)) x :=
    (continuous_snd.prodMk (Z.emb.continuous.comp continuous_fst)).continuousAt
  exact (continuousAt_subtype_val.comp (hf.comp (f := fun y : Z.B.X × ℝ => (y.2,Z.j y.1))
    ct)).continuousWithinAt

lemma outside (z : Z.B.X) (t : ℝ) (ht : t ∈ Ioc (-W.w) (Z.len z)) :
    (Z.ray z t).val ∉ C.K ∪ band W ↔ t < -W.w/2 := by
  rw [mem_union,Z.onShell z (W.valid _ _ ht) ht.2]
  constructor
  · intro h
    by_contra! hn
    exact h (Or.inr ⟨z,t,⟨hn,(lt_of_not_ge (fun h' => h (Or.inl h'))).le⟩,rfl⟩)
  rintro h (h'|⟨w,s,hs,e⟩)
  · linarith [W.pos]
  have eq := (Z.unique (W.valid _ _ ht) (W.valid _ _ (extendTime W w (short W hs)))
    (Subtype.ext e)).2
  linarith [hs.1]

lemma shellImage :
    C.K = {x | ∃ z t, t ∈ Icc 0 (Z.len z) ∧ x = (Z.ray z t).val} := by
  ext x
  constructor
  · intro h
    obtain ⟨z,t,ht,e⟩ := Z.shell ⟨x,R.contains h⟩ h
    exact ⟨z,t,ht,congrArg Subtype.val e.symm⟩
  rintro ⟨z,t,ht,rfl⟩
  exact (Z.posMem z ht).2

lemma patches (I : Input L ε d) :
    (∃ J : Patch Z.B D.W.body W.w (fun _ => 0), ∀ z t, t ∈ Ioc (-W.w) 0 →
      D.W.i (J.j z t) = (Z.ray z t).val) ∧
    (∃ J : Patch Z.B D.T.body W.w Z.len, ∀ z t, t ∈ Ioc (-W.w) (Z.len z) →
      D.T.i (J.j z t) = (Z.ray z t).val) := by
  constructor
  · exact patch W D.W _ (fun _ h => (C.strict _ h).le) (fun z => ⟨le_rfl,(Z.positive z).le⟩)
      (fun z t h => Z.onY z (W.valid _ _ h) h.2)
      (fun z t h => Z.onFace z (W.valid _ _ (extendTime W z h)))
  apply patch W D.T _ (Subset.refl _) (fun z => ⟨(Z.positive z).le,le_rfl⟩)
  · intro z t h
    change f (Z.ray z t).val ≤ _ ↔ _
    rw [Z.speed z (W.valid _ _ h),add_comm,le_sub_iff_add_le.symm]
    rfl
  intro z t h
  rw [topFace I (R := R),Z.speed z (W.valid _ _ h)]
  unfold len
  constructor <;> intro <;> linarith

lemma build (I : Input L ε d) (small : C.s < d - ε) (hw : W.w < d - ε) :
    Nonempty (CollarData L ε d D) := by
  let := S.topologicalManifold.hausdorff
  obtain ⟨⟨J,hJ⟩,⟨H,hH⟩⟩ := patches D W I
  have inc (x : D.W.body.X) : ∃ y, D.T.i y = D.W.i x :=
    D.T.image.symm.subset (C.strict _ (inDomain D.W x)).le
  choose old ho using inc
  let U := D.W.i ⁻¹' (C.K ∪ band W)ᶜ
  have opened := (C.compact.isClosed.union (bandClosed W)).isOpen_compl
  have im : old '' U = D.T.i ⁻¹' (C.K ∪ band W)ᶜ := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [mem_preimage,ho]
      exact hx
    intro hy
    have hu : D.T.i y ∈ C.Y ∪ C.K := C.cover.symm.subset (inDomain D.T y)
    obtain ⟨x,hx⟩ := D.W.image.symm.subset (hu.resolve_right (fun hk => hy (Or.inl hk)))
    exact ⟨x,by unfold U; rw [mem_preimage,hx]; exact hy,
      D.T.emb.injective ((ho x).trans hx)⟩
  have zero (z : Z.B.X) : D.T.i (H.j z 0) = (Z.j z).val := by
    rw [hH z 0 ⟨neg_lt_zero.mpr W.pos,(Z.positive z).le⟩,Z.start]
  have cov (x : D.W.body.X) :
      x ∈ U ∨ ∃ z t, t ∈ Ioc (-W.w) 0 ∧ x = J.j z t := by
    by_cases h : D.W.i x ∈ C.K ∪ band W
    · right
      rcases h with hk|⟨z,t,ht,e⟩
      · have hb : D.W.i x ∈ frontier C.Y := C.lower.symm.subset ⟨inDomain D.W x,hk⟩
        obtain ⟨z,hz⟩ := Z.image.symm.subset
          (show (⟨D.W.i x,R.contains hk⟩ : R.U) ∈ Subtype.val ⁻¹' frontier C.Y from hb)
        have ht : (0 : ℝ) ∈ Ioc (-W.w) 0 := ⟨neg_lt_zero.mpr W.pos,le_rfl⟩
        exact ⟨z,0,ht,D.W.emb.injective (by rw [hJ _ _ ht,Z.start,hz])⟩
      exact ⟨z,t,short W ht,D.W.emb.injective (e.trans (hJ _ _ (short W ht)).symm)⟩
    exact Or.inl h
  have glue (z t) (ht : t ∈ Ioc (-W.w) 0) : old (J.j z t) = H.j z t :=
    D.T.emb.injective (by rw [ho,hJ _ _ ht,hH _ _ (extendTime W _ ht)])
  have shellEq : C.K = {x | ∃ z t, t ∈ Icc 0 (Z.len z) ∧ x = D.T.i (H.j z t)} := by
    rw [shellImage (Z := Z)]
    ext x
    constructor <;> rintro ⟨z,t,h,e⟩
    · exact ⟨z,t,h,e.trans (hH _ _ ⟨(neg_lt_zero.mpr W.pos).trans_le h.1,h.2⟩).symm⟩
    exact ⟨z,t,h,e.trans (hH _ _ ⟨(neg_lt_zero.mpr W.pos).trans_le h.1,h.2⟩)⟩
  have enlarged (y : D.T.body.X) :
      y ∈ old '' U ∨ ∃ z t, t ∈ Ioc (-W.w) (Z.len z) ∧ y = H.j z t := by
    rcases (C.cover.symm.subset (inDomain D.T y)) with h|h
    · obtain ⟨x,hx⟩ := D.W.image.symm.subset h
      have eq := D.T.emb.injective ((ho x).trans hx)
      rcases cov x with a|⟨z,t,ht,hj⟩
      · exact Or.inl ⟨x,a,eq⟩
      exact Or.inr ⟨z,t,extendTime W _ ht,eq.symm.trans
        ((congrArg old hj).trans (glue _ _ ht))⟩
    obtain ⟨z,t,ht,e⟩ := shellEq.subset h
    exact Or.inr ⟨z,t,⟨(neg_lt_zero.mpr W.pos).trans_le ht.1,ht.2⟩,D.T.emb.injective e⟩
  have unchanged (X : Body.{u} n) (g : X.X → D.W.body.X) (x : X.X) (_ : g x ∈ U) :
      Germ X D.W.body g x ↔ Germ X D.T.body (old ∘ g) x := by
    have e : D.T.i ∘ old ∘ g = D.W.i ∘ g := funext fun y => ho (g y)
    have ht := transport D.T.induced (old ∘ g) x
    rw [e] at ht
    exact (transport D.W.induced g x).trans ht.symm
  have deep (z t) (ht : t ∈ Ioc (-W.w) 0) : J.j z t ∈ U ↔ t < -W.w/2 := by
    unfold U
    rw [mem_preimage,hJ _ _ ht]
    exact outside W _ _ (extendTime W _ ht)
  have overlap (z t) (ht : t ∈ Ioc (-W.w) (Z.len z)) :
      H.j z t ∈ old '' U → t < -W.w/2 := by
    rw [im,mem_preimage,hH _ _ ht]
    exact (outside W _ _ ht).mp
  let E : Extension Z.B D.W.body D.T.body :=
    ⟨W.w,W.pos,Z.len,fun z => (Z.positive z).le,Z.smoothLen,J,H,old,
      fun x y h => D.W.emb.injective ((ho x).symm.trans ((congrArg D.T.i h).trans (ho y))),
      glue,U,opened.preimage D.W.emb.continuous,by rw [im]; exact opened.preimage D.T.emb.continuous,
      unchanged,deep,overlap,cov,enlarged⟩
  refine ⟨⟨Z.B,E,ho,?_,?_,?_,shellEq,hw,small⟩⟩
  · change range (fun z => D.T.i (H.j z 0)) = frontier C.Y
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      dsimp only; rw [zero]; exact Z.lower z
    intro hx
    obtain ⟨z,hz⟩ := Z.image.symm.subset (show
      (⟨x,R.contains (C.lower.subset hx).2⟩ : R.U) ∈ Subtype.val ⁻¹' frontier C.Y from hx)
    exact ⟨z,(zero z).trans (congrArg Subtype.val hz)⟩
  · intro z
    change Z.len z = f p + ε - f (D.T.i (H.j z 0))
    rw [zero]; rfl
  intro z t ht
  change f (D.T.i (H.j z t)) = f (D.T.i (H.j z 0)) + t
  rw [zero,hH _ _ ht]
  exact Z.speed z (W.valid _ _ ht)

end Base
end Tube

theorem collarDataExists : collarDataType.{u} := by
  intro n k q a M _ S f p L ε d I C small D
  obtain ⟨R⟩ := flowDataExists L ε d I C small
  obtain ⟨Z⟩ := Tube.baseExists D R
  obtain ⟨W,hw⟩ := Z.widthExists I.small
  exact Tube.Base.build D W I small hw

end JointTopology.SmoothHandle
