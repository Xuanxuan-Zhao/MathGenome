import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDualMarkings
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAttachTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_1

/-!
## Changing the marked outgoing replacement in a pair of traces

We keep the complement parametrization fixed. The correction acts on the
inserted wall, and extends over the block fixing the opposite face. Thus
the reverse trace uses the block change directly and the forward trace
uses its factor exchange.

The comparison on the complement extends smoothly in Euclidean embeddings.
Its local inverse along the rim follows by applying the inverse theorem
after a correction in the ambient normal directions. On the inserted
wall this gives a germ fixing the rim. To extend it, interpolate the disk
coordinate and normalize the interpolated sphere coordinate. Localize
small increments of this path with smooth cutoffs and compose them.
-/

noncomputable section
namespace JointTopology.DualData
open HandleData SurgeryData QuadraticTransport AttachTransport Surgery.Remark
  SmoothManifolds C3_1 Set Topology Filter
universe u
variable {d k q : ℕ} {L N M : Closed.{u} d} {a : Framing L k q}
  {D : Cobordism L N}
set_option maxHeartbeats 600000

namespace Marking

variable {e : M.X ≃ₜ N.X}

lemma smooth (h : Preserves (charts M.smooth) (charts N.smooth) e) :
    IsSmooth M.smooth N.smooth e := by
  intro y
  refine ⟨e.continuous.continuousAt,?_⟩
  intro a ha b hb hy hz
  have hp := CollarComparison.chart_symm_identity_plot (R := M.smooth) ha (a.map_source hy)
  have hq := (h _ _ _ _ _ rfl).mp hp
  obtain ⟨U,ho,hu,G,hG,eg⟩ := hq.2 b hb (by rwa [Function.comp_apply,a.left_inv hy])
  refine ⟨U,ho,hu,G,hG,?_⟩
  filter_upwards [(a.continuousAt hy).eventually eg,a.open_source.mem_nhds hy] with z ez hz'
  change G (a z).val = (b (e (a.symm (a z)))).val at ez
  rwa [a.left_inv hz'] at ez

open DifferentialData
lemma param (h : Preserves (charts M.smooth) (charts N.smooth) e) :
    Param M.smooth N.smooth e := by
  have hf := smooth h
  have hg := smooth h.inv
  refine ⟨hf,e.injective,fun x => ?_⟩
  obtain ⟨A,hA,_⟩ := differential_exists _ _ _ hf x
  obtain ⟨B,hB,_⟩ := differential_exists _ _ _ hg (e x)
  have c := differential_comp _ _ _ _ _ hf hg x A B hA hB
  have inj : MapClassData.IsImmersion M.smooth M.smooth (e.symm ∘ e) := by
    rw [Homeomorph.symm_comp_self]
    exact fun y => (MapClasses.smooth_tangent_invariants _ _ _ (identitySmooth M.smooth)
      y _ (differential_id M.smooth y)).2.1.mpr (fun _ _ h => h)
  have hi := (MapClasses.smooth_tangent_invariants _ _ _ (compose hf hg) x _ c).2.1.mp (inj x)
  exact (MapClasses.smooth_tangent_invariants _ _ _ hf x _ hA).2.1.mpr
    (fun _ _ eq => hi (congrArg B eq))

variable {W : Body.{u} (d+1)}

def face (h : Preserves (charts M.smooth) (charts N.smooth) e) (F : Face W N) :
    Face W M :=
  letI := M.closed.1
  ⟨F.incl ∘ e,F.natural,F.induced,((param h).comp (paramEmb F.embedding)).embedding,
    by rw [e.surjective.range_comp]; exact F.components⟩

def collar (h : Preserves (charts M.smooth) (charts N.smooth) e)
    {i : N.X → W.X} (c : Collar N.smooth W i) : Collar M.smooth W (i ∘ e) :=
  ⟨c.width,c.pos,c.j ∘ e.prodCongr (Homeomorph.refl _),fun x => c.base (e x),
    fun p => c.inward (e p.1,p.2),product_comp c.product (h.prod _)⟩

def body (h : Preserves (charts M.smooth) (charts N.smooth) e) (D : Cobordism L N) :
    Cobordism L M :=
  ⟨D.W,D.compact,D.incoming,face h D.outgoing,by
    change Disjoint _ (range (D.outgoing.incl ∘ e))
    rw [e.surjective.range_comp]; exact D.separate,by
    change _ ∪ range (D.outgoing.incl ∘ e) = _
    rw [e.surjective.range_comp]; exact D.cover⟩

def collars (h : Preserves (charts M.smooth) (charts N.smooth) e) (c : Collared D) :
    Collared (body h D) := ⟨c.left,collar h c.right⟩

lemma swapPlots : Preserves (handlePlots k q) (handlePlots q k) Prod.swap := by
  intro _ n s f x _
  constructor <;> rintro ⟨U,ho,hx,g,hg,eg⟩ <;>
    exact ⟨U,ho,hx,Prod.swap ∘ g,hg.snd.prodMk hg.fst,
      eg.mono (fun y hy => congrArg Prod.swap hy)⟩

variable (B : Change q k) (fixB : ∀ z : Wall k q, B.block (free z) = free z)

def flip (fixB : ∀ z : Wall k q, B.block (free z) = free z) : Change k q where
  block := (Homeomorph.prodComm _ _).trans (B.block.trans (Homeomorph.prodComm _ _))
  foot := Homeomorph.refl _
  blockSmooth := swapPlots.comp (Preserves.comp B.blockSmooth swapPlots)
  footSmooth := fun _ _ _ _ _ _ => Iff.rfl
  onWall z := congrArg Prod.swap (fixB z)
  onFree p := by
    have test (x : Handle q k) : x ∈ range wall ↔ ‖x.1.val‖ = 1 := by
      constructor
      · rintro ⟨z,rfl⟩; exact z.1.property
      · intro h; exact ⟨(⟨_,h⟩,x.2),rfl⟩
    exact (test _).symm.trans ((blockWall B p.swap).trans (test _))

include fixB in
lemma fixedRim (z : Rim q k) : B.foot (rim z) = rim z := by
  have eq : wall (B.foot (rim z)) = wall (rim z) := (B.onWall _).symm.trans (fixB (rim z.swap))
  exact Prod.ext (Subtype.ext (congrArg (fun p => p.1.val) eq)) (congrArg (@Prod.snd (Disk q) (Disk k)) eq)

variable (R : Replacement a N) (R' : Replacement a M)
  (h : Preserves (charts M.smooth) (charts N.smooth) e)
  (hk : ∀ x, e (R'.keep x) = R.keep x)
  (hi : ∀ p, e (R'.insert (B.foot p)) = R.insert p)

include hi in
lemma compMem (x : M.X) : x ∈ complement (exchanged R') ↔ e x ∈ complement (exchanged R) := by
  apply not_congr
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨z,rfl⟩ := B.foot.surjective p
    exact ⟨z,(footInt B z).mp hp,(hi z).symm⟩
  rintro ⟨p,hp,hx⟩
  exact ⟨B.foot p,(footInt B p).mpr hp,e.injective ((hi p).trans hx)⟩

include hi fixB h hk in
lemma backMap (A : Replacement (exchanged R) L) (ha : Restores R A) :
    ∃ T : Replacement (exchanged R') L, Restores R' T ∧
      T.insert = A.insert ∧ ∀ x, T.keep x = A.keep ((e.subtype (compMem B R R' hi)) x) := by
  let i := e.subtype (compMem B R R' hi)
  have eq (z : Rim q k) : e (R'.insert (rim z)) = R.insert (rim z) := by
    simpa only [fixedRim B fixB] using hi (rim z)
  have hm (x : complement (exchanged R')) y : A.keep (i x) = A.insert y ↔
      ∃ z : Rim q k, x.val = R'.insert (rim z) ∧ y = rim z.swap := by
    rw [A.meet]
    exact exists_congr fun z => and_congr (show e x.val = R.insert (rim z) ↔ _ by
      rw [← eq,e.injective.eq_iff]) Iff.rfl
  let T : Replacement (exchanged R') L :=
    { keep := A.keep ∘ i
      insert := A.insert
      kept := A.kept.comp i.isEmbedding
      inserted := A.inserted
      keepSmooth := fun _ n s f x _ => (h _ n s (Subtype.val ∘ f) x rfl).trans
        (A.keepSmooth _ n s (i ∘ f) x rfl)
      insertSmooth := A.insertSmooth
      meet := hm
      quotientMap := quotient i (Homeomorph.refl _) A.quotientMap
      width := A.width
      pos := A.pos
      seam := A.seam
      product := A.product
      center := A.center
      sides := fun p => by rw [i.surjective.range_comp]; exact A.sides p }
  refine ⟨T,⟨ha.1,?_⟩,rfl,fun _ => rfl⟩
  intro x
  obtain ⟨hx,ex⟩ := ha.2 x
  have hx' := (compMem B R R' hi (R'.keep x)).mpr (by rw [hk]; exact hx)
  exact ⟨hx',(congrArg A.keep (show i ⟨_,hx'⟩ = ⟨_,hx⟩ from Subtype.ext (hk x))).trans ex⟩

lemma unchanged (W : Body.{u} (d+1)) :
    Preserves (charts W.smooth) (charts W.smooth) (Homeomorph.refl W.X) :=
  fun _ _ _ _ _ _ => Iff.rfl

include hi fixB hk in
lemma forward (V : Trace a D) (vk : V.step.endMap.keep = R.keep)
    (vi : V.step.endMap.insert = R.insert) (h : Preserves (charts M.smooth) (charts N.smooth) e) :
    ∃ T : Trace a (body h D), T.step.endMap = R' := by
  obtain ⟨A,ho,hb⟩ := attach (flip B fixB) (Homeomorph.refl V.cylinder.X)
    (unchanged _) (fun _ => Iff.rfl) (g := V.top.map ∘ a.a) (fun _ => rfl) V.step.glue
  refine ⟨⟨collars h V.collars,V.cylinder,V.parametrization,V.product,V.top,V.level,
    ⟨A,R',?_,?_⟩,?_⟩,rfl⟩
  · intro x
    change D.outgoing.map (e (R'.keep x)) = _
    rw [hk,← vk,V.step.oldEnd,ho]; rfl
  · intro p
    obtain ⟨z,rfl⟩ := B.foot.surjective p
    have hz : (flip B fixB).block (free z) = free (B.foot z) :=
      congrArg Prod.swap (B.onWall z)
    change D.outgoing.map (e (R'.insert (B.foot z))) = _
    rw [hi,← vi,V.step.newEnd,hb,Function.comp_apply,← hz,Homeomorph.symm_apply_apply]
  · intro x
    change A.old _ = _
    rw [ho]; exact V.bottom x

include hi fixB hk in
lemma backward (U : Trace (exchanged R) (turn D)) (hu : Restores R U.step.endMap)
    (h : Preserves (charts M.smooth) (charts N.smooth) e) :
    ∃ T : Trace (exchanged R') (turn (body h D)), Restores R' T.step.endMap := by
  obtain ⟨T,hr,ht,ht'⟩ := backMap B fixB R R' h hk hi U.step.endMap hu
  let F := face h U.top
  have eq (p) : (Homeomorph.refl U.cylinder.X) ((U.top.map ∘ (exchanged R).a) p) =
      (F.map ∘ (exchanged R').a) (B.foot p) := congrArg U.top.map (hi p).symm
  obtain ⟨A,ho,hb⟩ := attach B (Homeomorph.refl U.cylinder.X) (unchanged _)
    (fun _ => Iff.rfl) eq U.step.glue
  let j := e.prodCongr (Homeomorph.refl unitInterval)
  refine ⟨⟨⟨collar h U.collars.left,U.collars.right⟩,U.cylinder,U.parametrization ∘ j,
    ⟨product_comp U.product.1 (h.prod _),U.product.2.comp j.surjective⟩,
    F,fun x => U.level (e x),⟨A,T,?_,?_⟩,?_⟩,hr⟩
  · intro x
    change (turn D).outgoing.map (T.keep x) = _
    rw [ht',U.step.oldEnd,ho]; rfl
  · intro p
    change (turn D).outgoing.map (T.insert p) = _
    rw [ht,U.step.newEnd,hb,Function.comp_apply,show B.block.symm (free p) = free p from B.block.symm_apply_eq.mpr (fixB p).symm]
  · intro x
    change A.old _ = _
    rw [ho]; exact U.bottom (e x)

include fixB in
lemma identify :
    ∃ e : M.X ≃ₜ N.X, (∀ x, e (R'.keep x) = R.keep x) ∧
      ∀ p, e (R'.insert (B.foot p)) = R.insert p := by
  let f := Sum.elim R'.keep (R'.insert ∘ B.foot)
  let g := Sum.elim R.keep R.insert
  have hf : IsQuotientMap f := quotient (Homeomorph.refl _) B.foot R'.quotientMap
  have hg : IsQuotientMap g := R.quotientMap
  have cross (x y) : R'.keep x = R'.insert (B.foot y) ↔ R.keep x = R.insert y := by
    rw [R'.meet,R.meet]
    exact exists_congr fun z => and_congr Iff.rfl (by
      rw [← fixedRim B fixB z.swap,B.foot.injective.eq_iff,fixedRim B fixB])
  have fib (x y) : f x = f y ↔ g x = g y := by
    rcases x with x|x <;> rcases y with y|y
    · exact R'.kept.injective.eq_iff.trans R.kept.injective.eq_iff.symm
    · exact cross x y
    · exact eq_comm.trans ((cross y x).trans eq_comm)
    · exact (R'.inserted.injective.comp B.foot.injective).eq_iff.trans
        R.inserted.injective.eq_iff.symm
  choose i li using hf.surjective
  choose j lj using hg.surjective
  have lf (x) : g (i (f x)) = g x := (fib _ _).mp (li _)
  have lg (x) : f (j (g x)) = f x := (fib _ _).mpr (lj _)
  let E : M.X ≃ₜ N.X :=
    { toFun := g ∘ i
      invFun := f ∘ j
      left_inv := fun y => (lg (i y)).trans (li y)
      right_inv := fun y => (lf (j y)).trans (lj y)
      continuous_toFun := hf.continuous_iff.mpr (by
        rw [show (g ∘ i) ∘ f = g from funext lf]; exact hg.continuous)
      continuous_invFun := hg.continuous_iff.mpr (by
        rw [show (f ∘ j) ∘ g = f from funext lg]; exact hf.continuous) }
  exact ⟨E,fun x => lf (.inl x),fun p => lf (.inr p)⟩

lemma localPiece {X : Type*} {P : Plots X} {i : X → M.X} {j : X → N.X}
    (he : ∀ x, e (i x) = j x) (p : X)
    (li : matchesAt P (charts M.smooth) i p)
    (lj : matchesAt P (charts N.smooth) j p)
    (ho : range i ∈ 𝓝 (i p)) (inj : Function.Injective i) :
    matchesAt (charts M.smooth) (charts N.smooth) e (i p) := by
  classical
  intro n s f x hx
  by_cases hc : ContinuousAt f x
  · let : Nonempty X := ⟨p⟩
    let l := Function.invFun i ∘ f
    have hl : l x = p := by simp [l,hx,Function.leftInverse_invFun inj _]
    have eq : i ∘ l =ᶠ[𝓝 x] f := by
      rw [← hx] at ho
      filter_upwards [hc.eventually ho] with y hy
      exact Function.invFun_eq hy
    have eq' : j ∘ l =ᶠ[𝓝 x] e ∘ f := by
      rw [← show e ∘ i = j from funext he]
      exact eq.fun_comp e
    exact (DGlue.chartsCongr _ eq).symm.trans (((li n s l x hl).symm.trans
      (lj n s l x hl)).trans (DGlue.chartsCongr _ eq'))
  exact iff_of_false (fun h => hc h.1) (fun h =>
    hc (e.isEmbedding.continuousAt_iff.mpr h.1))

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

lemma closedKeep : IsClosed (range R'.keep) := by
  apply R'.quotientMap.isCoinducing.isClosed_preimage.mp
  apply isClosed_sum_iff.mpr
  constructor
  · convert isClosed_univ (X := complement a) using 1
    exact eq_univ_of_forall fun x => ⟨x,rfl⟩
  · have eq : Sum.inr ⁻¹' (Sum.elim R'.keep R'.insert ⁻¹' range R'.keep) =
        range (@rim q k) := by
      ext p
      constructor
      · rintro ⟨x,hx⟩
        obtain ⟨z,_,hz⟩ := (R'.meet x p).mp hx
        exact ⟨z.swap,hz.symm⟩
      rintro ⟨z,rfl⟩
      have hx : a.a (rim z.swap) ∈ complement a := by
        rintro ⟨v,hv,eq⟩
        obtain rfl := a.emb.injective eq
        exact (not_lt_of_ge z.1.property.ge) hv
      exact ⟨⟨_,hx⟩,(R'.meet _ _).mpr ⟨z.swap,rfl,rfl⟩⟩
    rw [eq]
    exact (isCompact_range (show Continuous (@rim q k) by unfold rim; fun_prop)).isClosed

include hi hk in
lemma away (seam : ∀ z : Rim q k, matchesAt (charts M.smooth) (charts N.smooth)
    e (R'.insert (rim z))) : Preserves (charts M.smooth) (charts N.smooth) e := by
  let := M.smooth.topologicalManifold.hausdorff
  have cover (y) : y ∈ range R'.keep ∨ y ∈ range R'.insert := by
    obtain ⟨x|p,rfl⟩ := R'.quotientMap.surjective y
    · exact .inl ⟨x,rfl⟩
    · exact .inr ⟨p,rfl⟩
  intro y
  by_cases h1 : y ∈ range R'.keep
  · obtain ⟨x,rfl⟩ := h1
    by_cases h2 : R'.keep x ∈ range R'.insert
    · obtain ⟨p,hp⟩ := h2
      obtain ⟨z,_,rfl⟩ := (R'.meet x p).mp hp.symm
      rw [← hp]; exact seam _
    exact localPiece hk x (R'.keepSmooth x) (R.keepSmooth x)
      (mem_of_superset ((isCompact_range R'.inserted.continuous).isClosed.isOpen_compl.mem_nhds h2)
        fun z hz => (cover z).resolve_right hz) R'.kept.injective
  obtain ⟨p,rfl⟩ := (cover y).resolve_left h1
  obtain ⟨z,rfl⟩ := B.foot.surjective p
  apply localPiece (i := R'.insert ∘ B.foot) hi z
    (Preserves.comp R'.insertSmooth B.footSmooth z) (R.insertSmooth z) _
    (R'.inserted.injective.comp B.foot.injective)
  rw [B.foot.surjective.range_comp]
  exact mem_of_superset ((closedKeep R').isOpen_compl.mem_nhds h1)
    fun y hy => (cover y).resolve_left hy

/-- Only the germ along the rim needs to be checked. -/
def Compatible (R : Replacement a N) (R' : Replacement a M) : Prop :=
  ∃ B : Change q k, (∀ z : Wall k q, B.block (free z) = free z) ∧
    ∀ e : M.X ≃ₜ N.X, (∀ x, e (R'.keep x) = R.keep x) →
      (∀ p, e (R'.insert (B.foot p)) = R.insert p) →
      ∀ z : Rim q k, matchesAt (charts M.smooth) (charts N.smooth) e (R'.insert (rim z))

theorem transfer (V : Trace a D) (vk : V.step.endMap.keep = R.keep)
    (vi : V.step.endMap.insert = R.insert)
    (U : Trace (exchanged R) (turn D)) (hu : Restores R U.step.endMap)
    (c : Compatible R R') :
    ∃ (E : Cobordism L M) (V' : Trace a E) (U' : Trace (exchanged R') (turn E)),
      V'.step.endMap.keep = R'.keep ∧ V'.step.endMap.insert = R'.insert ∧
      Restores R' U'.step.endMap := by
  obtain ⟨B,hb,hs⟩ := c
  obtain ⟨e,hk,hi⟩ := identify B hb R R'
  have h := away B R R' hk hi (hs e hk hi)
  obtain ⟨V',hv⟩ := forward B hb R R' hk hi V vk vi h
  obtain ⟨U',hu'⟩ := backward B hb R R' hk hi U hu h
  exact ⟨_,V',U',congrArg Replacement.keep hv,congrArg Replacement.insert hv,hu'⟩

def trivialChange (k q : ℕ) : Change k q :=
  ⟨Homeomorph.refl _,Homeomorph.refl _,fun _ _ _ _ _ _ => Iff.rfl,
    fun _ _ _ _ _ _ => Iff.rfl,fun _ => rfl,fun _ => Iff.rfl⟩

theorem endpoint (hz : k = 0 ∨ q = 0) : Compatible R R' := by
  refine ⟨trivialChange q k,fun _ => rfl,fun _ _ _ z => ?_⟩
  have empty (x : HandleData.Sphere 0) : False := by
    have hx := x.property
    rw [Subsingleton.elim x.val 0,norm_zero] at hx
    exact zero_ne_one hx
  rcases hz with rfl|rfl
  · exact (empty z.2).elim
  · exact (empty z.1).elim

end Marking

theorem markings_of_seam_changes
    (seams : ∀ {d k q : ℕ} {L N M : Closed.{u} d} {a : Framing L k q},
      0 < k → 0 < q → ∀ (R : Replacement a N) (R' : Replacement a M),
        Marking.Compatible R R') : markingsType.{u} := by
  intro d k q L N M a D R V vk vi U hu R'
  apply Marking.transfer R R' V vk vi U hu
  rcases Nat.eq_zero_or_pos k with hk|hk
  · exact Marking.endpoint R R' (.inl hk)
  rcases Nat.eq_zero_or_pos q with hq|hq
  · exact Marking.endpoint R R' (.inr hq)
  exact seams hk hq R R'

end JointTopology.DualData

namespace JointTopology.DualData.Marking
open HandleData SurgeryData Surgery.Radial Set Topology Filter
open scoped ContDiff
universe u
variable {d k q m : ℕ} {L N M : Closed.{u} d} {a : Framing L k q}

lemma projection (P : Presentation M m) :
    ∃ π : Euc m → Euc m, ContDiff ℝ ∞ π ∧ (∀ x, π (P.j x) = P.j x) ∧
      ∀ x, ∀ᶠ y in 𝓝 (P.j x), π y ∈ range P.j := by
  let := M.closed.1
  obtain ⟨C,hc,hi,hs⟩ := exists_compact_between (isCompact_range P.emb.continuous)
    P.ho (range_subset_iff.mpr P.mem)
  let := isCompact_iff_compactSpace.mp hc
  let i := Set.inclusion hs
  obtain ⟨π,hπ,h⟩ := extendPlot (Subtype.val : C → Euc m) continuous_subtype_val
    Subtype.val_injective (P.j ∘ P.r ∘ i)
    (fun _ _ f x hf => P.push (P.pull (f := i ∘ f) hf))
  refine ⟨π,hπ,fun x => ?_,fun x => ?_⟩
  · let y : C := ⟨P.j x,interior_subset (hi (mem_range_self x))⟩
    exact (h y).trans (congrArg P.j (P.ret x))
  · filter_upwards [mem_interior_iff_mem_nhds.mp (hi (mem_range_self x))] with y hy
    exact ⟨_,(h ⟨y,hy⟩).symm⟩

lemma extendKeep (R : Replacement a N) (R' : Replacement a M)
    (P : Presentation M m) (Q : Presentation N m) :
    ∃ F : Euc m → Euc m, ContDiff ℝ ∞ F ∧
      (∀ x, F (P.j (R'.keep x)) = Q.j (R.keep x)) ∧
      ∀ x, ∀ᶠ y in 𝓝 (P.j (R'.keep x)), F y ∈ range Q.j := by
  let := M.closed.1
  let K := range (P.j ∘ R'.keep)
  have hc : IsCompact K := by
    rw [show K = P.j '' range R'.keep from (range_comp _ _)]
    exact (closedKeep R').isCompact.image P.emb.continuous
  let i := Equiv.ofInjective _ (P.emb.injective.comp R'.kept.injective)
  have hj (x : K) : P.j (R'.keep (i.symm x)) = x.val :=
    congrArg Subtype.val (i.apply_symm_apply x)
  have hp (x : K) : charts M.smooth K (R'.keep ∘ i.symm) x := by
    apply P.reflect
    exact ⟨univ,isOpen_univ,mem_univ _,id,contDiffOn_id,
      Eventually.of_forall (fun y => (hj y).symm)⟩
  have hq (x : K) : ambient Q.j K (R.keep ∘ i.symm) x :=
    Q.push ((R.keepSmooth _ m K i.symm x rfl).mp
      ((R'.keepSmooth _ m K i.symm x rfl).mpr (hp x)))
  obtain ⟨g,hg,he⟩ := patch hc.isClosed (Q.j ∘ R.keep ∘ i.symm) hq
  have eq (x) : g (P.j (R'.keep x)) = Q.j (R.keep x) :=
    (he (i x)).trans (congrArg (Q.j ∘ R.keep) (i.symm_apply_apply x))
  obtain ⟨π,hπ,ep,near⟩ := projection Q
  refine ⟨π ∘ g,hπ.comp hg,fun x => by rw [Function.comp_apply,eq,ep],fun x => ?_⟩
  exact hg.continuous.continuousAt.eventually (by rw [eq]; exact near (R.keep x))

lemma rimClosure (R : Replacement a N) (z : Rim q k) :
    R.insert (rim z) ∈ closure (interior (range R.keep)) := by
  let t : Ioo (-R.width) R.width := ⟨0,neg_lt_zero.mpr R.pos,R.pos⟩
  let i : Ioo (-R.width) R.width → N.X := fun s => R.seam (z.swap,s)
  have e : i t = R.insert (rim z) := R.center (z.swap,t) rfl
  rw [← e]
  have ht : t ∈ closure (Ioi t) := by
    rw [closure_Ioi]; exact self_mem_Ici
  apply closure_mono _ (mem_closure_image
    (show Continuous i from R.product.1.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt ht)
  rintro _ ⟨s,hs,rfl⟩
  let U : Set (Rim k q × Ioo (-R.width) R.width) := Prod.snd ⁻¹' Ioi t
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset ((R.product.1.isOpenMap U (isOpen_Ioi.preimage continuous_snd)).mem_nhds
    (show i s ∈ R.seam '' U from ⟨(z.swap,s),hs,rfl⟩)) ?_
  rintro _ ⟨p,hp,rfl⟩
  exact (R.sides p).1.mpr (le_of_lt (show t.val < p.2.val from hp))

/-- Recover the inverse germ of a smooth extension by correcting the
composition in ambient coordinates before applying the inverse theorem. -/
lemma inverseKeep (R : Replacement a N) (R' : Replacement a M)
    (P : Presentation M m) (Q : Presentation N m)
    {F : Euc m → Euc m} (hf : ContDiff ℝ ∞ F)
    (he : ∀ x, F (P.j (R'.keep x)) = Q.j (R.keep x)) (z : Rim q k) :
    ∃ (G : Euc m → Euc m) (U : Set (Euc m)), IsOpen U ∧
      F (P.j (R'.insert (rim z))) ∈ U ∧ ContDiffOn ℝ ∞ G U ∧
      ∀ᶠ y in 𝓝 (R'.insert (rim z)), G (F (P.j y)) = P.j y := by
  obtain ⟨g,hg,eg,_⟩ := extendKeep R' R Q P
  obtain ⟨π,hπ,ep,hp⟩ := projection P
  let T := fun v => v - π v + g (F (π v))
  have ht : ContDiff ℝ ∞ T := (contDiff_id.sub hπ).add (hg.comp (hf.comp hπ))
  have htj (x) : T (P.j x) = g (F (P.j x)) := by simp [T,ep]
  let p := R'.insert (rim z)
  have hd : fderiv ℝ T (P.j p) = fderiv ℝ (id : Euc m → Euc m) (P.j p) := by
    apply closure_minimal _ (isClosed_eq (ht.continuous_fderiv (by simp))
      ((show ContDiff ℝ ∞ (id : Euc m → Euc m) from contDiff_id).continuous_fderiv (by simp)))
      (mem_closure_image P.emb.continuous.continuousAt (rimClosure R' z))
    rintro _ ⟨x,hx,rfl⟩
    apply Filter.EventuallyEq.fderiv_eq
    obtain ⟨U,ho,eq⟩ := P.emb.isInducing.isOpen_iff.mp
      (isOpen_interior (s := range R'.keep))
    have hu : π (P.j x) ∈ U := by rw [ep]; exact (show x ∈ P.j ⁻¹' U by rwa [eq])
    filter_upwards [hp x,hπ.continuous.continuousAt (ho.mem_nhds hu)] with y hy hy'
    obtain ⟨w,hw⟩ := hy
    have hw' : w ∈ P.j ⁻¹' U := show P.j w ∈ U by rw [hw]; exact hy'
    rw [eq] at hw'
    obtain ⟨v,rfl⟩ := interior_subset hw'
    simp only [T,← hw,he,eg,sub_add_cancel,id_eq]
  have hi : Function.Injective (fderiv ℝ T (P.j p)) := by
    rw [hd,fderiv_id]; exact Function.injective_id
  obtain ⟨j,hj,ej,hs⟩ := smoothInverse isOpen_univ ht.contDiffOn (mem_univ _) hi
  have h (x) : j (P.j x) = g (F (P.j x)) := by rw [ej,htj]
  refine ⟨j.symm ∘ g,g ⁻¹' j.target,j.open_target.preimage hg.continuous,?_,
    hs.comp hg.contDiffOn (fun _ h => h),?_⟩
  · exact show g (F (P.j p)) ∈ j.target by rw [← h]; exact j.map_source hj
  · filter_upwards [P.emb.continuous.continuousAt (j.open_source.mem_nhds hj)] with y hy
    rw [Function.comp_apply,← h,j.left_inv hy]

lemma matchExtension (R : Replacement a N) (R' : Replacement a M)
    (P : Presentation M m) (Q : Presentation N m)
    {F : Euc m → Euc m} (hf : ContDiff ℝ ∞ F)
    (he : ∀ x, F (P.j (R'.keep x)) = Q.j (R.keep x)) (z : Rim q k)
    (e : M.X ≃ₜ N.X)
    (eq : ∀ᶠ y in 𝓝 (R'.insert (rim z)), F (P.j y) = Q.j (e y)) :
    matchesAt (charts M.smooth) (charts N.smooth) e (R'.insert (rim z)) := by
  obtain ⟨G,U,ho,hu,hg,eg⟩ := inverseKeep R R' P Q hf he z
  intro n s f x hx
  constructor
  · intro h
    apply Q.reflect
    obtain ⟨A,o,ha,g,hd,ed⟩ := ambient_comp (P.push h) isOpen_univ (mem_univ _) hf.contDiffOn
    rw [← hx] at eq
    exact ⟨A,o,ha,g,hd,ed.trans (h.1.eventually eq)⟩
  · intro h
    have hc := e.isEmbedding.continuousAt_iff.mpr h.1
    have hm : Q.j ((e ∘ f) x) ∈ U := by rw [Function.comp_apply,hx,← eq.self_of_nhds]; exact hu
    apply P.reflect
    obtain ⟨A,o,ha,g,hd,ed⟩ := ambient_comp (Q.push h) ho hm hg
    refine ⟨A,o,ha,g,hd,ed.trans ?_⟩
    rw [← hx] at eq eg
    filter_upwards [hc.eventually eq,hc.eventually eg] with y hy hy'
    change G (Q.j (e (f y))) = _
    rw [← hy]; exact hy'

open AttachTransport
lemma ofFoot (R : Replacement a N) (R' : Replacement a M)
    (P : Presentation N m) (Q : Presentation M m)
    {F : Euc m → Euc m} (hf : ContDiff ℝ ∞ F)
    (he : ∀ x, F (P.j (R.keep x)) = Q.j (R'.keep x))
    (B : Change q k) (hb : ∀ z : Wall k q, B.block (free z) = free z)
    (agree : ∀ z : Rim q k, ∀ᶠ p in 𝓝 (rim z),
      F (P.j (R.insert p)) = Q.j (R'.insert (B.foot p))) :
    Compatible R R' := by
  refine ⟨B,hb,?_⟩
  intro e hk hi z
  have eq : ∀ᶠ y in 𝓝 (R.insert (rim z)), F (P.j y) = Q.j (e.symm y) := by
    have h := agree z
    rw [R.inserted.isInducing.nhds_eq_comap] at h
    obtain ⟨s,hs,sub⟩ := Filter.mem_comap.mp h
    filter_upwards [hs] with y hy
    obtain ⟨x|p,rfl⟩ := R.quotientMap.surjective y
    · change F (P.j (R.keep x)) = Q.j (e.symm (R.keep x))
      rw [he,← hk,e.symm_apply_apply]
    · change F (P.j (R.insert p)) = Q.j (e.symm (R.insert p))
      exact (sub (a := p) hy).trans (congrArg Q.j (e.eq_symm_apply.mpr (hi p)))
  have hs := matchExtension R' R P Q hf he z e.symm eq
  intro n s f x hx
  have hx' : (e ∘ f) x = R.insert (rim z) := by
    rw [Function.comp_apply,hx,← hi,fixedRim B hb]
  have t := (hs n s (e ∘ f) x hx').symm
  rwa [← Function.comp_assoc,Homeomorph.symm_comp_self,Function.id_comp] at t

end JointTopology.DualData.Marking

namespace JointTopology.DualData.Marking
open HandleData SurgeryData Surgery.Radial Set Topology Filter QuadraticTransport AttachTransport
open scoped ContDiff
universe u
variable {d k q m : ℕ} {L N M : Closed.{u} d} {a : Framing L k q}

lemma onRim (R : Replacement a N) (R' : Replacement a M) (z : Rim q k) :
    ∃ x, R.keep x = R.insert (rim z) ∧ R'.keep x = R'.insert (rim z) := by
  have hm : a.a (rim z.swap) ∈ complement a := by
    rintro ⟨v,hv,ev⟩
    obtain rfl := a.emb.injective ev
    exact (not_lt_of_ge z.1.property.ge) hv
  exact ⟨⟨_,hm⟩,(R.meet _ _).mpr ⟨z.swap,rfl,rfl⟩,(R'.meet _ _).mpr ⟨z.swap,rfl,rfl⟩⟩

lemma extendInside (R : Replacement a N) (R' : Replacement a M)
    (P : Presentation N m) (Q : Presentation M m)
    {F : Euc m → Euc m} (hf : ContDiff ℝ ∞ F)
    (he : ∀ x, F (P.j (R.keep x)) = Q.j (R'.keep x))
    (hm : ∀ x, ∀ᶠ y in 𝓝 (P.j (R.keep x)), F y ∈ range Q.j)
    (z : Rim q k) : ∀ᶠ p in 𝓝 (rim z),
      F (P.j (R.insert p)) ∈ range (Q.j ∘ R'.insert) := by
  obtain ⟨x,hx,hx'⟩ := onRim R R' z
  obtain ⟨G,U,ho,hu,hg,eg⟩ := inverseKeep R' R P Q hf he z
  have hxg : ∀ᶠ v in 𝓝 x, G (Q.j (R'.keep v)) = P.j (R.keep v) := by
    rw [← hx] at eg
    filter_upwards [R.kept.continuous.continuousAt.eventually eg] with v hv
    rw [← he]; exact hv
  have emb := Q.emb.comp R'.kept
  rw [emb.isInducing.nhds_eq_comap] at hxg
  obtain ⟨S,hs,sub⟩ := Filter.mem_comap.mp hxg
  change S ∈ 𝓝 (Q.j (R'.keep x)) at hs
  rw [← he,hx] at hs
  have ct := P.emb.continuous.comp R.inserted.continuous
  have hmx := hm x
  rw [hx] at hmx
  filter_upwards [ct.continuousAt.eventually hmx,(hf.continuous.comp ct).continuousAt hs,
    R.inserted.continuous.continuousAt.eventually eg] with p hp hs' hg'
  change F (P.j (R.insert p)) ∈ S at hs'
  obtain ⟨y,hy⟩ := hp
  change Q.j y = F (P.j (R.insert p)) at hy
  obtain ⟨w|w,rfl⟩ := R'.quotientMap.surjective y
  · change Q.j (R'.keep w) = _ at hy
    rw [← hy] at hs'
    have eq : G (Q.j (R'.keep w)) = P.j (R.keep w) := sub (a := w) hs'
    rw [hy,hg'] at eq
    obtain ⟨v,_,rfl⟩ := (R.meet w p).mp (P.emb.injective eq.symm)
    obtain ⟨u,eu,eu'⟩ := onRim R R' v.swap
    exact ⟨_,by rw [Function.comp_apply,← eu',← eu,he]⟩
  · exact ⟨w,hy⟩

def xy (p : Wall q k) : V q × V k := (p.1.val,p.2.val)

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

lemma wallExtension (P : Presentation N m) (R : Replacement a N) :
    ∃ H : V q × V k → Euc m, ContDiff ℝ ∞ H ∧
      ∀ p, H (xy p) = P.j (R.insert p) := by
  apply extendPlot xy (by unfold xy; fun_prop) _ (P.j ∘ R.insert)
  · exact fun _ _ f x h => P.push ((R.insertSmooth _ _ _ f x rfl).mp h)
  · exact fun _ _ e => Prod.ext (Subtype.ext (congrArg Prod.fst e))
      (Subtype.ext (congrArg Prod.snd e))

/-- A smooth germ on the handle wall, fixed on the rim, with a local
smooth left inverse. The ambient maps need only preserve the wall locally. -/
structure WallGerm (q k : ℕ) where
  H : V q × V k → V q × V k
  smooth : ContDiff ℝ ∞ H
  fixed : ∀ z : Rim q k, H (xy (rim z)) = xy (rim z)
  inside : ∀ z : Rim q k, ∀ᶠ p in 𝓝 (rim z), H (xy p) ∈ range xy
  inverse : ∀ z : Rim q k, ∃ (G : V q × V k → V q × V k) (U : Set (V q × V k)),
    IsOpen U ∧ xy (rim z) ∈ U ∧ ContDiffOn ℝ ∞ G U ∧
      ∀ᶠ p in 𝓝 (rim z), G (H (xy p)) = xy p

def Extends (A : WallGerm q k) : Prop :=
  ∃ B : Change q k, (∀ z : Wall k q, B.block (free z) = free z) ∧
    ∀ z : Rim q k, ∀ᶠ p in 𝓝 (rim z), xy (B.foot p) = A.H (xy p)

lemma wallReduction (R : Replacement a N) (R' : Replacement a M)
    (ext : ∀ A : WallGerm q k, Extends A) : Compatible R R' := by
  obtain ⟨P⟩ := presentation N
  obtain ⟨Q⟩ := presentation M
  obtain ⟨F,hf,he,hm⟩ := extendKeep R' R P Q
  obtain ⟨J,hj,ej⟩ := wallExtension P R
  obtain ⟨K,hk,ek⟩ := wallExtension Q R'
  obtain ⟨I,hi,ei⟩ := inverseOnWall P (exchanged R)
  obtain ⟨D,hd,ed⟩ := inverseOnWall Q (exchanged R')
  change ∀ p, D (Q.j (R'.insert p)) = xy p at ed
  change ∀ p, I (P.j (R.insert p)) = xy p at ei
  let H := D ∘ F ∘ J
  have eq (z : Rim q k) : F (P.j (R.insert (rim z))) = Q.j (R'.insert (rim z)) := by
    obtain ⟨x,hx,hx'⟩ := onRim R R' z
    rw [← hx,← hx',he]
  have fixH (z : Rim q k) : H (xy (rim z)) = xy (rim z) := by
    simp only [H,Function.comp_apply,ej,eq,ed]
  have near (z : Rim q k) : ∀ᶠ p in 𝓝 (rim z),
      ∃ w, H (xy p) = xy w ∧ F (P.j (R.insert p)) = Q.j (R'.insert w) := by
    filter_upwards [extendInside R R' P Q hf he hm z] with p hp
    obtain ⟨w,hw⟩ := hp
    change Q.j (R'.insert w) = _ at hw
    exact ⟨w,by simp only [H,Function.comp_apply,ej,← hw,ed],hw.symm⟩
  have inv (z : Rim q k) : ∃ (G : V q × V k → V q × V k) (U : Set (V q × V k)),
      IsOpen U ∧ xy (rim z) ∈ U ∧ ContDiffOn ℝ ∞ G U ∧
        ∀ᶠ p in 𝓝 (rim z), G (H (xy p)) = xy p := by
    obtain ⟨G,U,ho,hu,hg,eg⟩ := inverseKeep R' R P Q hf he z
    refine ⟨I ∘ G ∘ K,K ⁻¹' U,ho.preimage hk.continuous,?_,
      hi.comp_contDiffOn (hg.comp hk.contDiffOn (fun _ h => h)),?_⟩
    · rw [mem_preimage,ek,← eq]; exact hu
    filter_upwards [near z,R.inserted.continuous.continuousAt.eventually eg] with p hp ht
    obtain ⟨w,hw,hw'⟩ := hp
    rw [Function.comp_apply,Function.comp_apply,hw,ek,← hw',ht,ei]
  let A : WallGerm q k := ⟨H,hd.comp (hf.comp hj),fixH,fun z =>
    (near z).mono fun _ hp => by obtain ⟨w,hw,_⟩ := hp; exact ⟨w,hw.symm⟩,inv⟩
  obtain ⟨B,hb,eb⟩ := ext A
  apply ofFoot R R' P Q hf he B hb
  intro z
  filter_upwards [near z,eb z] with p hp ep
  obtain ⟨w,hw,hw'⟩ := hp
  rw [← ek,ep]
  exact hw'.trans (by change _ = K (H (xy p)); rw [hw,ek])

end JointTopology.DualData.Marking

namespace JointTopology.DualData
open Marking
universe u
theorem markings_of_wall_extension
    (ext : ∀ {q k : ℕ}, 0 < q → 0 < k → ∀ A : WallGerm q k, Extends A) :
    markingsType.{u} :=
  markings_of_seam_changes fun hk hq R R' => wallReduction R R' (ext hq hk)
end JointTopology.DualData

namespace JointTopology.DualData.Marking
open HandleData Surgery.Radial Set Topology Filter
open scoped ContDiff
variable {q k : ℕ}

abbrev Space2 (q k : ℕ) := V q × V k

def rho (v : Space2 q k) : ℝ := ‖v.2‖
def proj (v : Space2 q k) : Space2 q k := (v.1,normalizeV v.2)

lemma tangent {x : Space2 q k} (hx : rho x = 1)
    {f : Space2 q k → Space2 q k} {L : Space2 q k →L[ℝ] Space2 q k}
    (hf : HasFDerivAt f L x) (fix : ∀ᶠ y in 𝓝 x, rho y = 1 → f y = y)
    {B : Space2 q k →L[ℝ] ℝ} (hb : HasFDerivAt rho B x)
    (v : Space2 q k) (hv : B v = 0) : L v = v := by
  have hn : rho x ≠ 0 := by rw [hx]; norm_num
  have hp := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have hq := hasFDerivAt_snd (𝕜 := ℝ) (p := x)
  have hd := hp.prodMk (((hasDerivAt_inv hn).comp_hasFDerivAt x hb).smul hq)
  have hx' : proj x = x := Prod.ext rfl (normalizeV_unit hx)
  have he : f ∘ proj =ᶠ[𝓝 x] proj := by
    have ct : ContinuousAt proj x := hd.continuousAt
    rw [← hx'] at fix
    filter_upwards [ct.eventually fix,hb.continuousAt.eventually (eventually_ne_nhds hn)] with y hy hy'
    exact hy (normalizeV_norm (norm_ne_zero_iff.mp hy'))
  have h := hf
  rw [← hx'] at h
  have D := (h.comp x hd).unique (hd.congr_of_eventuallyEq he)
  have h' := DFunLike.congr_fun D v
  simp [hv,hx] at h'
  exact h'

/-- A map fixing the face has identity derivative on its tangent space.
An inward displacement bounded below along one normal ray forces full rank. -/
lemma transverse {x : Space2 q k} (hx : rho x = 1)
    {f : Space2 q k → Space2 q k} {L : Space2 q k →L[ℝ] Space2 q k}
    (hf : HasFDerivAt f L x) (fix : ∀ᶠ y in 𝓝 x, rho y = 1 → f y = y)
    {c : ℝ} (hc : 0 < c)
    (bound : ∀ᶠ s : ℝ in 𝓝[>] 0, rho (f (x.1,(1-s) • x.2)) ≤ 1-c*s) :
    Function.Injective L := by
  have hn : x.2 ≠ 0 := norm_ne_zero_iff.mp (by change rho x ≠ 0; rw [hx]; norm_num)
  have hb := ((differentiableAt_snd (𝕜 := ℝ) (p := x)).norm ℝ hn).hasFDerivAt
  let B := fderiv ℝ (@rho q k) x
  have hB : HasFDerivAt rho B x := hb
  let v : Space2 q k := (0,-x.2)
  let r : ℝ → Space2 q k := fun s => (x.1,(1-s) • x.2)
  have hr : HasDerivAt r v 0 := by
    simpa [v,r] using! (hasDerivAt_const (0:ℝ) x.1).prodMk
      (((hasDerivAt_id (0:ℝ)).const_sub 1).smul_const x.2)
  have h0 : r 0 = x := by simp [r]
  have eq := fix.self_of_nhds hx
  have hD : HasDerivAt (rho ∘ f ∘ r) (B (L v)) 0 := by
    have h := hB
    rw [← eq] at h
    have t := h.comp x hf
    rw [← h0] at t
    exact t.comp_hasDerivAt 0 hr
  have neg : B (L v) ≤ -c := by
    apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.mp hD |>.mono_left
      (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ h => ne_of_gt h)))
    filter_upwards [bound,self_mem_nhdsWithin] with s hs hs'
    change 0 < s at hs'
    change rho (f (r s)) ≤ _ at hs
    simp only [zero_add,Function.comp_apply,h0,eq,hx,smul_eq_mul]
    rw [inv_mul_le_iff₀ hs']
    linarith
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  have t := tangent hx hf fix hB
  have hv := t (B w • v - B v • w) (by simp [mul_comm])
  have hz : B (L (B w • v - B v • w)) = 0 := by rw [hv]; simp [mul_comm]
  simp only [map_sub,map_smul,hw,smul_zero,sub_zero,smul_eq_mul] at hz
  exact (t w ((mul_eq_zero.mp hz).resolve_right (by linarith))).symm.trans hw

def unitX (x : Space2 q k) : Space2 q k := (normalizeV x.1,x.2)
def scaleX (x : Space2 q k) (v : Space2 q k) : Space2 q k := (‖x.1‖ • v.1,v.2)
def wallPath (A : WallGerm q k) (t : ℝ) (x : Space2 q k) : Space2 q k :=
  scaleX x (unitX ((1-t) • unitX x + t • A.H (unitX x)))

lemma scale_unit (x : Space2 q k) (h : x.1 ≠ 0) : scaleX x (unitX x) = x :=
  Prod.ext (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _) rfl

lemma unit_fix (x : Space2 q k) (h : ‖x.1‖ = 1) : unitX x = x :=
  Prod.ext (normalizeV_unit h) rfl

lemma unit_norm (x : Space2 q k) (h : x.1 ≠ 0) : ‖(unitX x).1‖ = 1 :=
  normalizeV_norm h

lemma unit_smooth : ContDiffOn ℝ ∞ (@unitX q k) {x | x.1 ≠ 0} := by
  have hu : ContDiffOn ℝ ∞ (fun x : Space2 q k => x.1) {x | x.1 ≠ 0} := contDiffOn_fst
  exact (((hu.norm ℝ (fun _ hz => hz)).inv (fun _ hz => norm_ne_zero_iff.mpr hz)).smul hu).prodMk
    contDiffOn_snd

variable (A : WallGerm q k)

lemma mix_fix (t : ℝ) (x : Space2 q k) (h : x.1 ≠ 0) (hy : rho x = 1) :
    (1-t) • unitX x + t • A.H (unitX x) = unitX x := by
  have e : A.H (unitX x) = unitX x :=
    A.fixed (⟨_,unit_norm _ h⟩,⟨x.2,hy⟩)
  rw [e,← add_smul,sub_add_cancel,one_smul]

lemma path_fix (t : ℝ) (x : Space2 q k) (h : x.1 ≠ 0) (hy : rho x = 1) :
    wallPath A t x = x := by
  rw [wallPath,mix_fix A t x h hy,unit_fix _ (unit_norm x h),scale_unit x h]

lemma path_smooth (t : ℝ) (x : Space2 q k) (h : x.1 ≠ 0) (hy : rho x = 1) :
    ∃ U, IsOpen U ∧ (t,x) ∈ U ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × Space2 q k => wallPath A p.1 p.2) U ∧
      ∀ p : ℝ × Space2 q k, p ∈ U → ‖(wallPath A p.1 p.2).1‖ = ‖p.2.1‖ := by
  let D := {p : ℝ × Space2 q k | p.2.1 ≠ 0}
  have ho : IsOpen D := isOpen_ne_fun continuous_snd.fst continuous_const
  let g := fun p : ℝ × Space2 q k => (1-p.1) • unitX p.2 + p.1 • A.H (unitX p.2)
  have hu : ContDiffOn ℝ ∞ (fun p : ℝ × Space2 q k => unitX p.2) D :=
    unit_smooth.comp contDiffOn_snd (fun _ h => h)
  have hg : ContDiffOn ℝ ∞ g D := ((contDiffOn_const.sub contDiffOn_fst).smul hu).add
    (contDiffOn_fst.smul (A.smooth.comp_contDiffOn hu))
  let U := D ∩ g ⁻¹' {x | x.1 ≠ 0}
  have hv : g (t,x) = unitX x := mix_fix A t x h hy
  refine ⟨U,hg.continuousOn.isOpen_inter_preimage ho
    (isOpen_ne_fun continuous_fst continuous_const),⟨h,?_⟩,?_,?_⟩
  · change (g (t,x)).1 ≠ 0
    rw [hv]; exact norm_ne_zero_iff.mp (by rw [unit_norm x h]; norm_num)
  · have hj : ContDiffOn ℝ ∞ (unitX ∘ g) U := unit_smooth.comp (hg.mono inter_subset_left)
      (fun _ h => h.2)
    have hf : ContDiffOn ℝ ∞ (fun p : ℝ × Space2 q k => p.2.1) U := contDiffOn_snd.fst
    exact ((hf.norm ℝ (fun _ h => h.1)).smul hj.fst).prodMk hj.snd
  · intro p hp
    change ‖‖p.2.1‖ • (unitX (g p)).1‖ = _
    rw [norm_smul,unit_norm _ hp.2,Real.norm_of_nonneg (norm_nonneg _),mul_one]


lemma xyEmb : IsEmbedding (@xy q k) :=
  IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal

def shell (q k : ℕ) := (univ : Set (V q)) ×ˢ Metric.closedBall (0 : V k) 1

lemma shellDiff : UniqueDiffOn ℝ (shell q k) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_convex (convex_closedBall _ _) ⟨0,
    mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ one_pos)⟩)

lemma xy_norm (z : Rim q k) : ‖(xy (rim z)).1‖ = 1 := z.1.property
lemma xy_ne (z : Rim q k) : (xy (rim z)).1 ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [xy_norm]; norm_num)
lemma xy_rho (z : Rim q k) : rho (xy (rim z)) = 1 := z.2.property

lemma unit_event (z : Rim q k) {P : Wall q k → Prop} (h : ∀ᶠ p in 𝓝 (rim z), P p) :
    ∀ᶠ x in 𝓝[shell q k] (xy (rim z)), x.1 ≠ 0 ∧ ∃ p, unitX x = xy p ∧ P p := by
  rw [xyEmb.isInducing.nhds_eq_comap] at h
  obtain ⟨S,hs,sub⟩ := mem_comap.mp h
  have ho : {x : Space2 q k | x.1 ≠ 0} ∈ 𝓝 (xy (rim z)) :=
    (isOpen_ne_fun continuous_fst continuous_const).mem_nhds (xy_ne z)
  have hu := unit_smooth.continuousOn.continuousAt ho
  rw [← unit_fix _ (xy_norm z)] at hs
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ho,
    mem_nhdsWithin_of_mem_nhds (hu hs)] with x hx hn he
  let p : Wall q k := (⟨_,unit_norm x hn⟩,⟨x.2,by simpa [Metric.mem_closedBall] using hx.2⟩)
  exact ⟨hn,p,rfl,sub (a := p) he⟩

lemma unit_scale (x v : Space2 q k) (h : x.1 ≠ 0) (hv : ‖v.1‖ = 1) :
    unitX (scaleX x v) = v := by
  refine Prod.ext ?_ rfl
  change normalizeV (‖x.1‖ • v.1) = _
  rw [normalizeV,norm_smul,hv,mul_one,Real.norm_of_nonneg (norm_nonneg _),
    inv_smul_smul₀ (norm_ne_zero_iff.mpr h)]

lemma pathEnd (x : Space2 q k) (h : ‖(A.H (unitX x)).1‖ = 1) :
    wallPath A 1 x = scaleX x (A.H (unitX x)) := by
  simp only [wallPath,sub_self,zero_smul,zero_add,one_smul,unit_fix _ h]

lemma endInj (z : Rim q k) {L : Space2 q k →L[ℝ] Space2 q k}
    (hf : HasFDerivAt (wallPath A 1) L (xy (rim z))) : Function.Injective L := by
  let x := xy (rim z)
  have hx := xy_ne z
  have h0 := path_fix A 1 x hx (xy_rho z)
  obtain ⟨G,U,ho,hu,hg,he⟩ := A.inverse z
  let g := fun y => scaleX y (G (unitX y))
  have du : DifferentiableAt ℝ unitX x :=
    (unit_smooth.contDiffAt ((isOpen_ne_fun continuous_fst continuous_const).mem_nhds hx)).differentiableAt
      (by simp)
  have dg : DifferentiableAt ℝ G (unitX x) := by
    rw [unit_fix x (xy_norm z)]
    exact (hg.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)
  have d : DifferentiableAt ℝ g x :=
    (((differentiableAt_fst.norm ℝ hx).smul (dg.comp x du).fst).prodMk (dg.comp x du).snd)
  have eq : g ∘ wallPath A 1 =ᶠ[𝓝[shell q k] x] id := by
    filter_upwards [unit_event z (he.and (A.inside z))] with y hy
    obtain ⟨hn,p,hp,eg,w,ew⟩ := hy
    have hw : ‖(A.H (unitX y)).1‖ = 1 := by rw [hp,← ew]; exact w.1.property
    change scaleX (wallPath A 1 y) (G (unitX (wallPath A 1 y))) = y
    rw [pathEnd A y hw,unit_scale y _ hn hw,hp,eg,← hp]
    have hn' : ‖(scaleX y (A.H (unitX y))).1‖ = ‖y.1‖ := by
      change ‖‖y.1‖ • _‖ = _
      rw [norm_smul,hw,mul_one,Real.norm_of_nonneg (norm_nonneg _)]
    rw [scaleX,hn']
    exact scale_unit _ hn
  have hx' : x ∈ shell q k := ⟨mem_univ _,by simp [Metric.mem_closedBall,x,xy,rim,z.2.property]⟩
  have d' : DifferentiableAt ℝ g (wallPath A 1 x) := h0.symm ▸ d
  have h := (shellDiff x hx').eq (d'.hasFDerivAt.comp x hf).hasFDerivWithinAt
    ((hasFDerivAt_id (𝕜 := ℝ) x).hasFDerivWithinAt.congr_of_eventuallyEq eq
      (eq.eq_of_nhdsWithin hx'))
  intro v w e
  exact (DFunLike.congr_fun h v).symm.trans
    ((congrArg (fderiv ℝ g (wallPath A 1 x)) e).trans (DFunLike.congr_fun h w))

lemma ray_near (z : Rim q k) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, A.H (z.1.val,(1-s) • z.2.val) ∈ range xy := by
  have h := A.inside z
  rw [xyEmb.isInducing.nhds_eq_comap] at h
  obtain ⟨S,hs,sub⟩ := mem_comap.mp h
  let r := fun s : ℝ => (z.1.val,(1-s) • z.2.val)
  have hc : Continuous r := by unfold r; fun_prop
  have h0 : r 0 = xy (rim z) := by simp [r,xy,rim]
  rw [← h0] at hs
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.continuousAt hs),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with s hs' hs0 hs1
  have hn : ‖(1-s) • z.2.val‖ ≤ 1 := by
    rw [norm_smul,z.2.property,Real.norm_of_nonneg (sub_nonneg.mpr (le_of_lt hs1)),mul_one]
    exact sub_le_self _ (le_of_lt hs0)
  exact sub (a := (z.1,⟨_,hn⟩)) hs'

lemma path_bound (t : unitInterval) (z : Rim q k) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, rho (wallPath A t (z.1.val,(1-s) • z.2.val)) ≤ 1-(1-t.val)*s := by
  filter_upwards [ray_near A z,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with s hs hs1
  obtain ⟨w,hw⟩ := hs
  let x : Space2 q k := (z.1.val,(1-s) • z.2.val)
  change rho (wallPath A t x) ≤ _
  rw [wallPath,unit_fix x z.1.property,← hw]
  change ‖(1-t.val) • ((1-s) • z.2.val) + t.val • w.2.val‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg t.property.1,
    Real.norm_of_nonneg (sub_nonneg.mpr t.property.2),
    Real.norm_of_nonneg (sub_nonneg.mpr (le_of_lt hs1)),z.2.property]
  have h := mul_le_mul_of_nonneg_left w.2.property t.property.1
  linarith

def Edge (q k : ℕ) := range (fun z : Rim q k => xy (rim z))
attribute [local instance] Surgery.Radial.sphereCompact
lemma edge_compact : IsCompact (Edge q k) :=
  isCompact_range (by unfold xy rim; fun_prop)

set_option maxHeartbeats 420000 in
lemma path_regular (a : unitInterval) (x : Space2 q k) (hx : x ∈ Edge q k) :
    ∃ j : OpenPartialHomeomorph (Space2 q k) (Space2 q k), x ∈ j.source ∧
      (j : Space2 q k → _) = wallPath A a ∧ ContDiffOn ℝ ∞ j.symm j.target := by
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨U,ho,hu,hd,_⟩ := path_smooth A a _ (xy_ne z) (xy_rho z)
  let V := Prod.mk a.val ⁻¹' U
  have hv : IsOpen V := ho.preimage (continuous_const.prodMk continuous_id)
  have hf : ContDiffOn ℝ ∞ (wallPath A a) V :=
    hd.comp (f := fun x => (a.val,x)) (contDiffOn_const.prodMk contDiffOn_id) (fun _ h => h)
  have h0 : xy (rim z) ∈ V := hu
  apply smoothInverse hv hf h0
  have d := ((hf.contDiffAt (hv.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
  rcases a.property.2.eq_or_lt with e|e
  · rw [e] at d ⊢
    exact endInj A z d
  refine transverse (x := xy (rim z)) (f := wallPath A a) (xy_rho z) d ?_ (sub_pos.mpr e) (path_bound A a z)
  filter_upwards [(show IsOpen {y : Space2 q k | y.1 ≠ 0} from isOpen_ne_fun continuous_fst continuous_const).mem_nhds (xy_ne z)] with y hy
  exact path_fix A a y hy

open scoped NNReal
section Small
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma smallGlobal {f : E → E} (hf : ContDiff ℝ ∞ f)
    (bound : ∀ x, ‖fderiv ℝ (f - id) x‖ < 1/2) :
    ∃ e : E ≃ₜ E, ⇑e = f ∧ ContDiff ℝ ∞ e.symm := by
  let l := ContinuousLinearEquiv.refl ℝ E
  have hl : LipschitzWith (1/2 : ℝ≥0) (f - id) :=
    lipschitzWith_of_nnnorm_fderiv_le ((hf.sub contDiff_id).differentiable (by simp))
      (fun x => by exact_mod_cast (bound x).le)
  have ha : ApproximatesLinearOn f (l : E →L[ℝ] E) univ (1/2) :=
    (lipschitzOnWith_univ.mpr hl).approximatesLinearOn
  have hc : Subsingleton E ∨ (1/2 : ℝ≥0) < ‖(l.symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h|h
    · exact .inl h
    · right
      change (1/2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
      rw [ContinuousLinearMap.nnnorm_id]; norm_num
  let e := ha.toHomeomorph f hc
  have he : ⇑e = f := rfl
  refine ⟨e,he,contDiff_iff_contDiffAt.mpr ?_⟩
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  have inj : Function.Injective (fderiv ℝ f x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have h := (fderiv ℝ (f - id) x).le_of_opNorm_le (bound x).le v
    rw [fderiv_sub (hf.differentiable (by simp) x) (differentiableAt_id),fderiv_id] at h
    simp [hv] at h
    exact norm_le_zero_iff.mp (by linarith)
  obtain ⟨j,hj,ej,hs⟩ := smoothInverse isOpen_univ hf.contDiffOn (mem_univ x) inj
  have hy : e x ∈ j.target := by rw [he,← ej]; exact j.map_source hj
  apply (hs.contDiffAt (j.open_target.mem_nhds hy)).congr_of_eventuallyEq
  filter_upwards [j.open_target.mem_nhds hy] with z hz
  exact e.symm_apply_eq.mpr (by rw [he,← ej,j.right_inv hz])

/-- A smooth perturbation of the identity with fixed compact support
is a global diffeomorphism for sufficiently small changes of time. -/
lemma smallFamily {f : ℝ × E → E} {K : Set E} (hk : IsCompact K)
    {a : ℝ} (ha : ∀ x, f (a,x) = x) (hout : ∀ t x, x ∉ K → f (t,x) = x)
    (hs : ∀ x ∈ K, ∀ᶠ p in 𝓝 (a,x), ContDiffAt ℝ ∞ f p) :
    ∀ᶠ t in 𝓝 a, ∃ e : E ≃ₜ E, (∀ x, e x = f (t,x)) ∧
      ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm := by
  let g := f - Prod.snd
  let D := fun p => (fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have eq (p : ℝ × E) (h : ContDiffAt ℝ ∞ f p) :
      fderiv ℝ ((fun y => f (p.1,y)) - id) p.2 = D p :=
      by
        have h0 : DifferentiableAt ℝ g p := (h.sub contDiffAt_snd).differentiableAt (by simp)
        have d := h0.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
        exact d.fderiv
  have near : ∀ᶠ t in 𝓝 a, ∀ x ∈ K, ContDiffAt ℝ ∞ f (t,x) ∧ ‖D (t,x)‖ < 1/2 := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    have h := (hs x hx).self_of_nhds
    have hz : D (a,x) = 0 := by
      rw [← eq _ h]
      simp [ha,show (fun y => y : E → E) = id from rfl]
    have cg : ContinuousAt (fderiv ℝ g) (a,x) :=
      ((h.sub contDiffAt_snd).fderiv_right (m := 1) (by simp)).continuousAt
    have cd : ContinuousAt D (a,x) := cg.clm_comp continuousAt_const
    exact (hs x hx).and (cd.norm.eventually (gt_mem_nhds (by dsimp only; rw [hz,norm_zero]; norm_num)))
  filter_upwards [near] with t ht
  let F := fun y => f (t,y)
  have same (x) (hx : x ∉ K) : F =ᶠ[𝓝 x] id :=
    (hk.isClosed.isOpen_compl.eventually_mem hx).mono fun y hy => hout t y hy
  have hd : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ K
    · exact (ht x hx).1.comp x (contDiffAt_const.prodMk contDiffAt_id)
    exact contDiffAt_id.congr_of_eventuallyEq (same x hx)
  obtain ⟨e,he,hi⟩ := smallGlobal hd (by
    intro x
    by_cases hx : x ∈ K
    · exact (eq (t,x) (ht x hx).1).symm ▸ (ht x hx).2
    have h : (F - id) =ᶠ[𝓝 x] (fun _ => 0) :=
      (same x hx).mono fun y hy => sub_eq_zero.mpr hy
    rw [h.fderiv_eq]; simp)
  exact ⟨e,fun x => congrFun he x,he.symm ▸ hd,hi⟩
end Small

def Regular (A : WallGerm q k) (a : ℝ) (x : Space2 q k) : Prop :=
  ContDiffAt ℝ ∞ (fun p : ℝ × Space2 q k => wallPath A p.1 p.2) (a,x) ∧
  ‖(wallPath A a x).1‖ = ‖x.1‖

lemma edge_fix (a : ℝ) (x : Space2 q k) (hx : x ∈ Edge q k) :
    wallPath A a x = x := by
  obtain ⟨z,rfl⟩ := hx
  exact path_fix A _ _ (xy_ne z) (xy_rho z)

lemma regNear (a : ℝ) (x : Space2 q k) (hx : x ∈ Edge q k) :
    ∀ᶠ p : ℝ × Space2 q k in 𝓝 (a,x), Regular A p.1 p.2 := by
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨U,ho,hu,hd,hr⟩ := path_smooth A a _ (xy_ne z) (xy_rho z)
  filter_upwards [ho.mem_nhds hu] with p hp
  exact ⟨hd.contDiffAt (ho.mem_nhds hp),hr p hp⟩

lemma pathInverse (a : unitInterval) :
    ∃ g : Space2 q k → Space2 q k, (∀ x ∈ Edge q k, g x = x) ∧
      (∀ x ∈ Edge q k, ∀ᶠ y in 𝓝 x, g (wallPath A a y) = y) ∧
      ∀ x ∈ Edge q k, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y ∧
        wallPath A a (g y) = y ∧ (rho y = 1 → g y = y) ∧ rho y ≠ 0 := by
  have inj : InjOn (wallPath A a) (Edge q k) :=
    fun x hx y hy e => (edge_fix A a x hx).symm.trans (e.trans (edge_fix A a y hy))
  obtain ⟨V,ho,hv,iv⟩ := inj.exists_isOpen_superset edge_compact
    (by
      intro x hx
      obtain ⟨j,hj,ej,_⟩ := path_regular A a x hx
      rw [← ej]; exact j.continuousAt hj)
    (by
      intro x hx
      obtain ⟨j,hj,ej,_⟩ := path_regular A a x hx
      rw [← ej]; exact ⟨_,j.open_source.mem_nhds hj,j.injOn⟩)
  let g := Function.invFunOn (wallPath A a) V
  have left (x) (hx : x ∈ V) : g (wallPath A a x) = x := iv.leftInvOn_invFunOn hx
  refine ⟨g,fun x hx => ?_,fun x hx => (ho.eventually_mem (hv hx)).mono left,?_⟩
  · simpa only [edge_fix A a x hx] using left x (hv hx)
  intro x hx
  obtain ⟨j,hj,ej,hs⟩ := path_regular A a x hx
  have fix : j x = x := by rw [ej]; exact edge_fix A _ x hx
  have ht := j.map_source hj
  rw [fix] at ht
  have hi : j.symm x = x := by simpa only [fix] using j.left_inv hj
  have near : g =ᶠ[𝓝 x] j.symm := by
    have hV := ho.mem_nhds (hv hx)
    rw [← hi] at hV
    filter_upwards [j.open_target.mem_nhds ht,(j.continuousAt_symm ht) hV] with y hy hy'
    have h := left (j.symm y) hy'
    rwa [← ej,j.right_inv hy] at h
  obtain ⟨z,rfl⟩ := hx
  have hn : ∀ᶠ y in 𝓝 (xy (rim z)), y.1 ≠ 0 ∧ rho y ≠ 0 :=
    ((isOpen_ne_fun continuous_fst continuous_const).eventually_mem (xy_ne z)).and
      ((continuous_snd.norm.continuousAt).eventually
        (eventually_ne_nhds (show rho (xy (rim z)) ≠ 0 by rw [xy_rho]; norm_num)))
  filter_upwards [eventually_eventually_nhds.mpr near,hn,j.open_target.mem_nhds ht,
    ho.mem_nhds (hv (mem_range_self z))] with y hy hy' hyt hyv
  refine ⟨(hs.contDiffAt (j.open_target.mem_nhds hyt)).congr_of_eventuallyEq hy,
    ?_,fun h => ?_,hy'.2⟩
  · rw [hy.self_of_nhds,← ej,j.right_inv hyt]
  · simpa only [path_fix A a y hy'.1 h] using left y hyv

def Good (A : WallGerm q k) (a : ℝ) (g : Space2 q k → Space2 q k) (x : Space2 q k) :=
  (ContDiffAt ℝ ∞ g x ∧ wallPath A a (g x) = x ∧ (rho x = 1 → g x = x) ∧ rho x ≠ 0) ∧
  ∀ᶠ p : ℝ × Space2 q k in 𝓝 (a,x), Regular A p.1 (g p.2)

lemma prepare (a : unitInterval) :
    ∃ (g : Space2 q k → Space2 q k) (V : Set (Space2 q k)), IsOpen V ∧ Edge q k ⊆ V ∧
      (∀ x ∈ Edge q k, ∀ᶠ y in 𝓝 x, g (wallPath A a y) = y) ∧
      ∀ x ∈ V, Good A a g x := by
  obtain ⟨g,hg,hl,hr⟩ := pathInverse A a
  refine ⟨g,interior {x | Good A a g x},isOpen_interior,?_,hl,fun _ h => interior_subset (s := {x | Good A a g x}) h⟩
  intro x hx
  have cg := (hr x hx).self_of_nhds.1.continuousAt
  have cr : ContinuousAt (fun p : ℝ × Space2 q k => (p.1,g p.2)) (a.val,x) :=
    continuousAt_fst.prodMk (cg.comp continuousAt_snd)
  have h := regNear A a x hx
  rw [← hg x hx] at h
  have h' : ∀ᶠ p : ℝ × Space2 q k in 𝓝 (a.val,x), Regular A p.1 (g p.2) := cr.eventually h
  apply mem_interior_iff_mem_nhds.mpr
  exact (hr x hx).and ((continuousAt_const.prodMk continuousAt_id).eventually
    (eventually_eventually_nhds.mpr h'))

lemma cutoff {V : Set (Space2 q k)} (ho : IsOpen V) (hv : Edge q k ⊆ V) :
    ∃ (χ : Space2 q k → ℝ) (K : Set (Space2 q k)), IsCompact K ∧ K ⊆ V ∧
      ContDiff ℝ ∞ χ ∧ (∀ x, x ∉ K → χ x = 0) ∧ ∀ x ∈ Edge q k, ∀ᶠ y in 𝓝 x, χ y = 1 := by
  obtain ⟨K,hk,hk',hs⟩ := exists_compact_between edge_compact ho hv
  obtain ⟨C,hc,hi,hc'⟩ := exists_compact_between edge_compact isOpen_interior hk'
  obtain ⟨χ,hχ,_,he,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hc.isClosed hc'
  refine ⟨χ,K,hk,hs,hχ,fun x hx => ?_,fun x hx => ?_⟩
  · apply Function.notMem_support.mp
    rw [he]; exact fun h => hx (interior_subset h)
  filter_upwards [mem_interior_iff_mem_nhds.mp (hi hx)] with y hy
  exact (h1 y).mp hy

def Move (e : Space2 q k ≃ₜ Space2 q k) : Prop :=
  ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧ (∀ x, ‖(e x).1‖ = ‖x.1‖) ∧
    ∀ x, rho x = 1 ∨ rho x = 0 → e x = x

def Related (A : WallGerm q k) (a b : ℝ) : Prop :=
  ∃ e : Space2 q k ≃ₜ Space2 q k, Move e ∧
    ∀ x ∈ Edge q k, ∀ᶠ y in 𝓝 x, e (wallPath A a y) = wallPath A b y

/-- In the image coordinates of the current slice, cut off the increment
in time. This preserves the first radius and fixes the opposite face. -/
lemma nearby (a : unitInterval) : ∀ᶠ t in 𝓝 a.val, Related A a t := by
  classical
  obtain ⟨g,V,ho,hv,hl,hg⟩ := prepare A a
  have hsub : Edge q k ⊆ V ∩ {x | x.1 ≠ 0} := by
    rintro _ ⟨z,rfl⟩; exact ⟨hv (mem_range_self z),xy_ne z⟩
  obtain ⟨χ,K,hk,hs',hχ,hout,h1⟩ := cutoff
    (ho.inter (isOpen_ne_fun continuous_fst continuous_const)) hsub
  have hs : K ⊆ V := hs'.trans inter_subset_left
  let time := fun p : ℝ × Space2 q k => a.val + χ p.2 * (p.1 - a.val)
  have ht : ContDiff ℝ ∞ time :=
    contDiff_const.add ((hχ.comp contDiff_snd).mul (contDiff_fst.sub contDiff_const))
  have ht0 (x) : time (a,x) = a.val := by simp [time]
  let f := fun p : ℝ × Space2 q k =>
    if p.2 ∈ V then wallPath A (time p) (g p.2) else p.2
  have fa (x) : f (a,x) = x := by
    by_cases h : x ∈ V
    · exact (ite_eq_left h).trans (by rw [ht0]; exact (hg x h).1.2.1)
    exact ite_eq_right h
  have fo (t x) (hx : x ∉ K) : f (t,x) = x := by
    by_cases h : x ∈ V
    · simp only [f,ite_eq_left h,time,hout x hx,zero_mul,add_zero]
      exact (hg x h).1.2.1
    exact ite_eq_right h
  have near (x) (hx : x ∈ K) : ∀ᶠ p in 𝓝 (a.val,x),
      ContDiffAt ℝ ∞ f p ∧ ‖(f p).1‖ = ‖p.2.1‖ := by
    have ct : Tendsto (fun p => (time p,p.2)) (𝓝 (a.val,x)) (𝓝 (a.val,x)) := by
      simpa only [ht0] using ((ht.continuous.prodMk continuous_snd).continuousAt
        (x := (a.val,x))).tendsto
    filter_upwards [ct.eventually (hg x (hs hx)).2,
      continuous_snd.continuousAt (ho.mem_nhds (hs hx))] with p hp hp'
    have h := hg p.2 hp'
    have r := h.2.self_of_nhds.2
    change ‖(wallPath A a (g p.2)).1‖ = _ at r
    rw [h.1.2.1] at r
    have eq : f =ᶠ[𝓝 p] fun z => wallPath A (time z) (g z.2) := by
      filter_upwards [continuous_snd.continuousAt (ho.mem_nhds hp')] with z hz
      exact ite_eq_left hz
    refine ⟨?_,by rw [eq.self_of_nhds]; exact hp.2.trans r.symm⟩
    exact (hp.1.comp (g := fun u : ℝ × Space2 q k => wallPath A u.1 u.2) p (ht.contDiffAt.prodMk (h.1.1.comp p contDiffAt_snd))).congr_of_eventuallyEq eq
  have nr : ∀ᶠ t in 𝓝 a.val, ∀ x ∈ K, ‖(f (t,x)).1‖ = ‖x.1‖ :=
    hk.eventually_forall_of_forall_eventually fun x hx => (near x hx).mono fun _ h => h.2
  filter_upwards [smallFamily hk fa fo (fun x hx => (near x hx).mono fun _ h => h.1),nr]
    with t he hr
  obtain ⟨e,ee,hd,hi⟩ := he
  refine ⟨e,⟨hd,hi,fun x => ?_,fun x h => ?_⟩,?_⟩
  · rw [ee]
    by_cases hx : x ∈ K
    · exact hr x hx
    rw [fo t x hx]
  · rw [ee]
    by_cases hx : x ∈ V
    · have hg' := (hg x hx).1
      have hy := h.resolve_right hg'.2.2.2
      by_cases hne : x.1 ≠ 0
      · rw [show f (t,x) = _ from ite_eq_left hx,hg'.2.2.1 hy,path_fix A _ _ hne hy]
      exact fo t x (fun hx => hne (hs' hx).2)
    exact ite_eq_right hx
  intro x hx
  have hc := ((path_regular A a x hx).choose.continuousAt
    (path_regular A a x hx).choose_spec.1)
  rw [(path_regular A a x hx).choose_spec.2.1] at hc
  have ct : Tendsto (wallPath A a) (𝓝 x) (𝓝 x) := by simpa only [edge_fix A a x hx] using hc.tendsto
  filter_upwards [hl x hx,ct.eventually (h1 x hx),ct (ho.mem_nhds (hv hx))] with y hy hy' hyv
  rw [ee]
  rw [show f (t,wallPath A a y) = _ from ite_eq_left hyv]
  simp only [time,hy',one_mul,add_sub_cancel,hy]

variable {A} {a b c : ℝ} {e : Space2 q k ≃ₜ Space2 q k}

lemma Move.symm (h : Move e) : Move e.symm :=
  ⟨h.2.1,h.1,fun x => by simpa using (h.2.2.1 (e.symm x)).symm,
    fun x hx => e.symm_apply_eq.mpr (h.2.2.2 x hx).symm⟩

lemma Related.symm (h : Related A a b) : Related A b a := by
  obtain ⟨e,he,h⟩ := h
  exact ⟨e.symm,he.symm,fun x hx => (h x hx).mono fun y hy => e.symm_apply_eq.mpr hy.symm⟩

lemma Related.trans (h : Related A a b) (h' : Related A b c) : Related A a c := by
  obtain ⟨e,he,h⟩ := h
  obtain ⟨g,hg,h'⟩ := h'
  refine ⟨e.trans g,⟨hg.1.comp he.1,he.2.1.comp hg.2.1,
    fun x => (hg.2.2.1 _).trans (he.2.2.1 x),
    fun x hx => (congrArg g (he.2.2.2 x hx)).trans (hg.2.2.2 x hx)⟩,?_⟩
  intro x hx
  filter_upwards [h x hx,h' x hx] with y hy hy'
  exact (congrArg g hy).trans hy'

theorem pathMove (A : WallGerm q k) : Related A 0 1 := by
  let D : Set unitInterval := {t | Related A 0 t}
  have step (a : unitInterval) : ∀ᶠ t : unitInterval in 𝓝 a, Related A a t :=
    continuous_subtype_val.continuousAt.eventually (nearby A a)
  have hc : IsClopen D := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun a ha =>
        (step a).mono fun _ h h' => ha (Related.trans h' h.symm)
    · exact isOpen_iff_mem_nhds.mpr fun a ha =>
        (step a).mono fun _ h => Related.trans ha h
  have h0 : (0 : unitInterval) ∈ D :=
    ⟨Homeomorph.refl _,⟨contDiff_id,contDiff_id,fun _ => rfl,fun _ _ => rfl⟩,
      fun _ _ => Eventually.of_forall fun _ => rfl⟩
  have h1 : (1 : unitInterval) ∈ D := hc.eq_univ ⟨_,h0⟩ ▸ mem_univ _
  exact h1

lemma Move.disk (h : Move e) (x : Space2 q k) (hx : rho x ≤ 1) :
    rho (e x) ≤ 1 := by
  rcases hx.eq_or_lt with hx|hx
  · rw [h.2.2.2 x (.inl hx),hx]
  by_contra! hl
  let r := fun t : ℝ => (x.1,t • x.2)
  have h0 : rho (e (r 0)) = 0 := by
    have hr : rho (r 0) = 0 := by simp [rho,r]
    rw [h.2.2.2 _ (.inr hr),hr]
  have h1 : 1 ≤ rho (e (r 1)) := by simpa [r] using hl.le
  have hc : Continuous (rho ∘ e ∘ r) :=
    (e.continuous.comp (show Continuous r by unfold r; fun_prop)).snd.norm
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (1:ℝ) ∈ Icc (rho (e (r 0))) (rho (e (r 1))) from ⟨h0.le.trans zero_le_one,h1⟩)
  have ht' : e (r t) = r t := e.injective (h.2.2.2 _ (.inl he))
  change rho (e (r t)) = 1 at he
  rw [ht'] at he
  have low : rho (r t) ≤ rho x := by
    change ‖t • x.2‖ ≤ ‖x.2‖
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  exact (low.trans_lt hx).ne he

open Surgery.Remark AttachTransport

lemma Move.restrict {X : Type} [TopologicalSpace X] (h : Move e)
    (i : X → Space2 q k) (hi : IsEmbedding i)
    (he : ∀ x, x ∈ range i ↔ e x ∈ range i) :
    ∃ u : X ≃ₜ X, Preserves (ambient i) (ambient i) u ∧ ∀ x, i (u x) = e (i x) := by
  let j := hi.toHomeomorph
  let u := j.trans ((e.subtype he).trans j.symm)
  have eq (x) : i (u x) = e (i x) :=
    congrArg Subtype.val (j.apply_symm_apply ((e.subtype he) (j x)))
  have eq' : i ∘ u = e ∘ i := funext eq
  refine ⟨u,?_,eq⟩
  intro _ n s f x _
  constructor
  · intro hp
    have t := ambient_comp hp isOpen_univ (mem_univ _) h.1.contDiffOn
    rw [← eq'] at t
    exact t
  intro hp
  have t := ambient_comp hp isOpen_univ (mem_univ _) h.2.1.contDiffOn
  obtain ⟨U,ho,hx,g,hg,eg⟩ := t
  exact ⟨U,ho,hx,g,hg,eg.mono fun y hy => by
    simpa only [Function.comp_apply,eq,Homeomorph.symm_apply_apply] using hy⟩

def coords (p : Handle q k) : Space2 q k := (p.1.val,p.2.val)

lemma coordsEmb : IsEmbedding (@coords q k) :=
  IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal

open SurgeryData
lemma Move.blockRange (h : Move e) (x : Space2 q k) (hx : x ∈ range coords) :
    e x ∈ range coords := by
  obtain ⟨p,rfl⟩ := hx
  exact ⟨(⟨_,(h.2.2.1 (coords p)).le.trans p.1.property⟩,⟨_,h.disk (coords p) p.2.property⟩),rfl⟩

lemma Move.wallRange (h : Move e) (x : Space2 q k) (hx : x ∈ range xy) :
    e x ∈ range xy := by
  obtain ⟨p,rfl⟩ := hx
  exact ⟨(⟨_,(h.2.2.1 (xy p)).trans p.1.property⟩,⟨_,h.disk (xy p) p.2.property⟩),rfl⟩

lemma Move.change (h : Move e) : ∃ B : Change q k,
    (∀ z : Wall k q, B.block (free z) = free z) ∧ ∀ p, xy (B.foot p) = e (xy p) := by
  obtain ⟨b,hb,eb⟩ := h.restrict coords coordsEmb fun x =>
    ⟨h.blockRange x,fun hx => by simpa using h.symm.blockRange _ hx⟩
  obtain ⟨w,hw,ew⟩ := h.restrict xy xyEmb fun x =>
    ⟨h.wallRange x,fun hx => by simpa using h.symm.wallRange _ hx⟩
  have hf (p : Handle q k) (hp : p ∈ freeFace q k) : b p = p :=
    coordsEmb.injective ((eb p).trans (h.2.2.2 _ (.inl hp)))
  refine ⟨⟨b,w,hb,hw,fun p => coordsEmb.injective ((eb _).trans (ew p).symm),?_⟩,
    fun z => hf (free z) z.1.property,ew⟩
  intro p
  constructor
  · intro hp
    exact b.injective (hf _ hp) ▸ hp
  · intro hp
    rw [hf _ hp]; exact hp

lemma extendWall (A : WallGerm q k) : Extends A := by
  obtain ⟨e,he,hw⟩ := pathMove A
  obtain ⟨B,hb,eb⟩ := he.change
  refine ⟨B,hb,fun z => ?_⟩
  have h := hw (xy (rim z)) ⟨z,rfl⟩
  filter_upwards [xyEmb.continuous.continuousAt.eventually h,A.inside z] with p hp hi
  obtain ⟨w,hw⟩ := hi
  have hx : ‖(xy p).1‖ = 1 := p.1.property
  have hn : ‖(A.H (unitX (xy p))).1‖ = 1 := by
    rw [unit_fix _ hx,← hw]; exact w.1.property
  have h0 : wallPath A 0 (xy p) = xy p := by
    simp only [wallPath,sub_zero,one_smul,zero_smul,add_zero,unit_fix _ hx,scaleX,hx]
  rw [h0] at hp
  rw [eb,hp,pathEnd A _ hn,unit_fix _ hx,scaleX,hx,one_smul]

end JointTopology.DualData.Marking

namespace JointTopology.DualData
universe u

theorem markings : markingsType.{u} :=
  markings_of_wall_extension fun _ _ => Marking.extendWall

end JointTopology.DualData
