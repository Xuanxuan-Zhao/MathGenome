import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DAnnulusSwap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DAnnulusCut
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.TensorLieDerivative

noncomputable section
namespace JointTopology.AnnulusSwap
open Cap HandleData GlueData SmoothManifolds ModelData Set Filter Topology
open AnnulusCut C3_1 DGlue RegularDomains
open private recoverPlot diffeoOpen from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
open private negPlot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
universe u
set_option maxHeartbeats 600000

section
variable {Y : Type u} [TopologicalSpace Y] {b : ModelKind} {T : Manifold 2 b Y}
  {M N : Body.{u} 2} {A : Closed.{u} 1} {w : ℝ}

lemma outside (closed : IsClosedManifold T) (cm : CompactSpace M.X)
    {i : M.X → Y} (hi : IsEmbedding i) (si : IsSmoothEmbedding M.smooth T i) :
    ∃ (N : Body.{u} 2) (j : N.X → Y), CompactSpace N.X ∧ IsEmbedding j ∧
      IsSmoothEmbedding N.smooth T j ∧ range j = (interior (range i))ᶜ ∧
      j '' boundary N.smooth = i '' boundary M.smooth := by
  have := T.topologicalManifold.hausdorff
  have := closed.1
  have cl := (isCompact_range hi.continuous).isClosed
  have reg : closure (interior (range i)) = range i := by
    refine Subset.antisymm (closure_minimal interior_subset cl) ?_
    rw [← (regular_domain_topology M.smooth T i closed.2 cl si).1]
    rintro _ ⟨x,rfl⟩
    exact image_closure_subset_closure_image hi.continuous
      ⟨x,TensorLieDerivative.manifold_interior_dense M.smooth x,rfl⟩
  obtain ⟨S,hS,bd⟩ := exterior closed.2 M i reg cl si
  exact ⟨⟨_,.halfSpace,S⟩,Subtype.val,isCompact_iff_compactSpace.mp
    isOpen_interior.isClosed_compl.isCompact,IsEmbedding.subtypeVal,hS,Subtype.range_val,bd⟩

/-- A compact domain with a two-sided chart, negative time pointing into the domain. -/
structure Cut (T : Manifold 2 b Y) (M : Body.{u} 2) (A : Closed.{u} 1)
    (i : M.X → Y) (w : ℝ) (q : A.X × Times w → Y) : Prop where
  compact : CompactSpace M.X
  embed : IsEmbedding i
  smooth : IsSmoothEmbedding M.smooth T i
  pos : 0 < w
  chart : openProduct (pair (charts A.smooth) (ambient Subtype.val)) (charts T) q
  side : ∀ z, q z ∈ range i ↔ z.2.val ≤ 0
  rim : i '' boundary M.smooth = range (fun x => q (x,⟨0,neg_lt_zero.mpr pos,pos⟩))
  param : Param A.smooth T (fun x => q (x,⟨0,neg_lt_zero.mpr pos,pos⟩))

variable {i : M.X → Y} {q : A.X × Times w → Y}

lemma Cut.otherSide (c : Cut T M A i w q) (z : A.X × Times w) :
    q z ∈ (interior (range i))ᶜ ↔ 0 ≤ z.2.val := by
  let t : A.X × Times w → ℝ := fun x => x.2.val
  have ot : IsOpenMap t := isOpen_Ioo.isOpenMap_subtype_val.comp isOpenMap_snd
  have ct : Continuous t := continuous_subtype_val.comp continuous_snd
  have eq : q ⁻¹' range i = t ⁻¹' Iic 0 := Set.ext c.side
  change z ∉ q ⁻¹' interior (range i) ↔ _
  rw [c.chart.1.isOpenMap.preimage_interior_eq_interior_preimage c.chart.1.continuous,eq,
    ← ot.preimage_interior_eq_interior_preimage ct,interior_Iic]
  exact not_lt (α := ℝ) (a := z.2.val) (b := 0)

lemma Cut.present (c : Cut T M A i w q) (closed : IsClosedManifold T)
    (cn : CompactSpace N.X) {j : N.X → Y} (hj : IsEmbedding j)
    (sj : IsSmoothEmbedding N.smooth T j) (rj : range j = (interior (range i))ᶜ)
    (bd : j '' boundary N.smooth = i '' boundary M.smooth) :
    ∃ (J : Input.{u} 1) (R : Joined J), Full J ∧ J.M = M ∧ J.N = N ∧ J.B = A ∧
      ∃ f, IsDiffeomorphism R.smooth T f := by
  have cm := c.compact
  have := T.topologicalManifold.hausdorff
  obtain ⟨F,hF,eF⟩ := makeFace (M := M) (A := A) c.embed c.smooth c.param c.rim
  obtain ⟨G,hG,eG⟩ := makeFace (M := N) (A := A) hj sj c.param (bd.trans c.rim)
  let l : Half w → Times w := fun s =>
    ⟨-s.val,neg_lt_neg s.property.2,(neg_nonpos.mpr s.property.1).trans_lt c.pos⟩
  let r : Half w → Times w := fun s =>
    ⟨s.val,(neg_lt_zero.mpr c.pos).trans_le s.property.1,s.property.2⟩
  have el : IsEmbedding l := IsEmbedding.subtypeVal.of_comp_iff.mp
    ((Homeomorph.neg ℝ).isEmbedding.comp IsEmbedding.subtypeVal)
  have er : IsEmbedding r := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  have left (z : A.X × Times w) : q z ∈ range i ↔ z.2 ∈ range l := by
    rw [c.side]
    exact ⟨fun h => ⟨⟨_,neg_nonneg.mpr h,by simpa using neg_lt_neg z.2.property.1⟩,
      Subtype.ext (neg_neg _)⟩,fun ⟨s,hs⟩ => hs ▸ neg_nonpos.mpr s.property.1⟩
  have right (z : A.X × Times w) : q z ∈ range j ↔ z.2 ∈ range r := by
    rw [rj,c.otherSide]
    exact ⟨fun h => ⟨⟨_,h,z.2.property.2⟩,rfl⟩,fun ⟨s,hs⟩ => hs ▸ s.property.1⟩
  obtain ⟨L,leq,lb,li,lp⟩ := halfCollar c.embed c.smooth F hF c.pos q c.chart eF l el
    (fun _ => neg_eq_zero) (fun _ _ _ g x _ => negPlot Subtype.val g x) left
  obtain ⟨R,req,rb,ri,rp⟩ := halfCollar hj sj G hG c.pos q c.chart eG r er
    (fun _ => Iff.rfl) (fun _ _ _ _ _ _ => Iff.rfl) right
  let J : Input.{u} 1 := ⟨M,N,cm,cn,A,A,F,G,⟨w,c.pos,L,lb,li,lp⟩,
    ⟨w,c.pos,R,rb,ri,rp⟩,id,identitySmooth _,id,identitySmooth _,fun _ => rfl,fun _ => rfl⟩
  have seam (a) := (eF a).trans (eG a).symm
  have meet (x y) : i x = j y ↔ ∃ a, F.map a = x ∧ G.map a = y := by
    refine ⟨fun e => ?_,by rintro ⟨a,rfl,rfl⟩; exact seam a⟩
    have m : i x ∈ range j := ⟨y,e.symm⟩
    rw [rj] at m
    have fr : i x ∈ frontier (range i) := ⟨subset_closure (mem_range_self x),m⟩
    have cl := (isCompact_range c.embed.continuous).isClosed
    rw [← (regular_domain_topology M.smooth T i closed.2 cl c.smooth).2] at fr
    change i x ∈ i '' boundary M.smooth at fr
    rw [← hF] at fr
    obtain ⟨_,⟨a,rfl⟩,eq⟩ := fr
    exact ⟨a,c.embed.injective eq,hj.injective ((seam a).symm.trans (eq.trans e))⟩
  have cont := c.embed.continuous.sumElim hj.continuous
  have sur : Function.Surjective (Sum.elim i j) := by
    intro y
    by_cases hy : y ∈ interior (range i)
    · obtain ⟨x,rfl⟩ := interior_subset hy
      exact ⟨.inl x,rfl⟩
    · obtain ⟨x,rfl⟩ : y ∈ range j := rj.symm ▸ (show y ∈ (interior (range i))ᶜ from hy)
      exact ⟨.inr x,rfl⟩
  let X : Space J := ⟨Y,closed.1,inferInstance,T.topologicalManifold.secondCountable,
    i,j,c.embed,hj,meet,cont.isClosedMap.isQuotientMap cont sur,q,c.chart.1,by
      intro z hz
      refine Eq.trans ?_ (leq (z.1,⟨-z.2.val,neg_nonneg.mpr hz,by simpa using neg_lt_neg z.2.property.1⟩)).symm
      exact congrArg q (Prod.ext rfl (Subtype.ext (neg_neg _).symm)),by
      intro z hz
      exact (req (z.1,⟨_,hz,z.2.property.2⟩)).symm⟩
  exact ⟨J,⟨X,b,T,closed,c.smooth,sj,c.chart⟩,⟨hF,hG⟩,rfl,rfl,rfl,id,
    identitySmooth _,id,identitySmooth _,fun _ => rfl,fun _ => rfl⟩
end

section
variable {C D E : Input.{u} 1}

lemma off (P : Joined C) (h : Full C) (x : C.M.X) :
    P.space.i x ∉ range P.space.j ↔ x ∉ boundary C.M.smooth := by
  rw [← h.1]
  refine ⟨?_,leftOnly P.space⟩
  rintro hn ⟨a,rfl⟩
  exact hn ⟨_,((P.space.meet _ _).mpr ⟨a,rfl,rfl⟩).symm⟩

lemma openImage (P : Joined C) (h : Full C) {s : Set C.M.X}
    (o : IsOpen s) (avoid : ∀ x ∈ s, x ∉ boundary C.M.smooth) :
    IsOpen (P.space.i '' s) := by
  obtain ⟨U,ho,hu⟩ := P.space.left.isInducing.isOpen_iff.mp o
  have eq : P.space.i '' s = U ∩ (range P.space.j)ᶜ := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨show x ∈ P.space.i ⁻¹' U by rw [hu]; exact hx,(off P h x).mpr (avoid x hx)⟩
    · rintro ⟨hy,hn⟩
      obtain ⟨x,rfl⟩ := (allSides P.space y).resolve_right hn
      exact ⟨x,by rw [← hu]; exact hy,rfl⟩
  rw [eq]
  exact ho.inter (openLeft P.space)

lemma transfer {M : Body.{u} 2} {A : Closed.{u} 1} {w : ℝ}
    (P : Joined C) (Q : Joined D) (hc : Full C) (hd : Full D) (eq : D.M = C.M)
    {i : M.X → P.space.Y} {q : A.X × Times w → P.space.Y}
    (c : Cut P.smooth M A i w q)
    (ai : ∀ x, i x ∉ range P.space.j) (aq : ∀ z, q z ∉ range P.space.j) :
    ∃ (g : M.X → C.M.X) (t : A.X × Times w → C.M.X)
      (g' : M.X → D.M.X) (t' : A.X × Times w → D.M.X),
      HEq g g' ∧ HEq t t' ∧ P.space.i ∘ g = i ∧ P.space.i ∘ t = q ∧
      (∀ x, Q.space.i (g' x) ∉ range Q.space.j) ∧
      Cut Q.smooth M A (Q.space.i ∘ g') w (Q.space.i ∘ t') := by
  rcases D with ⟨B,N,cm,cn,X,Y,F,G,L,R,h,d⟩
  change B = C.M at eq
  subst B
  choose g eg using fun x => (allSides P.space (i x)).resolve_right (ai x)
  choose t et using fun z => (allSides P.space (q z)).resolve_right (aq z)
  have ei : P.space.i ∘ g = i := funext eg
  have eq : P.space.i ∘ t = q := funext et
  have hg : IsEmbedding g := P.space.left.of_comp_iff.mp (ei.symm ▸ c.embed :
    IsEmbedding (P.space.i ∘ g))
  have ht : IsEmbedding t := P.space.left.of_comp_iff.mp (by rw [eq]; exact c.chart.1.isEmbedding)
  have sg := (paramEmb P.left).lift (f := g) (by rw [ei]; exact paramEmb c.smooth) hg.continuous
  have := c.compact
  have ot : IsOpen (range t) := by
    have e : range t = P.space.i ⁻¹' range q := by
      rw [← eq,range_comp,preimage_image_eq _ P.space.left.injective]
    rw [e]
    exact c.chart.1.isOpen_range.preimage P.space.left.continuous
  have oq : IsOpen (range (Q.space.i ∘ t)) := by
    rw [range_comp]
    apply openImage Q hd ot
    rintro _ ⟨z,rfl⟩
    exact (off P hc _).mp (by rw [et]; exact aq z)
  have av (x) : Q.space.i (g x) ∉ range Q.space.j :=
    (off Q hd _).mpr ((off P hc _).mp (by rw [eg]; exact ai x))
  refine ⟨g,t,g,t,HEq.rfl,HEq.rfl,ei,eq,av,c.compact,Q.space.left.comp hg,
    (sg.comp (paramEmb Q.left)).embedding,c.pos,⟨⟨Q.space.left.comp ht,oq⟩,?_⟩,?_,?_,?_⟩
  · intro z n s f x _
    have a := c.chart.2 _ n s f x rfl
    rw [← eq] at a
    exact a.trans ((show charts P.smooth s (P.space.i ∘ t ∘ f) x ↔
      charts C.M.smooth s (t ∘ f) x from ⟨recoverPlot P.space.left P.left,smoothPlots P.left.1⟩).trans
        ⟨smoothPlots Q.left.1,recoverPlot Q.space.left Q.left⟩)
  · intro z
    have a := c.side z
    rw [← eq,← ei,range_comp,Function.comp_apply,P.space.left.injective.mem_set_image] at a
    rw [range_comp,Function.comp_apply,Q.space.left.injective.mem_set_image]
    exact a
  · let u := fun a : A.X => t (a,⟨0,neg_lt_zero.mpr c.pos,c.pos⟩)
    have e : P.space.i '' (g '' boundary M.smooth) = P.space.i '' range u := by
      rw [image_image,← range_comp]
      exact (show (P.space.i ∘ g) '' boundary M.smooth = range (P.space.i ∘ u) by
        rw [ei,c.rim]; exact congrArg range (funext fun x => (et _).symm))
    have e' := Set.image_injective.mpr P.space.left.injective e
    rw [image_comp,e',← range_comp]
    rfl
  · let u := fun a : A.X => t (a,⟨0,neg_lt_zero.mpr c.pos,c.pos⟩)
    have a : Param A.smooth P.smooth (P.space.i ∘ u) := by
      rw [show P.space.i ∘ u = _ from funext fun x => et (x,⟨0,neg_lt_zero.mpr c.pos,c.pos⟩)]
      exact c.param
    have cu := P.space.left.isInducing.continuous_iff.mpr
      (continuous_iff_continuousAt.mpr fun x => (a.sm x).1)
    exact ((paramEmb P.left).lift a cu).comp (paramEmb Q.left)

lemma narrow (P : Joined C) (A : Joined E) {e : A.space.Y → P.space.Y}
    (de : IsDiffeomorphism A.smooth P.smooth e) (fe : Full E)
    (away : ∀ x, e (A.space.i x) ∉ range P.space.j) :
    ∃ (w : ℝ) (q : E.A.X × Times w → P.space.Y),
      Cut P.smooth E.M E.A (e ∘ A.space.i) w q ∧ ∀ z, q z ∉ range P.space.j := by
  have := E.A.closed.1
  let z : Ioo (-E.L.width) E.R.width := ⟨0,neg_lt_zero.mpr E.L.pos,E.R.pos⟩
  let f := e ∘ A.space.seam
  have base (x : E.A.X) : f (x,z) = e (A.space.i (E.F.map x)) := by
    unfold f
    rw [Function.comp_apply,A.space.minus (x,z) le_rfl]
    simp [z,E.L.base]
  have hf := (diffeoOpen de).comp A.space.patch
  have sub : (univ : Set E.A.X) ×ˢ {z} ⊆ f ⁻¹' (range P.space.j)ᶜ := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    change t = z at ht
    subst t
    change f (x,z) ∉ range P.space.j
    rw [base]
    exact away _
  obtain ⟨U,V,_,ov,su,sv,sub'⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    ((openLeft P.space).preimage hf.continuous) sub
  obtain ⟨W,ow,rfl⟩ := isOpen_induced_iff.mp ov
  obtain ⟨w,hw,sw⟩ := Metric.mem_nhds_iff.mp ((ow.inter isOpen_Ioo).mem_nhds
    (show (0 : ℝ) ∈ W ∩ Ioo (-E.L.width) E.R.width from ⟨sv (mem_singleton z),z.property⟩))
  have mem (t : Times w) := sw (show t.val ∈ Metric.ball (0:ℝ) w by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]; exact t.property)
  let k : Times w → Ioo (-E.L.width) E.R.width := fun t => ⟨_,(mem t).2⟩
  let u := Prod.map (id : E.A.X → E.A.X) k
  have hk : IsOpenEmbedding k := IsOpenEmbedding.of_comp k isOpen_Ioo.isOpenEmbedding_subtypeVal
    isOpen_Ioo.isOpenEmbedding_subtypeVal
  let q := f ∘ u
  have hi := (diffeoOpen de).isEmbedding.comp A.space.left
  have sm : IsSmoothEmbedding E.M.smooth P.smooth (e ∘ A.space.i) := by
    have := E.cm
    have m : ∀ x, matchesAt (charts E.M.smooth) (charts P.smooth) (e ∘ A.space.i) x := by
      intro x d s g y _
      exact (show charts E.M.smooth s g y ↔ charts A.smooth s (A.space.i ∘ g) y from
        ⟨smoothPlots A.left.1,recoverPlot A.space.left A.left⟩).trans (diffeoPlots de _ _)
    exact embeddingOfMatches hi (smoothOfMatches hi.continuous m) m
  have b : (fun x => q (x,⟨0,neg_lt_zero.mpr hw,hw⟩)) = (e ∘ A.space.i) ∘ E.F.map :=
    funext base
  refine ⟨w,q,⟨E.cm,hi,sm,hw,⟨hf.comp (IsOpenEmbedding.id.prodMap hk),?_⟩,?_,?_,?_⟩,
    fun x => sub' (a := u x) ⟨su (mem_univ _),(mem x.2).1⟩⟩
  · intro x d s g y _
    exact (A.seam.2 _ d s (u ∘ g) y rfl).trans (diffeoPlots de _ _)
  · intro x
    change e (A.space.seam (u x)) ∈ range (e ∘ A.space.i) ↔ _
    rw [range_comp,(diffeoOpen de).injective.mem_set_image]
    refine ⟨?_,fun h => ⟨_,(A.space.minus (u x) h).symm⟩⟩
    rintro ⟨a,ha⟩
    by_contra! h
    obtain ⟨y,_,hy⟩ := (A.space.meet _ _).mp (ha.trans (A.space.plus (u x) h.le))
    have t := (E.R.inward _).mp (hy ▸ (show E.G.map (E.h y) ∈ boundary E.N.smooth from
      (E.G.incl _).property))
    exact h.ne' t
  · rw [b,range_comp,fe.1]
  · rw [b]
    exact (faceParam E.F).comp (paramEmb sm)

end

open private pullLocal from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap

section Frame
variable {X B I Y Z : Type u} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace I] [TopologicalSpace Y] [TopologicalSpace Z]
    {b d : ModelKind} {T : Manifold 2 b Y} {U : Manifold 2 d Z}

/-- Common coordinates on the punctured side of two different closed surfaces. -/
structure Frame (T : Manifold 2 b Y) (P : Plots X) (Q : Plots B) (R : Plots I)
    (s : Set Y) where
  a : X → Y
  bmap : B → Y
  seam : I → Y
  ha : IsEmbedding a
  hb : IsEmbedding bmap
  ma : ∀ x, matchesAt P (charts T) a x
  mb : ∀ x, matchesAt Q (charts T) bmap x
  ms : openProduct R (charts T) seam
  cover : range a ∪ range bmap = s
  cross : ∀ y ∈ range a, y ∈ range bmap → y ∈ range seam
  within : range seam ⊆ s

variable {P : Plots X} {Q : Plots B} {R : Plots I} {s : Set Y} {t : Set Z}

def Frame.map (F : Frame T P Q R s) := Sum.elim F.a F.bmap

lemma Frame.cont (F : Frame T P Q R s) : Continuous F.map :=
  F.ha.continuous.sumElim F.hb.continuous

lemma Frame.sur (F : Frame T P Q R s) : range F.map = s := by
  refine Eq.trans ?_ F.cover
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    cases x with
    | inl x => exact Or.inl ⟨x,rfl⟩
    | inr x => exact Or.inr ⟨x,rfl⟩
  · rintro (⟨x,rfl⟩|⟨x,rfl⟩)
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr x,rfl⟩

lemma localFactor {W : Type u} {A : Type} [TopologicalSpace A] {i : W → Y}
    {g : A → Y} {x : A} (cg : ContinuousAt g x) (mem : ∀ a, g a ∈ s)
    {t' : Set Y} (hx : g x ∉ t') (cl : IsClosed t') (cov : s ⊆ range i ∪ t') :
    ∃ h : A → W, i ∘ h =ᶠ[𝓝 x] g := by
  have a := (cov (mem x)).resolve_right hx
  obtain ⟨y,_⟩ := a
  have : Nonempty W := ⟨y⟩
  refine ⟨Function.invFun i ∘ g,?_⟩
  filter_upwards [cg.eventually (cl.isOpen_compl.mem_nhds hx)] with z hz
  exact Function.invFun_eq ((cov (mem z)).resolve_right hz)

variable [CompactSpace X] [CompactSpace B]

lemma Frame.plots (F : Frame T P Q R s) (G : Frame U P Q R t)
    {n : ℕ} {D : Set (ModelData.Euclidean n)} {x : D} {g : D → Y} {h : D → Z}
    (ag : ∀ z a, F.map a = g z → G.map a = h z)
    (se : ∀ z a, F.seam a = g z → G.seam a = h z)
    (mem : ∀ z, g z ∈ s) (pg : charts T D g x) : charts U D h x := by
  have := T.topologicalManifold.hausdorff
  by_cases m : g x ∈ range F.seam
  · obtain ⟨k,ek⟩ := pullLocal pg.1 (F.ms.1.isOpen_range.mem_nhds m)
    have pk := (F.ms.2 _ n D k x rfl).mpr ((chartsCongr T ek).mpr pg)
    have e : G.seam ∘ k =ᶠ[𝓝 x] h := ek.mono fun z hz => se z _ hz
    exact (chartsCongr U e).mp ((G.ms.2 _ n D k x rfl).mp pk)
  by_cases a : g x ∈ range F.a
  · obtain ⟨k,ek⟩ := localFactor pg.1 mem (fun b => m (F.cross _ a b))
      (isCompact_range F.hb.continuous).isClosed F.cover.ge
    have pk := (F.ma _ n D k x rfl).mpr ((chartsCongr T ek).mpr pg)
    have e : G.a ∘ k =ᶠ[𝓝 x] h := ek.mono fun z hz => ag z (.inl (k z)) hz
    exact (chartsCongr U e).mp ((G.ma _ n D k x rfl).mp pk)
  · obtain ⟨k,ek⟩ := localFactor pg.1 mem a (isCompact_range F.ha.continuous).isClosed
      (show s ⊆ range F.bmap ∪ range F.a by rw [union_comm,F.cover])
    have pk := (F.mb _ n D k x rfl).mpr ((chartsCongr T ek).mpr pg)
    have e : G.bmap ∘ k =ᶠ[𝓝 x] h := ek.mono fun z hz => ag z (.inr (k z)) hz
    exact (chartsCongr U e).mp ((G.mb _ n D k x rfl).mp pk)

lemma Frame.transport (F : Frame T P Q R s) (G : Frame U P Q R t)
    (mix : ∀ x y, F.a x = F.bmap y ↔ G.a x = G.bmap y)
    (strip : ∀ z, ∃ a, F.map a = F.seam z ∧ G.map a = G.seam z)
    {M : Body.{u} 2} (cm : CompactSpace M.X) {i : M.X → Y}
    (hi : IsEmbedding i) (si : IsSmoothEmbedding M.smooth T i) (ri : range i = s) :
    ∃ j : M.X → Z, IsEmbedding j ∧ IsSmoothEmbedding M.smooth U j ∧ range j = t := by
  have := U.topologicalManifold.hausdorff
  have := M.smooth.topologicalManifold.hausdorff
  have ker (a b) : F.map a = F.map b ↔ G.map a = G.map b := by
    cases a <;> cases b
    · exact F.ha.injective.eq_iff.trans G.ha.injective.eq_iff.symm
    · exact mix _ _
    · exact eq_comm.trans ((mix _ _).trans eq_comm)
    · exact F.hb.injective.eq_iff.trans G.hb.injective.eq_iff.symm
  choose p ep using fun x => (show i x ∈ range F.map by rw [F.sur,← ri]; exact mem_range_self x)
  choose r er using fun a => (show F.map a ∈ range i by exact (F.sur.trans ri.symm).le (mem_range_self a))
  let j := G.map ∘ p
  have ag (x a) : F.map a = i x ↔ G.map a = j x := by rw [← ep x]; exact ker _ _
  have se (x z) : F.seam z = i x ↔ G.seam z = j x := by
    obtain ⟨a,e,f⟩ := strip z
    rw [← e,← f,ag]
  have inj : Function.Injective j := fun x y h => hi.injective
    ((ep x).symm.trans ((ag y _).mpr h))
  have cr : Continuous r := hi.isInducing.continuous_iff.mpr
    (by rw [show i ∘ r = F.map from funext er]; exact F.cont)
  have sr : Function.Surjective r := fun x => ⟨p x,hi.injective ((er _).trans (ep x))⟩
  have ej : j ∘ r = G.map := funext fun a => ((ag _ a).mp (er a).symm).symm
  have cj := (cr.isClosedMap.isQuotientMap cr sr).continuous_iff.mpr
    (show Continuous (j ∘ r) by rw [ej]; exact G.cont)
  have hj := (cj.isClosedEmbedding inj).isEmbedding
  have rj : range j = t := by exact (show range j = range (j ∘ r) by rw [range_comp j r,sr.range_eq,image_univ]).trans ((congrArg range ej).trans G.sur)
  have m : ∀ x, matchesAt (charts M.smooth) (charts U) j x := by
    intro x n D g y _
    have k : charts T D (i ∘ g) y ↔ charts U D (j ∘ g) y :=
      ⟨F.plots G (fun z a => (ag (g z) a).mp) (fun z a => (se (g z) a).mp)
        (fun z => ri ▸ (mem_range_self (f := i) (g z))),
       G.plots F (fun z a => (ag (g z) a).mpr) (fun z a => (se (g z) a).mpr)
        (fun z => rj ▸ (mem_range_self (f := j) (g z)))⟩
    exact (show charts M.smooth D g y ↔ charts T D (i ∘ g) y from
      ⟨smoothPlots si.1,recoverPlot hi si⟩).trans k
  exact ⟨j,hj,embeddingOfMatches hj (smoothOfMatches cj m) m,rj⟩
end Frame

section Plug
variable {Y : Type u} [TopologicalSpace Y] {b : ModelKind} {T : Manifold 2 b Y}
  {M N : Body.{u} 2} {A : Closed.{u} 1} {w : ℝ}

/-- The inner piece sits at positive signed times. -/
structure Plug (T : Manifold 2 b Y) (N : Body.{u} 2) (j : N.X → Y) : Prop where
  compact : CompactSpace N.X
  embed : IsEmbedding j
  smooth : IsSmoothEmbedding N.smooth T j
  strip : ∃ (A : Closed.{u} 1) (w : ℝ) (q : A.X × Times w → Y) (hw : 0 < w),
    openProduct (pair (charts A.smooth) (ambient Subtype.val)) (charts T) q ∧
    (∀ z, q z ∈ range j ↔ 0 ≤ z.2.val) ∧
    j '' boundary N.smooth = range (fun x => q (x,⟨0,neg_lt_zero.mpr hw,hw⟩)) ∧
    Param A.smooth T (fun x => q (x,⟨0,neg_lt_zero.mpr hw,hw⟩))

variable {j : N.X → Y}

lemma Plug.present (c : Plug T N j) (closed : IsClosedManifold T)
    (cm : CompactSpace M.X) {i : M.X → Y} (hi : IsEmbedding i)
    (si : IsSmoothEmbedding M.smooth T i) (ri : range i = (interior (range j))ᶜ) :
    ∃ (J : Input.{u} 1) (R : Joined J), Full J ∧ J.M = M ∧ J.N = N ∧
      ∃ f, IsDiffeomorphism R.smooth T f := by
  have := T.topologicalManifold.hausdorff
  have := c.compact
  have cl := (isCompact_range c.embed.continuous).isClosed
  have cli := (isCompact_range hi.continuous).isClosed
  have reg : closure (interior (range j)) = range j := by
    refine Subset.antisymm (closure_minimal interior_subset cl) ?_
    rw [← (regular_domain_topology N.smooth T j closed.2 cl c.smooth).1]
    rintro _ ⟨x,rfl⟩
    exact image_closure_subset_closure_image c.embed.continuous
      ⟨x,TensorLieDerivative.manifold_interior_dense N.smooth x,rfl⟩
  have bd : i '' boundary M.smooth = j '' boundary N.smooth := by
    exact (regular_domain_topology M.smooth T i closed.2 cli si).2.trans
      (Eq.trans (by rw [ri,frontier_compl,frontier,reg,interior_interior,
        show range j \ interior (range j) = frontier (range j) by rw [frontier,cl.closure_eq]])
        (regular_domain_topology N.smooth T j closed.2 cl c.smooth).2.symm)
  obtain ⟨A,w,q,hw,hq,side,rim,p⟩ := c.strip
  have neg (z : A.X × Times w) : q z ∈ range i ↔ z.2.val ≤ 0 := by
    let t : A.X × Times w → ℝ := fun x => x.2.val
    have ot : IsOpenMap t := isOpen_Ioo.isOpenMap_subtype_val.comp isOpenMap_snd
    have ct : Continuous t := continuous_subtype_val.comp continuous_snd
    have eq : q ⁻¹' range j = t ⁻¹' Ici 0 := Set.ext side
    rw [ri]
    change z ∉ q ⁻¹' interior (range j) ↔ _
    rw [hq.1.isOpenMap.preimage_interior_eq_interior_preimage hq.1.continuous,eq,
      ← ot.preimage_interior_eq_interior_preimage ct,interior_Ici]
    exact not_lt (α := ℝ) (a := 0) (b := z.2.val)
  have cut : Cut T M A i w q := ⟨cm,hi,si,hw,hq,neg,bd.trans rim,p⟩
  obtain ⟨J,R,f,m,n,_,d⟩ := cut.present closed c.compact c.embed c.smooth
    (by rw [ri,interior_compl,reg,compl_compl]) bd.symm
  exact ⟨J,R,f,m,n,d⟩
end Plug

section Refill
variable {C H : Input.{u} 1} {M : Body.{u} 2} {P : Joined C} {i : M.X → P.space.Y}

structure Refill (P : Joined C) (i : M.X → P.space.Y) (H : Input.{u} 1) where
  full : Full H
  j : H.M.X → P.space.Y
  emb : IsEmbedding j
  sm : IsSmoothEmbedding H.M.smooth P.smooth j
  ran : range j = (interior (range i))ᶜ
  edge : ∀ x, x ∈ boundary H.M.smooth ↔ j x ∈ range i

lemma rightEdge (P : Joined C) (hc : Full C) (x : C.N.X) :
    P.space.j x ∈ range P.space.i ↔ x ∈ boundary C.N.smooth := by
  rw [← hc.2]
  constructor
  · rintro ⟨y,e⟩
    obtain ⟨a,_,h⟩ := (P.space.meet y x).mp e
    exact ⟨_,h⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨k,_,_,r⟩ := C.diffeo.2
    exact ⟨_,(P.space.meet _ _).mpr ⟨k b,rfl,congrArg C.G.map (r b)⟩⟩

lemma innerStrip (P : Joined C) {U : Set P.space.Y} (o : IsOpen U)
    (sub : range P.space.j ⊆ U) (hc : Full C) :
    ∃ (w : ℝ) (q : C.A.X × Times w → P.space.Y) (hw : 0 < w),
      openProduct (pair (charts C.A.smooth) (ambient Subtype.val)) (charts P.smooth) q ∧
      (∀ z, q z ∈ range P.space.j ↔ 0 ≤ z.2.val) ∧
      P.space.j '' boundary C.N.smooth = range (fun x => q (x,⟨0,neg_lt_zero.mpr hw,hw⟩)) ∧
      Param C.A.smooth P.smooth (fun x => q (x,⟨0,neg_lt_zero.mpr hw,hw⟩)) ∧ range q ⊆ U := by
  have := C.A.closed.1
  let z : Ioo (-C.L.width) C.R.width := ⟨0,neg_lt_zero.mpr C.L.pos,C.R.pos⟩
  have base (x : C.A.X) : P.space.seam (x,z) = P.space.i (C.F.map x) := by
    rw [P.space.minus (x,z) le_rfl]
    simp [z,C.L.base]
  have meet (x) : P.space.i (C.F.map x) = P.space.j (C.G.map (C.h x)) :=
    (P.space.meet _ _).mpr ⟨x,rfl,rfl⟩
  have sub' : (univ : Set C.A.X) ×ˢ {z} ⊆ P.space.seam ⁻¹' U := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    change t = z at ht
    subst t
    exact sub ⟨_,((base x).trans (meet x)).symm⟩
  obtain ⟨_,V,_,ov,su,sv,hv⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (o.preimage P.space.patch.continuous) sub'
  obtain ⟨W,ow,rfl⟩ := isOpen_induced_iff.mp ov
  obtain ⟨w,hw,sw⟩ := Metric.mem_nhds_iff.mp ((ow.inter isOpen_Ioo).mem_nhds
    (show (0 : ℝ) ∈ W ∩ Ioo (-C.L.width) C.R.width from ⟨sv (mem_singleton z),z.property⟩))
  have mem (t : Times w) := sw (show t.val ∈ Metric.ball (0:ℝ) w by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]; exact t.property)
  let k : Times w → Ioo (-C.L.width) C.R.width := fun t => ⟨_,(mem t).2⟩
  let u := Prod.map (id : C.A.X → C.A.X) k
  have hk : IsOpenEmbedding k := IsOpenEmbedding.of_comp k isOpen_Ioo.isOpenEmbedding_subtypeVal
    isOpen_Ioo.isOpenEmbedding_subtypeVal
  let q := P.space.seam ∘ u
  have b : (fun x => q (x,⟨0,neg_lt_zero.mpr hw,hw⟩)) = P.space.i ∘ C.F.map := funext base
  refine ⟨w,q,hw,⟨P.space.patch.comp (IsOpenEmbedding.id.prodMap hk),
    fun _ d s g x _ => P.seam.2 _ d s (u ∘ g) x rfl⟩,?_,?_,?_,?_⟩
  · intro x
    refine ⟨?_,fun h => ⟨_,(P.space.plus (u x) h).symm⟩⟩
    rintro ⟨a,ha⟩
    by_contra! h
    obtain ⟨y,hy,_⟩ := (P.space.meet _ _).mp ((P.space.minus (u x) h.le).symm.trans ha.symm)
    have t := (C.L.inward _).mp (hy ▸ (show C.F.map y ∈ boundary C.M.smooth from
      (C.F.incl _).property))
    exact (neg_pos.mpr h).ne' t
  · rw [b,← hc.2]
    ext y
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      obtain ⟨g,_,_,r⟩ := C.diffeo.2
      exact ⟨g a,(meet _).trans (congrArg (P.space.j ∘ C.G.map) (r a))⟩
    · rintro ⟨a,rfl⟩
      exact ⟨_,mem_range_self _,(meet a).symm⟩
  · rw [b]
    exact (faceParam C.F).comp (paramEmb P.left)
  · rintro _ ⟨x,rfl⟩
    exact hv (a := u x) ⟨su (mem_univ _),(mem x.2).1⟩

lemma Refill.plug (F : Refill P i H) (T : Joined H) (hc : Full C)
    (cl : IsClosed (range i)) (away : ∀ x, i x ∉ range P.space.j) :
    ∃ b : C.N.X → T.space.Y, Plug T.smooth C.N b ∧
      (interior (range b))ᶜ = T.space.i '' (F.j ⁻¹' range P.space.i) ∪ range T.space.j := by
  have sub : range P.space.j ⊆ (range i)ᶜ := by
    rintro y hy ⟨x,rfl⟩
    exact away x hy
  have inc : (range i)ᶜ ⊆ range F.j := by rw [F.ran]; exact compl_subset_compl.mpr interior_subset
  obtain ⟨w,q,hw,hq,side,rim,par,aq⟩ := innerStrip P cl.isOpen_compl sub hc
  choose f ef using fun x => inc (sub (mem_range_self x))
  choose v ev using fun z => inc (aq (mem_range_self z))
  have e : F.j ∘ f = P.space.j := funext ef
  have d : F.j ∘ v = q := funext ev
  have hf : IsEmbedding f := F.emb.of_comp_iff.mp (by rw [e]; exact P.space.right)
  have hv : IsEmbedding v := F.emb.of_comp_iff.mp (by rw [d]; exact hq.1.isEmbedding)
  let b := T.space.i ∘ f
  have := C.cn
  have := T.space.hausdorff
  have hb := T.space.left.comp hf
  have sb : IsSmoothEmbedding C.N.smooth T.smooth b :=
    (((paramEmb F.sm).lift (f := f) (by rw [e]; exact paramEmb P.right)
      hf.continuous).comp (paramEmb T.left)).embedding
  have ov : IsOpen (range v) := by
    rw [show range v = F.j ⁻¹' range q by rw [← d,range_comp,preimage_image_eq _ F.emb.injective]]
    exact hq.1.isOpen_range.preimage F.emb.continuous
  have op : IsOpen (range (T.space.i ∘ v)) := by
    rw [range_comp]
    apply openImage T F.full ov
    rintro _ ⟨z,rfl⟩
    rw [F.edge,ev]
    exact aq (mem_range_self z)
  have pull {X : Type u} {g : X → H.M.X} {n : ℕ} {s : Set (ModelData.Euclidean n)}
      {p : s → X} {x : s} :
      charts P.smooth s (F.j ∘ g ∘ p) x ↔ charts T.smooth s (T.space.i ∘ g ∘ p) x :=
    (show charts P.smooth s (F.j ∘ g ∘ p) x ↔ charts H.M.smooth s (g ∘ p) x from
      ⟨recoverPlot F.emb F.sm,smoothPlots F.sm.1⟩).trans
        ⟨smoothPlots T.left.1,recoverPlot T.space.left T.left⟩
  let u := fun x : C.A.X => v (x,⟨0,neg_lt_zero.mpr hw,hw⟩)
  have eu : F.j ∘ u = fun x => q (x,⟨0,neg_lt_zero.mpr hw,hw⟩) := funext fun x => ev _
  have su : Param C.A.smooth P.smooth (F.j ∘ u) := by rw [eu]; exact par
  refine ⟨b,⟨C.cn,hb,sb,C.A,w,T.space.i ∘ v,hw,⟨⟨T.space.left.comp hv,op⟩,?_⟩,?_,?_,?_⟩,?_⟩
  · intro z n s g x _
    have a := hq.2 _ n s g x rfl
    rw [← d] at a
    exact a.trans (pull (g := v) (p := g))
  · intro z
    have a := side z
    rw [← d,← e,range_comp,Function.comp_apply,F.emb.injective.mem_set_image] at a
    unfold b
    rw [range_comp,Function.comp_apply,T.space.left.injective.mem_set_image]
    exact a
  · have h : f '' boundary C.N.smooth = range u := by
      apply Set.image_injective.mpr F.emb.injective
      rw [← image_comp,← range_comp,e,eu,rim]
    change (T.space.i ∘ f) '' _ = range (T.space.i ∘ u)
    rw [image_comp,h,range_comp]
  · have cu := F.emb.isInducing.continuous_iff.mpr
      (continuous_iff_continuousAt.mpr fun x => (su.sm x).1)
    exact ((paramEmb F.sm).lift su cu).comp (paramEmb T.left)
  · have fr : b '' boundary C.N.smooth = frontier (range b) :=
      (regular_domain_topology C.N.smooth T.smooth b T.closed.2
        (isCompact_range hb.continuous).isClosed sb).2
    have atb (x) : b x ∈ (interior (range b))ᶜ ↔ x ∈ boundary C.N.smooth := by
      rw [← hb.injective.mem_set_image (s := boundary C.N.smooth),fr]
      exact ⟨fun a => ⟨subset_closure (mem_range_self _),a⟩,fun h => h.2⟩
    have left (x) : T.space.i x ∈ (interior (range b))ᶜ ↔ F.j x ∈ range P.space.i := by
      by_cases m : F.j x ∈ range P.space.j
      · obtain ⟨y,hy⟩ := m
        have ex := F.emb.injective ((ef y).trans hy)
        subst x
        rw [ef,rightEdge P hc]
        exact atb y
      · refine iff_of_true ?_ ((allSides P.space _).resolve_right m)
        intro hx
        obtain ⟨y,hy⟩ := interior_subset hx
        exact m ⟨y,(ef y).symm.trans (congrArg F.j (T.space.left.injective hy))⟩
    ext y
    constructor
    · intro a
      rcases allSides T.space y with ⟨x,rfl⟩|h
      · exact Or.inl ⟨x,(left x).mp a,rfl⟩
      · exact Or.inr h
    · rintro (⟨x,hx,rfl⟩|hy)
      · exact (left x).mpr hx
      · intro m
        obtain ⟨x,rfl⟩ := interior_subset m
        have hx := (off T F.full (f x)).mpr (by
          rw [F.edge,ef]; exact sub (mem_range_self x))
        exact hx hy
end Refill

section Build
variable {C E : Input.{u} 1} {P : Joined C} {w : ℝ}

def region {W : Body.{u} 2} (M : Body.{u} 2) (g : M.X → W.X) :=
  (range g)ᶜ ∪ g '' boundary M.smooth

def portion (W : Body.{u} 2) (X : Set W.X) : Plots X :=
  fun s f x => charts W.smooth s (Subtype.val ∘ f) x

abbrev Band (E : Input.{u} 1) (w : ℝ) := E.A.X × Ioo (-w) E.R.width

def BandPlots (E : Input.{u} 1) (w : ℝ) : Plots (Band E w) :=
  pair (charts E.A.smooth) (ambient Subtype.val)

def backTime (E : Input.{u} 1) (hw : 0 < w) (z : Band E w) (hz : z.2.val ≤ 0) :
    E.A.X × Times w :=
  (z.1,⟨-z.2.val,(neg_lt_zero.mpr hw).trans_le (neg_nonneg.mpr hz),
    by simpa using neg_lt_neg z.2.property.1⟩)

def Presented (E : Input.{u} 1) (_P : Joined C) (g : E.M.X → C.M.X)
    (t : E.A.X × Times w → C.M.X) (hw : 0 < w) {H : Input.{u} 1} (T : Joined H) :=
  let X := region (W := C.M) E.M g
  ∃ (b : C.N.X → T.space.Y)
    (F : Frame T.smooth (portion C.M X) (charts E.N.smooth) (BandPlots E w)
      (interior (range b))ᶜ),
    Plug T.smooth C.N b ∧ CompactSpace X ∧
    (∀ x y, F.a x = F.bmap y ↔ ∃ a, t (a,⟨0,neg_lt_zero.mpr hw,hw⟩) = x.val ∧
      E.G.map (E.h a) = y) ∧
    (∀ z (hz : z.2.val ≤ 0), ∃ x : X, x.val = t (backTime E hw z hz) ∧ F.a x = F.seam z) ∧
    ∀ z (hz : 0 ≤ z.2.val), F.bmap (E.R.j (E.h z.1,⟨z.2.val,hz,z.2.property.2⟩)) = F.seam z

lemma region_eq {M : Body.{u} 2} {g : M.X → C.M.X}
    (cm : CompactSpace M.X) (hi : IsEmbedding (P.space.i ∘ g))
    (si : IsSmoothEmbedding M.smooth P.smooth (P.space.i ∘ g)) :
    region (W := C.M) M g = P.space.i ⁻¹' (interior (range (P.space.i ∘ g)))ᶜ := by
  have := P.space.hausdorff
  have cl := (isCompact_range hi.continuous).isClosed
  have e : (interior (range (P.space.i ∘ g)))ᶜ =
      (range (P.space.i ∘ g))ᶜ ∪ (P.space.i ∘ g) '' boundary M.smooth := by
    have fr : (P.space.i ∘ g) '' boundary M.smooth = frontier (range (P.space.i ∘ g)) :=
      (regular_domain_topology M.smooth P.smooth _ P.closed.2 cl si).2
    rw [fr,frontier,cl.closure_eq]
    have h := interior_subset (s := range (P.space.i ∘ g))
    grind
  rw [e,preimage_union,preimage_compl,range_comp,image_comp,
    preimage_image_eq _ P.space.left.injective,preimage_image_eq _ P.space.left.injective]
  rfl

lemma build (E : Input.{u} 1) (P : Joined C) (hc : Full C) (fe : Full E)
    (g : E.M.X → C.M.X) (t : E.A.X × Times w → C.M.X)
    (c : Cut P.smooth E.M E.A (P.space.i ∘ g) w (P.space.i ∘ t))
    (av : ∀ x, P.space.i (g x) ∉ range P.space.j)
    (N : Body.{u} 2) (cn : CompactSpace N.X) (j : N.X → P.space.Y)
    (hj : IsEmbedding j) (sj : IsSmoothEmbedding N.smooth P.smooth j)
    (rj : range j = (interior (range (P.space.i ∘ g)))ᶜ)
    (bd : j '' boundary N.smooth = (P.space.i ∘ g) '' boundary E.M.smooth) :
    ∃ (H : Input.{u} 1) (T : Joined H), Full H ∧ H.M = N ∧ H.N = E.N ∧
      Presented E P g t c.pos T := by
  have := P.space.hausdorff
  have := E.cm
  have cl := (isCompact_range c.embed.continuous).isClosed
  let q := P.space.i ∘ t
  obtain ⟨G,hG,eG⟩ := makeFace (M := N) (A := E.A) hj sj c.param (bd.trans c.rim)
  let r : Half w → Times w := fun s =>
    ⟨s.val,(neg_lt_zero.mpr c.pos).trans_le s.property.1,s.property.2⟩
  have er : IsEmbedding r := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  have right (z : E.A.X × Times w) : q z ∈ range j ↔ z.2 ∈ range r := by
    unfold q
    rw [rj,c.otherSide]
    exact ⟨fun h => ⟨⟨_,h,z.2.property.2⟩,rfl⟩,fun ⟨s,hs⟩ => hs ▸ s.property.1⟩
  obtain ⟨L,el,lb,li,lp⟩ := halfCollar hj sj G hG c.pos q c.chart eG r er
    (fun _ => Iff.rfl) (fun _ _ _ _ _ _ => Iff.rfl) right
  let H : Input.{u} 1 := ⟨N,E.N,cn,E.cn,E.A,E.B,G,E.G,⟨w,c.pos,L,lb,li,lp⟩,E.R,E.h,E.diffeo⟩
  have fh : Full H := ⟨hG,fe.2⟩
  obtain ⟨T⟩ := join H fh
  have edge (x : N.X) : x ∈ boundary N.smooth ↔ j x ∈ range (P.space.i ∘ g) := by
    have fr : j '' boundary N.smooth = frontier (range (P.space.i ∘ g)) :=
      bd.trans (regular_domain_topology E.M.smooth P.smooth _ P.closed.2 cl c.smooth).2
    have a := mem_range_self (f := j) x
    rw [rj] at a
    rw [← hj.injective.mem_set_image (s := boundary N.smooth),fr,frontier,cl.closure_eq]
    exact ⟨fun h => h.1,fun h => ⟨h,a⟩⟩
  let D : Refill P (P.space.i ∘ g) H := ⟨fh,j,hj,sj,rj,edge⟩
  obtain ⟨b,pb,rb⟩ := D.plug T hc cl av
  let X := region (W := C.M) E.M g
  have rx : X = P.space.i ⁻¹' range j := by rw [rj]; exact region_eq E.cm c.embed c.smooth
  have := C.cm
  have cx : CompactSpace X := isCompact_iff_compactSpace.mp (by
    rw [rx]; exact ((isCompact_range hj.continuous).isClosed.preimage P.space.left.continuous).isCompact)
  choose u eu using fun x : X => (show P.space.i x.val ∈ range j from rx.le x.property)
  have eq : j ∘ u = P.space.i ∘ (Subtype.val : X → C.M.X) := funext eu
  have hu : IsEmbedding u := hj.of_comp_iff.mp (by rw [eq]; exact P.space.left.comp IsEmbedding.subtypeVal)
  have ru : range u = j ⁻¹' range P.space.i := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,(eu x).symm⟩
    · rintro ⟨x,hx⟩
      exact ⟨⟨x,rx.ge (show P.space.i x ∈ range j from ⟨y,hx.symm⟩)⟩,hj.injective ((eu _).trans hx)⟩
  let a := T.space.i ∘ u
  have cov : range a ∪ range T.space.j = (interior (range b))ᶜ := by
    unfold a
    rw [range_comp,ru,rb]
  have mix (x : X) (y : E.N.X) : a x = T.space.j y ↔
      ∃ z, t (z,⟨0,neg_lt_zero.mpr c.pos,c.pos⟩) = x.val ∧ E.G.map (E.h z) = y := by
    apply (T.space.meet _ _).trans
    apply exists_congr
    intro z
    exact and_congr_left fun _ => by
      change G.map z = u x ↔ _
      rw [← hj.injective.eq_iff,eG,eu,Function.comp_apply,P.space.left.injective.eq_iff]
  have pos (z : Band E w) (hz : 0 ≤ z.2.val) :
      T.space.j (E.R.j (E.h z.1,⟨z.2.val,hz,z.2.property.2⟩)) = T.space.seam z :=
    (T.space.plus z hz).symm
  have neg (z : Band E w) (hz : z.2.val ≤ 0) :
      ∃ x : X, x.val = t (backTime E c.pos z hz) ∧ a x = T.space.seam z := by
    let y : E.A.X × Half w := (z.1,⟨-z.2.val,neg_nonneg.mpr hz,by simpa using neg_lt_neg z.2.property.1⟩)
    have e : j (L y) = P.space.i (t (backTime E c.pos z hz)) := el y
    let x : X := ⟨_,rx.ge (show P.space.i (t (backTime E c.pos z hz)) ∈ range j from ⟨_,e⟩)⟩
    exact ⟨x,rfl,(congrArg T.space.i (hj.injective ((eu x).trans e.symm))).trans (T.space.minus z hz).symm⟩
  refine ⟨H,T,fh,rfl,rfl,b,⟨a,T.space.j,T.space.seam,T.space.left.comp hu,T.space.right,
    ?_,?_,T.seam,cov,?_,?_⟩,pb,cx,mix,neg,pos⟩
  · intro x n s f y _
    have e : j ∘ u ∘ f = P.space.i ∘ Subtype.val ∘ f := funext fun z => eu (f z)
    have m : charts P.smooth s (j ∘ u ∘ f) y ↔ charts N.smooth s (u ∘ f) y :=
      ⟨recoverPlot hj sj,smoothPlots sj.1⟩
    rw [e] at m
    exact (show charts C.M.smooth s (Subtype.val ∘ f) y ↔
      charts P.smooth s (P.space.i ∘ Subtype.val ∘ f) y from
      ⟨smoothPlots P.left.1,recoverPlot P.space.left P.left⟩).trans
      (m.trans ⟨smoothPlots T.left.1,recoverPlot T.space.left T.left⟩)
  · intro x n s f y _
    exact ⟨smoothPlots T.right.1,recoverPlot T.space.right T.right⟩
  · rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    obtain ⟨z,_,rfl⟩ := (mix x y).mp e.symm
    refine ⟨(z,⟨0,neg_lt_zero.mpr c.pos,E.R.pos⟩),?_⟩
    rw [← pos _ le_rfl]
    exact (congrArg T.space.j (E.R.base _)).trans e
  · rintro _ ⟨z,rfl⟩
    rw [← cov]
    rcases le_total z.2.val 0 with h|h
    · obtain ⟨x,_,e⟩ := neg z h
      exact Or.inl ⟨x,e⟩
    · exact Or.inr ⟨_,pos z h⟩
end Build

section Compare
variable {C D E S H : Input.{u} 1} {P : Joined C} {Q : Joined D} {w : ℝ}

lemma compare (h : AnnulusReplacement D C P Q)
    {g : E.M.X → C.M.X} {t : E.A.X × Times w → C.M.X}
    {k : E.M.X → D.M.X} {v : E.A.X × Times w → D.M.X} {hw : 0 < w}
    (eg : HEq g k) (et : HEq t v) (Z : Joined S) (T : Joined H)
    (z : Presented E P g t hw Z) (u : Presented E Q k v hw T) :
    ∃ (K L : Input.{u} 1) (U : Joined K) (V : Joined L),
      AnnulusReplacement L K U V ∧ (∃ f, IsDiffeomorphism U.smooth Z.smooth f) ∧
        ∃ f, IsDiffeomorphism V.smooth T.smooth f := by
  obtain ⟨_,dc,eq,_,ann⟩ := h
  rcases D with ⟨B,N,cm,cn,X,Y,F,G,A,R,m,d⟩
  change B = C.M at eq
  subst B
  change E.M.X → C.M.X at k
  change E.A.X × Times w → C.M.X at v
  have ek : g = k := eq_of_heq eg
  have ev : t = v := eq_of_heq et
  subst k v
  obtain ⟨b,I,pb,cx,mx,nx,px⟩ := z
  obtain ⟨a,J,pa,_,my,ny,py⟩ := u
  have mix (x y) : I.a x = I.bmap y ↔ J.a x = J.bmap y := (mx x y).trans (my x y).symm
  have strip (z : Band E w) : ∃ x, I.map x = I.seam z ∧ J.map x = J.seam z := by
    rcases le_total z.2.val 0 with l|r
    · obtain ⟨x,hx,ex⟩ := nx z l
      obtain ⟨y,hy,ey⟩ := ny z l
      have eq : x = y := Subtype.ext (hx.trans hy.symm)
      exact ⟨.inl x,ex,(congrArg J.a eq).trans ey⟩
    · exact ⟨.inr _,px z r,py z r⟩
  have := E.cn
  obtain ⟨M,i,cM,hi,si,ri,_⟩ := outside Z.closed pb.compact pb.embed pb.smooth
  obtain ⟨j,hj,sj,rj⟩ := I.transport J mix strip cM hi si ri
  obtain ⟨K,U,fk,km,kn,du⟩ := pb.present Z.closed cM hi si ri
  obtain ⟨L,V,fl,lm,ln,dv⟩ := pa.present T.closed cM hj sj rj
  refine ⟨K,L,U,V,⟨fk,by rw [kn]; exact dc,lm.trans km.symm,fl,?_⟩,du,dv⟩
  rw [ln]
  exact ann

lemma rightPiece (P : Joined C) (A : Joined E) (fe : Full E)
    {e : A.space.Y → P.space.Y} (de : IsDiffeomorphism A.smooth P.smooth e)
    (he : IsSmoothEmbedding E.M.smooth P.smooth (e ∘ A.space.i)) :
    IsEmbedding (e ∘ A.space.j) ∧ IsSmoothEmbedding E.N.smooth P.smooth (e ∘ A.space.j) ∧
    range (e ∘ A.space.j) = (interior (range (e ∘ A.space.i)))ᶜ ∧
    (e ∘ A.space.j) '' boundary E.N.smooth = (e ∘ A.space.i) '' boundary E.M.smooth := by
  have := E.cm
  have := P.space.hausdorff
  have hj := (diffeoOpen de).isEmbedding.comp A.space.right
  have hi := (diffeoOpen de).isEmbedding.comp A.space.left
  have sm : ∀ x, matchesAt (charts E.N.smooth) (charts P.smooth) (e ∘ A.space.j) x := by
    intro x d s g y _
    exact (show charts E.N.smooth s g y ↔ charts A.smooth s (A.space.j ∘ g) y from
      ⟨smoothPlots A.right.1,recoverPlot A.space.right A.right⟩).trans (diffeoPlots de _ _)
  have cl := (isCompact_range hi.continuous).isClosed
  have fr : (e ∘ A.space.i) '' boundary E.M.smooth = frontier (range (e ∘ A.space.i)) :=
    (regular_domain_topology E.M.smooth P.smooth _ P.closed.2 cl he).2
  have eq : (e ∘ A.space.j) '' boundary E.N.smooth = (e ∘ A.space.i) '' boundary E.M.smooth := by
    rw [image_comp,image_comp]
    apply congrArg (Set.image e)
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨a,ha⟩ := (rightEdge A fe x).mpr hx
      exact ⟨a,Classical.byContradiction fun h => (off A fe a).mpr h ⟨_,ha.symm⟩,ha⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨a,ha⟩ := not_not.mp (mt (off A fe x).mp (not_not.mpr hx))
      exact ⟨a,(rightEdge A fe a).mp ⟨_,ha.symm⟩,ha⟩
  refine ⟨hj,embeddingOfMatches hj (smoothOfMatches hj.continuous sm) sm,?_,eq⟩
  have left (x) : e (A.space.i x) ∈ (interior (range (e ∘ A.space.i)))ᶜ ↔
      x ∈ boundary E.M.smooth := by
    rw [← hi.injective.mem_set_image (s := boundary E.M.smooth),fr]
    exact ⟨fun h => ⟨subset_closure (mem_range_self x),h⟩,fun h => h.2⟩
  ext y
  obtain ⟨f,_,_,r⟩ := de.2
  obtain ⟨z,rfl⟩ : y ∈ range e := ⟨_,r y⟩
  by_cases m : z ∈ range A.space.i
  · obtain ⟨x,rfl⟩ := m
    rw [left,range_comp,(diffeoOpen de).injective.mem_set_image]
    exact not_iff_not.mp (off A fe x)
  · rw [range_comp e A.space.j,(diffeoOpen de).injective.mem_set_image]
    refine iff_of_true ((allSides A.space z).resolve_left m) (fun h => ?_)
    have hz := interior_subset h
    rw [range_comp,(diffeoOpen de).injective.mem_set_image] at hz
    exact m hz
end Compare

theorem recut : recutType.{u} := by
  intro D C P Q h W p a r o hr sub hp caps
  obtain ⟨E,A,e,fe,disk,de,rj,inside,ri⟩ := cutRound C P W p a r o hr sub hp
  have avoid (x) : e (A.space.i x) ∉ range P.space.j := by
    have m := mem_range_self (f := e ∘ A.space.i) x
    rw [ri] at m
    exact fun h => m (caps h)
  obtain ⟨w,q,c,aq⟩ := narrow P A de fe avoid
  obtain ⟨g,t,k,v,eg,et,ig,it,av,d⟩ := transfer P Q h.1 h.2.2.2.1 h.2.2.1 c avoid aq
  have cp : Cut P.smooth E.M E.A (P.space.i ∘ g) w (P.space.i ∘ t) := by
    rw [ig,it]; exact c
  obtain ⟨hj,sj,rn,bd⟩ := rightPiece P A fe de c.smooth
  rw [← ig] at rn bd
  obtain ⟨S,Z,fs,sm,sn,z⟩ := build E P h.1 fe g t cp
    (fun x => by change (P.space.i ∘ g) x ∉ _; rw [ig]; exact avoid x)
    E.N E.cn _ hj sj rn bd
  obtain ⟨N,j,cn,hn,si,rs,bs⟩ := outside Q.closed d.compact d.embed d.smooth
  obtain ⟨J,R,fj,jm,jn,_,f,df⟩ := d.present Q.closed cn hn si rs bs
  obtain ⟨H,T,fh,hm,hn',u⟩ := build E Q h.2.2.2.1 fe k v d av N cn j hn si rs bs
  obtain ⟨K,L,U,V,hkl,du,dv⟩ := compare h eg et Z T z u
  exact ⟨E,H,J,A,T,R,e,f,fe,disk,fh,by rw [hn']; exact disk,fj,jm,jn.trans hm.symm,df,de,
    by rw [rj,inside]; exact caps,
    K,L,S,U,V,Z,hkl,fs,by rw [sm]; exact disk,by rw [sn]; exact disk,du,dv⟩

end JointTopology.AnnulusSwap
