import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandCrosscapJoin
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBandCapCompare
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bands.Crosscap
open SmoothManifolds hiding Sphere
open SmoothManifolds.InteriorInverse
open HandleData GlueData Cap ModelData Set Topology Filter DGlue C3_1 CapComparison
open private recoverPlot pullLocal from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
universe u v w

section
variable {n : ℕ} {Z : Type u} [TopologicalSpace Z]
  {W : Body.{u} (n+1)} {i : W.X → Z}

def CopiesAt (W : Body.{u} (n+1)) (i : W.X → Z) (c : HalfChart n Z) : Prop :=
  ∀ x ∈ boundary W.smooth, i x ∈ c.source →
    ∃ p ∈ W.smooth.smoothStructure.val, x ∈ p.source ∧
      (fun y => (c (i y)).val) =ᶠ[𝓝 x] fun y => (p y).val

lemma transition (hi : IsOpenEmbedding i) {c d : HalfChart n Z}
    (hc : CopiesAt W i c) (hd : CopiesAt W i d) {x : W.X} (hx : x ∈ boundary W.smooth)
    (cx : i x ∈ c.source) (dx : i x ∈ d.source) :
    MapData.ChartContDiffAt (⊤ : ℕ∞) c d id (i x) := by
  obtain ⟨p,hp,px,ep⟩ := hc x hx cx
  obtain ⟨q,hq,qx,eq⟩ := hd x hx dx
  obtain ⟨U,hU,hu,F,hF,ef⟩ :=
    chartContDiffAt_of_compatible (W.smooth.smoothStructure.property.1.2 p hp q hq) px qx
  refine ⟨U,hU,by change (c (i x)).val ∈ U; rw [ep.eq_of_nhds]; exact hu,F,hF,?_⟩
  rw [← hi.map_nhds_eq x]
  apply eventually_map.mpr
  filter_upwards [ep,eq,ef] with y py qy fy
  exact (congrArg F py).trans (fy.trans qy.symm)

lemma piece (hi : IsOpenEmbedding i) {P : Plots Z} {B : Set Z}
    (hc : ∀ {d} (s : Set (ModelData.Euclidean d)) (f : s → Z) (z : s), P s f z → ContinuousAt f z)
    (hp : ∀ {d} (s : Set (ModelData.Euclidean d)) (f : s → Z) (z : s) (_h : f z ∈ range i)
      [Nonempty W.X], ContinuousAt f z →
      (P s f z ↔ charts W.smooth s ((hi.toOpenPartialHomeomorph i).symm ∘ f) z))
    (hb : ∀ x, i x ∈ B ↔ x ∈ boundary W.smooth) (x : W.X) :
    ∃ c : HalfChart n Z, i x ∈ c.source ∧ c.source ⊆ range i ∧ Tests P c ∧
      (∀ y ∈ c.source, y ∈ B ↔ (c y).val ∈ BoundaryData.modelFace (n+1) .halfSpace) ∧
      CopiesAt W i c := by
  have : Nonempty W.X := ⟨x⟩
  let e := hi.toOpenPartialHomeomorph i
  have et : e.target = range i := hi.toOpenPartialHomeomorph_target i
  have ei (y) : e.symm (i y) = y := hi.toOpenPartialHomeomorph_left_inv i
  obtain ⟨c,cx,tc,bc,oc⟩ := standard W.smooth x
  refine ⟨e.symm.trans c,⟨et.symm ▸ mem_range_self x,by change e.symm (i x) ∈ c.source; rw [ei]; exact cx⟩,
    fun y hy => et ▸ (show y ∈ e.target from hy.1),?_,?_,?_⟩
  · intro d s f z hz
    have hz' : f z ∈ e.target := hz.1
    have H := hp s f z (et ▸ hz')
    constructor
    · intro h
      have a := hc s f z h
      exact ⟨a,((tc s _ z hz.2).mp ((H a).mp h)).2⟩
    · rintro ⟨a,b⟩
      exact (H a).mpr ((tc s _ z hz.2).mpr ⟨(e.symm.continuousAt hz').comp a,b⟩)
  · intro y hy
    have a := hb (e.symm y)
    rw [show i (e.symm y) = y from e.right_inv hy.1] at a
    exact a.trans (bc _ hy.2)
  · intro y hy h
    have cy : e.symm (i y) ∈ c.source := h.2
    rw [ei] at cy
    obtain ⟨p,a,b,g⟩ := oc y cy hy
    refine ⟨p,a,b,?_⟩
    change (fun t => (c (e.symm (i t))).val) =ᶠ[𝓝 y] _
    simp only [ei]; exact g
end

structure SumAtlas {n : ℕ} (W V : Body.{u} (n+1)) where
  S : Manifold (n+1) .halfSpace (W.X ⊕ V.X)
  l : openProduct (charts W.smooth) (charts S) Sum.inl
  r : openProduct (charts V.smooth) (charts S) Sum.inr
  bl : ∀ x, Sum.inl x ∈ boundary S ↔ x ∈ boundary W.smooth
  br : ∀ x, Sum.inr x ∈ boundary S ↔ x ∈ boundary V.smooth

/-- Use half-space charts on both summands, including Euclidean components. -/
theorem sumAtlas {n : ℕ} (W V : Body.{u} (n+1)) [Nonempty W.X] [Nonempty V.X] :
    Nonempty (SumAtlas W V) := by
  have := W.smooth.topologicalManifold.hausdorff
  have := V.smooth.topologicalManifold.hausdorff
  have := W.smooth.topologicalManifold.secondCountable
  have := V.smooth.topologicalManifold.secondCountable
  let l := (IsOpenEmbedding.inl (X := W.X) (Y := V.X)).toOpenPartialHomeomorph Sum.inl
  let r := (IsOpenEmbedding.inr (X := W.X) (Y := V.X)).toOpenPartialHomeomorph Sum.inr
  let P : Plots (W.X ⊕ V.X) := fun s f z => ContinuousAt f z ∧
    Sum.elim (fun _ => charts W.smooth s (l.symm ∘ f) z)
      (fun _ => charts V.smooth s (r.symm ∘ f) z) (f z)
  let B : Set (W.X ⊕ V.X) := {y | Sum.elim (· ∈ boundary W.smooth) (· ∈ boundary V.smooth) y}
  let A := {c : HalfChart n (W.X ⊕ V.X) | Tests P c ∧
    (∀ y ∈ c.source, y ∈ B ↔ (c y).val ∈ BoundaryData.modelFace (n+1) .halfSpace) ∧
    CopiesAt W Sum.inl c ∧ CopiesAt V Sum.inr c}
  have cover : AtlasData.IsAtlas A := by
    rintro (x|x)
    · obtain ⟨c,a,b,t,m,h⟩ := piece (W := W) (P := P) (B := B) .inl
        (fun _ _ _ h => h.1) (by
          intro d s f z hz _ hf
          obtain ⟨y,hy⟩ := hz
          unfold P
          rw [← hy]
          exact and_iff_right hf) (fun _ => Iff.rfl) x
      refine ⟨c,⟨t,m,h,?_⟩,a⟩
      intro y _ hy
      obtain ⟨_,e⟩ := b hy
      contradiction
    · obtain ⟨c,a,b,t,m,h⟩ := piece (W := V) (P := P) (B := B) .inr
        (fun _ _ _ h => h.1) (by
          intro d s f z hz _ hf
          obtain ⟨y,hy⟩ := hz
          unfold P
          rw [← hy]
          exact and_iff_right hf) (fun _ => Iff.rfl) x
      refine ⟨c,⟨t,m,?_,h⟩,a⟩
      intro y _ hy
      obtain ⟨_,e⟩ := b hy
      contradiction
  obtain ⟨S,_,b,t⟩ := assemble P B cover (fun _ h => h.1) (fun _ h => h.2.1) (by
    rintro c hc d hd (x|x) hx
    · exact transition .inl hc.2.2.1 hd.2.2.1 hx
    · exact transition .inr hc.2.2.2 hd.2.2.2 hx)
  refine ⟨S,⟨.inl,?_⟩,⟨.inr,?_⟩,by rw [b]; exact fun _ => Iff.rfl,
    by rw [b]; exact fun _ => Iff.rfl⟩
  · intro _ d s f z _
    refine Iff.trans ?_ (t s _ z).symm
    change _ ↔ ContinuousAt ((Sum.inl : W.X → W.X ⊕ V.X) ∘ f) z ∧ charts W.smooth s (l.symm ∘ Sum.inl ∘ f) z
    rw [show l.symm ∘ Sum.inl ∘ f = f by
      funext y; exact IsOpenEmbedding.inl.toOpenPartialHomeomorph_left_inv Sum.inl]
    exact ⟨fun h => ⟨continuous_inl.continuousAt.comp h.1,h⟩,And.right⟩
  · intro _ d s f z _
    refine Iff.trans ?_ (t s _ z).symm
    change _ ↔ ContinuousAt ((Sum.inr : V.X → W.X ⊕ V.X) ∘ f) z ∧ charts V.smooth s (r.symm ∘ Sum.inr ∘ f) z
    rw [show r.symm ∘ Sum.inr ∘ f = f by
      funext y; exact IsOpenEmbedding.inr.toOpenPartialHomeomorph_left_inv Sum.inr]
    exact ⟨fun h => ⟨continuous_inr.continuousAt.comp h.1,h⟩,And.right⟩

abbrev SumAtlas.body {n} {W V : Body.{u} (n+1)} (H : SumAtlas W V) : Body (n+1) :=
  ⟨_,_,H.S⟩

lemma SumAtlas.closed {n} {W V : Body.{u} (n+1)} (H : SumAtlas W V)
    (a : IsClosedManifold W.smooth) (b : IsClosedManifold V.smooth) :
    IsClosedManifold H.S := by
  have := a.1
  have := b.1
  refine ⟨inferInstance,eq_empty_of_forall_notMem ?_⟩
  rintro (x|y)
  · rw [H.bl,a.2]; simp
  · rw [H.br,b.2]; simp

lemma reflDiff {X : Type u} [TopologicalSpace X] {n a} (S : Manifold n a X) :
    IsDiffeomorphism S S id :=
  ⟨identitySmooth _,id,identitySmooth _,fun _ => rfl,fun _ => rfl⟩

lemma prodComp {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : Y → Z} {P : Plots X} {Q : Plots Y} {R : Plots Z}
    (hf : openProduct P Q f) (hg : openProduct Q R g) :
    openProduct P R (g ∘ f) :=
  ⟨hg.1.comp hf.1,fun _ d s p z _ =>
    (hf.2 _ d s p z rfl).trans (hg.2 _ d s (f ∘ p) z rfl)⟩

section
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {a b : ModelKind} {S : Manifold 1 a X} {T : Manifold 2 b Y}
  {I : Set ℝ} {f : X × I → Y}

lemma localProduct {Z : Type u} [TopologicalSpace Z] {c} {R : Manifold 1 c Z}
    {i : Z → X} (hi : openProduct (charts R) (charts S) i)
    (hf : IsEmbedding f)
    (h : openProduct (pair (charts R) (ambient Subtype.val)) (charts T)
      (f ∘ Prod.map i id)) (z : Z) (t : I) :
    matchesAt (pair (charts S) (ambient Subtype.val)) (charts T) f (i z,t) := by
  intro d s p x px
  have H (a : ContinuousAt (Prod.fst ∘ p) x) :
      pair (charts S) (ambient Subtype.val) s p x ↔ charts T s (f ∘ p) x := by
    obtain ⟨g,e⟩ := pullLocal a (hi.1.isOpen_range.mem_nhds (by
      rw [Function.comp_apply,px]; exact mem_range_self z))
    let q := fun y => (g y,(p y).2)
    have E : Prod.map i id ∘ q =ᶠ[𝓝 x] p :=
      e.mono fun y hy => Prod.ext hy rfl
    exact (and_congr ((chartsCongr S e).symm.trans
      (hi.2 _ d s g x rfl).symm) Iff.rfl).trans
        ((h.2 _ d s q x rfl).trans (chartsCongr T (E.fun_comp f)))
  exact ⟨fun a => (H a.1.1).mp a,fun a => (H (continuous_fst.continuousAt.comp
    (hf.isInducing.continuousAt_iff.mpr a.1))).mpr a⟩

lemma restrictProduct {J : Set ℝ} (h : openProduct
    (pair (charts S) (ambient Subtype.val)) (charts T) f)
    (e : J → I) (he : IsOpenEmbedding e) (eq : ∀ t, (e t).val = t.val) :
    openProduct (pair (charts S) (ambient Subtype.val)) (charts T)
      (f ∘ Prod.map id e) := by
  refine ⟨h.1.comp (IsOpenEmbedding.id.prodMap he),?_⟩
  intro _ d s g z _
  refine Iff.trans ?_ (h.2 _ d s (Prod.map id e ∘ g) z rfl)
  apply and_congr Iff.rfl
  unfold ambient
  simp only [Function.comp_def,Prod.map,eq]

end

def both {X Y Z K : Type u} {I : Type} (f : X × I → Z) (g : Y × I → K) :
    (X ⊕ Y) × I → Z ⊕ K :=
  Sum.map f g ∘ Equiv.sumProdDistrib X Y I

lemma bothProduct {X Y : Body.{u} 1} {Z K : Body.{u} 2} {I : Set ℝ}
    (A : SumAtlas X Y) (B : SumAtlas Z K)
    {f : X.X × I → Z.X} {g : Y.X × I → K.X}
    (hf : openProduct (pair (charts X.smooth) (ambient Subtype.val)) (charts Z.smooth) f)
    (hg : openProduct (pair (charts Y.smooth) (ambient Subtype.val)) (charts K.smooth) g) :
    openProduct (pair (charts A.S) (ambient Subtype.val)) (charts B.S) (both f g) := by
  have h : IsOpenEmbedding (Sum.map f g) :=
    .of_continuous_injective_isOpenMap (hf.1.continuous.sumMap hg.1.continuous)
      (Sum.map_injective.mpr ⟨hf.1.injective,hg.1.injective⟩) (hf.1.isOpenMap.sumMap hg.1.isOpenMap)
  have e : IsOpenEmbedding (both f g) := h.comp Homeomorph.sumProdDistrib.isOpenEmbedding
  refine ⟨e,?_⟩
  rintro ⟨x|y,t⟩
  · exact localProduct A.l e.isEmbedding (prodComp (g := Sum.inl) hf B.l) x t
  · exact localProduct A.r e.isEmbedding (prodComp (g := Sum.inr) hg B.r) y t

open private timePlots from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar

section
variable {A B : HandleData.Closed.{u} 1} {W V : Body.{u} 2}
    {i : A.X → W.X} {j : B.X → V.X}

def cut (L : Collar A.smooth W i) {r : ℝ} (h : r ≤ L.width) :=
  L.j ∘ Prod.map id (inclusion (Ico_subset_Ico_right h : Ico (0:ℝ) r ⊆ _))

lemma cutProd (L : Collar A.smooth W i) {r : ℝ} (h : r ≤ L.width) :
    openProduct (pair (charts A.smooth) (ambient Subtype.val)) (charts W.smooth)
      (cut (A := A) L h) :=
  restrictProduct L.product _ (timePlots (a := 1) zero_lt_one _ (by intro t; exact (one_mul _).symm)).1
    (fun _ => rfl)

def sumBase (H : SumAtlas A.toBody B.toBody) : HandleData.Closed 1 :=
  ⟨H.body,H.closed A.closed B.closed⟩

def joinCollars (H : SumAtlas A.toBody B.toBody) (T : SumAtlas W V)
    (L : Collar A.smooth W i) (R : Collar B.smooth V j) :
    Collar H.S T.body (Sum.map i j) where
  width := min L.width R.width
  pos := lt_min L.pos R.pos
  j := both (cut (A := A) L (min_le_left _ _)) (cut (A := B) R (min_le_right _ _))
  base := by
    rintro (x|y)
    · exact congrArg Sum.inl (L.base x)
    · exact congrArg Sum.inr (R.base y)
  inward := by
    rintro ⟨x|y,t⟩
    · exact (T.bl _).trans (L.inward _)
    · exact (T.br _).trans (R.inward _)
  product := bothProduct H T (cutProd (A := A) L _) (cutProd (A := B) R _)

lemma faceOfCollar (L : Collar A.smooth W i) (hi : range i = boundary W.smooth) :
    ∃ F : Face W A, F.map = i := by
  obtain ⟨T,hT,_⟩ := DCollar.full W
  let f : A.X → boundary W.smooth := codRestrict i _ (fun x => hi ▸ mem_range_self x)
  let b := fun x : A.X => (x,(⟨0,le_rfl,L.pos⟩ : Ico (0:ℝ) L.width))
  have eq : L.j ∘ b = i := funext L.base
  have ci : Continuous i := eq ▸ L.product.1.continuous.comp (continuous_id.prodMk continuous_const)
  have cf : Continuous f := ci.codRestrict _
  have inj : Function.Injective f := by
    intro x y h
    have e : i x = i y := congrArg Subtype.val h
    rw [← eq] at e
    exact congrArg Prod.fst (L.product.1.injective e)
  have := A.closed.1
  have := T.topologicalManifold.hausdorff
  have ef := (cf.isClosedEmbedding inj).isEmbedding
  have r : range f = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x,hx⟩ := hi.symm.subset y.property
    exact ⟨x,Subtype.ext hx⟩
  have m : ∀ x, matchesAt (charts A.smooth) (charts T) f x := by
    intro _ d s g z _
    have hb : ambient Subtype.val s (Prod.snd ∘ b ∘ g) z :=
      ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,.rfl⟩
    have p := L.product.2 _ d s (b ∘ g) z rfl
    rw [← Function.comp_assoc,eq] at p
    have e := TransversePreimage.natural_boundary_embedding W.smooth T hT
    exact ((and_iff_left hb).symm.trans p).trans
      ⟨recoverPlot (g := f ∘ g) IsEmbedding.subtypeVal e,smoothPlots (g := f ∘ g) e.1⟩
  exact ⟨⟨f,T,hT,embeddingOfMatches ef (smoothOfMatches cf m) m,by rw [r]; exact isClopen_univ⟩,rfl⟩
end

lemma present (A : HandleData.Closed.{u} 1) (W V Z : Body.{u} 2)
    (cw : CompactSpace W.X) (cv : CompactSpace V.X) (cz : IsClosedManifold Z.smooth)
    {i : A.X → W.X} {j : A.X → V.X}
    (L : Collar A.smooth W i) (R : Collar A.smooth V j)
    (hi : range i = boundary W.smooth) (hj : range j = boundary V.smooth)
    (f : W.X → Z.X) (g : V.X → Z.X)
    (hf : IsSmoothEmbedding W.smooth Z.smooth f) (hg : IsSmoothEmbedding V.smooth Z.smooth g)
    (meet : ∀ x y, f x = g y ↔ ∃ a, i a = x ∧ j a = y)
    (cover : ∀ z, z ∈ range f ∨ z ∈ range g)
    (p : A.X × Ioo (-L.width) R.width → Z.X)
    (hp : openProduct (pair (charts A.smooth) (ambient Subtype.val)) (charts Z.smooth) p)
    (hl : ∀ z (h : z.2.val ≤ 0), p z =
      f (L.j (z.1,⟨-z.2.val,neg_nonneg.mpr h,by simpa using neg_lt_neg z.2.property.1⟩)))
    (hr : ∀ z (h : 0 ≤ z.2.val), p z = g (R.j (z.1,⟨z.2.val,h,z.2.property.2⟩))) :
    ∃ (D : Input.{u} 1) (Q : Joined D) (e : Z.X ≃ₜ Q.space.Y),
      Full D ∧ D.M = W ∧ D.N = V ∧ IsDiffeomorphism Z.smooth Q.smooth e ∧
      ∀ z, e z ∈ range Q.space.j ↔ z ∈ range g := by
  obtain ⟨F,hF⟩ := faceOfCollar (A := A) L hi
  obtain ⟨G,hG⟩ := faceOfCollar (A := A) R hj
  subst i j
  let D : Input 1 := ⟨W,V,cw,cv,A,A,F,G,L,R,id,reflDiff _⟩
  have := Z.smooth.topologicalManifold.hausdorff
  have cf := continuous_iff_continuousAt.mpr fun x => (hf.1 x).1
  have cg := continuous_iff_continuousAt.mpr fun x => (hg.1 x).1
  let U : Space D := {
    Y := Z.X
    compact := cz.1
    hausdorff := inferInstance
    countable := Z.smooth.topologicalManifold.secondCountable
    i := f
    j := g
    left := (cf.isClosedEmbedding hf.2.1).isEmbedding
    right := (cg.isClosedEmbedding hg.2.1).isEmbedding
    meet := meet
    quotient := by
      have c := cf.sumElim cg
      apply c.isClosedMap.isQuotientMap c
      intro z
      rcases cover z with ⟨x,rfl⟩|⟨y,rfl⟩
      · exact ⟨.inl x,rfl⟩
      · exact ⟨.inr y,rfl⟩
    seam := p
    patch := hp.1
    minus := hl
    plus := hr }
  exact ⟨D,⟨U,Z.kind,Z.smooth,cz,hf,hg,hp⟩,Homeomorph.refl _,⟨hi,hj⟩,
    rfl,rfl,reflDiff _,fun _ => Iff.rfl⟩

lemma sumEmb {W V Z K : Body.{u} 2} (A : SumAtlas W V) (B : SumAtlas Z K)
    {f : W.X → Z.X} {g : V.X → K.X} (ef : IsEmbedding f) (eg : IsEmbedding g)
    (hf : IsSmoothEmbedding W.smooth Z.smooth f) (hg : IsSmoothEmbedding V.smooth K.smooth g)
    [CompactSpace W.X] [CompactSpace V.X] :
    IsSmoothEmbedding A.S B.S (Sum.map f g) := by
  have := B.S.topologicalManifold.hausdorff
  have c := ef.continuous.sumMap eg.continuous
  have m : ∀ x, matchesAt (charts A.S) (charts B.S) (Sum.map f g) x := by
    intro x d s p z px
    have step (h : ContinuousAt p z) :
        charts A.S s p z ↔ charts B.S s (Sum.map f g ∘ p) z := by
      cases x with
      | inl x =>
        obtain ⟨q,e⟩ := pullLocal h (isOpen_range_inl.mem_nhds (px.symm ▸ mem_range_self x))
        exact (chartsCongr A.S e).symm.trans <| (A.l.2 _ d s q z rfl).symm.trans <|
          Iff.trans ⟨smoothPlots hf.1,recoverPlot ef hf⟩ <|
          (B.l.2 _ d s (f ∘ q) z rfl).trans (chartsCongr B.S (e.fun_comp (Sum.map f g)))
      | inr x =>
        obtain ⟨q,e⟩ := pullLocal h (isOpen_range_inr.mem_nhds (px.symm ▸ mem_range_self x))
        exact (chartsCongr A.S e).symm.trans <| (A.r.2 _ d s q z rfl).symm.trans <|
          Iff.trans ⟨smoothPlots hg.1,recoverPlot eg hg⟩ <|
          (B.r.2 _ d s (g ∘ q) z rfl).trans (chartsCongr B.S (e.fun_comp (Sum.map f g)))
    have emb := (c.isClosedEmbedding (Sum.map_injective.mpr ⟨ef.injective,eg.injective⟩)).isEmbedding
    exact ⟨fun h => (step h.1).mp h,fun h => (step (emb.isInducing.continuousAt_iff.mpr h.1)).mpr h⟩
  exact embeddingOfMatches (c.isClosedEmbedding
    (Sum.map_injective.mpr ⟨ef.injective,eg.injective⟩)).isEmbedding (smoothOfMatches c m) m

lemma twoDisks {W V : Body.{u} 2} (A : SumAtlas W V)
    (h : Disks W 1) (k : Disks V 1) : Disks A.body 2 := by
  obtain ⟨d,p,b⟩ := h
  obtain ⟨e,q,c⟩ := k
  let t : Fin 2 ≃ₜ Fin 1 ⊕ Fin 1 :=
    ⟨(@finSumFinEquiv 1 1).symm,continuous_of_discreteTopology,continuous_of_discreteTopology⟩
  let m := (Homeomorph.sumProdDistrib (X := Fin 1) (Y := Fin 1) (Z := Disk 2)).trans
    (d.sumCongr e)
  refine ⟨(t.prodCongr (Homeomorph.refl _)).trans m,?_,?_⟩
  · intro i z a s f x hx
    change _ ↔ charts A.S s (fun y => m (t i,f y)) x
    cases t i with
    | inl j => exact (p j z a s f x hx).trans
                          (A.l.2 _ a s (fun y => d (j,f y)) x rfl)
    | inr j => exact (q j z a s f x hx).trans
                          (A.r.2 _ a s (fun y => e (j,f y)) x rfl)
  · intro i z
    change m (t i,z) ∈ boundary A.S ↔ _
    cases t i with
    | inl j => exact (A.bl _).trans (b j z)
    | inr j => exact (A.br _).trans (c j z)

lemma sumRange {X Y : Type u} {W V : Body.{u} 2} (A : SumAtlas W V)
    {f : X → W.X} {g : Y → V.X}
    (h : range f = boundary W.smooth) (k : range g = boundary V.smooth) :
    range (Sum.map f g) = boundary A.S := by
  ext z
  cases z with
  | inl x =>
    rw [A.bl,← h]
    constructor
    · rintro ⟨a|b,e⟩
      · exact ⟨a,Sum.inl.inj e⟩
      · cases e
    · rintro ⟨a,rfl⟩; exact ⟨Sum.inl a,rfl⟩
  | inr x =>
    rw [A.br,← k]
    constructor
    · rintro ⟨a|b,e⟩
      · cases e
      · exact ⟨b,Sum.inr.inj e⟩
    · rintro ⟨a,rfl⟩; exact ⟨Sum.inr a,rfl⟩

def rightCollar (C : Input.{u} 1) : Collar C.A.smooth C.N (C.G.map ∘ C.h) :=
  transport C.R C.diffeo (reflDiff C.N.smooth) _ (fun _ => rfl)

lemma rightRange {C : Input.{u} 1} (hc : Full C) :
    range (C.G.map ∘ C.h) = boundary C.N.smooth := by
  obtain ⟨_,_,_,h⟩ := inv C.diffeo
  rw [range_comp,h.surjective.range_eq,image_univ,hc.2]

def seamCut {C : Input.{u} 1} (P : Joined C) {r t : ℝ}
    (h : r ≤ C.L.width) (k : t ≤ C.R.width) :=
  P.space.seam ∘ Prod.map id (inclusion (Ioo_subset_Ioo (neg_le_neg h) k))

lemma seamCutProd {C : Input.{u} 1} (P : Joined C) {r t : ℝ}
    (h : r ≤ C.L.width) (k : t ≤ C.R.width) :
    openProduct (pair (charts C.A.smooth) (ambient Subtype.val)) (charts P.smooth)
      (seamCut P h k) :=
  restrictProduct P.seam _ (.inclusion _ (isOpen_Ioo.preimage continuous_subtype_val))
    (fun _ => rfl)

lemma disksNonempty {W : Body.{u} 2} (h : Disks W 1) : Nonempty W.X := by
  obtain ⟨d,_⟩ := h
  exact ⟨d (0,⟨0,by simp⟩)⟩

lemma baseNonempty {C : Input.{u} 1} (h : Full C) (p : Disks C.N 1) : Nonempty C.A.X := by
  obtain ⟨d,q,b⟩ := p
  obtain ⟨e,_⟩ := Polar.rimEquiv C.G h.2 ⟨d,q,b⟩
  obtain ⟨i,_⟩ := inv C.diffeo
  exact ⟨i (e (0,1))⟩

/-- Present the two original capped surfaces together, keeping track of
which disk lies in which open and closed summand. -/
lemma sumPresentation {C I : Input.{u} 1} (P : Joined C) (N : Joined I)
    (hc : Full C) (hi : Full I) (dc : Disks C.N 1) (di : Disks I.N 1)
    (T : SumAtlas C.M I.M) :
    ∃ (D : Input.{u} 1) (Q : Joined D) (e : P.space.Y ⊕ N.space.Y ≃ₜ Q.space.Y),
      Full D ∧ D.M = T.body ∧ Disks D.N 2 ∧
      openProduct (charts P.smooth) (charts Q.smooth) (e ∘ Sum.inl) ∧
      openProduct (charts N.smooth) (charts Q.smooth) (e ∘ Sum.inr) ∧
      (∀ x, e (Sum.inl x) ∈ range Q.space.j ↔ x ∈ range P.space.j) ∧
      ∃ y, e (Sum.inr y) ∈ range Q.space.j := by
  have := C.cm
  have := C.cn
  have := I.cm
  have := I.cn
  have := baseNonempty hc dc
  have := baseNonempty hi di
  have := disksNonempty dc
  have := disksNonempty di
  have : Nonempty (resultBody P).X := Nonempty.map P.space.j (disksNonempty dc)
  have : Nonempty (resultBody N).X := Nonempty.map N.space.j (disksNonempty di)
  obtain ⟨A⟩ := sumAtlas C.A.toBody I.A.toBody
  obtain ⟨B⟩ := sumAtlas C.N I.N
  obtain ⟨Z⟩ := sumAtlas (resultBody P) (resultBody N)
  let L := joinCollars (A := C.A) (B := I.A) A T C.L I.L
  let R := joinCollars (A := C.A) (B := I.A) A B (rightCollar C) (rightCollar I)
  have meet : ∀ x y, Sum.map P.space.i N.space.i x = Sum.map P.space.j N.space.j y ↔
      ∃ a, Sum.map C.F.map I.F.map a = x ∧
        Sum.map (C.G.map ∘ C.h) (I.G.map ∘ I.h) a = y := by
    rintro (x|x) (y|y) <;> simp [Sum.exists, P.space.meet,N.space.meet]
  have cov : ∀ z, z ∈ range (Sum.map P.space.i N.space.i) ∨
      z ∈ range (Sum.map P.space.j N.space.j) := by
    rintro (x|y)
    · simpa [mem_range,Sum.exists] using allSides P.space x
    · simpa [mem_range,Sum.exists] using allSides N.space y
  let f := seamCut P (r := L.width) (t := R.width) (min_le_left _ _) (min_le_left _ _)
  let g := seamCut N (r := L.width) (t := R.width) (min_le_right _ _) (min_le_right _ _)
  obtain ⟨D,Q,e,hD,m,n,he,mark⟩ := present (sumBase (A := C.A) (B := I.A) A)
    T.body B.body Z.body (inferInstanceAs (CompactSpace (C.M.X ⊕ I.M.X)))
    (inferInstanceAs (CompactSpace (C.N.X ⊕ I.N.X))) (Z.closed P.closed N.closed)
    L R (sumRange T hc.1 hi.1) (sumRange B (rightRange hc) (rightRange hi))
    _ _ (sumEmb T Z P.space.left N.space.left P.left N.left)
    (sumEmb B Z P.space.right N.space.right P.right N.right) meet cov (both f g)
    (bothProduct A Z (seamCutProd P _ _) (seamCutProd N _ _)) (by
      rintro ⟨x|y,t⟩ h
      · exact congrArg Sum.inl (P.space.minus (x,⟨t.val,(neg_le_neg (show L.width ≤ C.L.width from min_le_left _ _)).trans_lt t.property.1,t.property.2.trans_le (min_le_left _ _)⟩) h)
      · exact congrArg Sum.inr (N.space.minus (y,⟨t.val,(neg_le_neg (show L.width ≤ I.L.width from min_le_right _ _)).trans_lt t.property.1,t.property.2.trans_le (min_le_right _ _)⟩) h)) (by
      rintro ⟨x|y,t⟩ h
      · exact congrArg Sum.inl (P.space.plus (x,⟨t.val,(neg_le_neg (show L.width ≤ C.L.width from min_le_left _ _)).trans_lt t.property.1,t.property.2.trans_le (min_le_left _ _)⟩) h)
      · exact congrArg Sum.inr (N.space.plus (y,⟨t.val,(neg_le_neg (show L.width ≤ I.L.width from min_le_right _ _)).trans_lt t.property.1,t.property.2.trans_le (min_le_right _ _)⟩) h))
  have oe : openProduct (charts Z.S) (charts Q.smooth) e :=
    ⟨e.isOpenEmbedding,fun _ _ _ _ _ _ => diffeoPlots he _ _⟩
  refine ⟨D,Q,e,hD,m,n.symm ▸ twoDisks B dc di,prodComp Z.l oe,prodComp Z.r oe,?_,?_⟩
  · intro x
    refine (mark (Sum.inl x)).trans ?_
    constructor
    · rintro ⟨a|b,h⟩
      · exact ⟨a,Sum.inl.inj h⟩
      · cases h
    · rintro ⟨a,rfl⟩; exact ⟨Sum.inl a,rfl⟩
  · obtain ⟨y⟩ := disksNonempty di
    exact ⟨N.space.j y,(mark _).mpr ⟨Sum.inr y,rfl⟩⟩

def RoundBase (A : HandleData.Closed.{u} 1) :=
  ∃ e : Sphere 2 ≃ₜ A.X, ∀ x, matchesAt (ambient Subtype.val) (charts A.smooth) e x

lemma roundTransport {A B : HandleData.Closed.{u} 1} {f : A.X → B.X}
    (h : IsDiffeomorphism A.smooth B.smooth f) (r : RoundBase A) : RoundBase B := by
  obtain ⟨e,p⟩ := r
  obtain ⟨g,rfl⟩ := homeo h
  exact ⟨e.trans g,fun _ d s u z _ => (p _ d s u z rfl).trans (diffeoPlots h (e ∘ u) z)⟩

open Polar in
lemma roundOfCap {C : Input.{u} 1} (h : Full C) (p : Disks C.N 1) : RoundBase C.A := by
  obtain ⟨d,q,b⟩ := p
  let D : Family C.N 1 := ⟨d,q,b⟩
  obtain ⟨w,hw⟩ := rimEquiv C.G h.2 D
  have m := rimPlots C.G D w hw
  obtain ⟨f,hf,_⟩ := inv C.diffeo
  apply roundTransport (A := C.B) hf
  let e : U ≃ₜ Sphere 2 := {
    toFun := fun z => ⟨plane z,(plane.norm_map _).trans z.norm_coe⟩
    invFun := fun z => ⟨plane.symm z,by change dist _ 0 = 1; rw [dist_zero_right,plane.symm.norm_map,z.property]⟩
    left_inv := fun z => Subtype.ext (plane.symm_apply_apply _)
    right_inv := fun z => Subtype.ext (plane.apply_symm_apply _)
    continuous_toFun := (plane.continuous.comp continuous_subtype_val).subtype_mk (fun z : U => (plane.norm_map _).trans z.norm_coe)
    continuous_invFun := (plane.symm.continuous.comp continuous_subtype_val).subtype_mk (fun z : Sphere 2 => by change dist (plane.symm z) 0 = 1; rw [dist_zero_right,plane.symm.norm_map,z.property]) }
  let a : U ≃ₜ Fin 1 × U :=
    ⟨⟨fun x => (0,x),Prod.snd,fun _ => rfl,fun _ => Prod.ext (Subsingleton.elim _ _) rfl⟩,
      continuous_const.prodMk continuous_id,continuous_snd⟩
  refine ⟨e.symm.trans (a.trans w),?_⟩
  intro _ k s g x _
  refine Iff.trans ?_ (m 0 _ k s (e.symm ∘ g) x rfl)
  change ambient Subtype.val s g x ↔ ambient (fun z : U => plane z) s (e.symm ∘ g) x
  unfold ambient
  rw [show (fun z : U => plane z) ∘ e.symm ∘ g = Subtype.val ∘ g by
    funext y; exact plane.apply_symm_apply _]

lemma roundOther {C J : Input.{u} 1} (hc : Full C) (dc : Disks C.N 1)
    (hj : Full J) (e : J.M = C.M) : RoundBase J.A := by
  have hd : ∃ f, IsDiffeomorphism C.M.smooth J.M.smooth f := by
    rw [e]; exact ⟨id,reflDiff _⟩
  obtain ⟨f,hf⟩ := hd
  obtain ⟨a,ha,_⟩ := faceMap C.F J.F hf (by
    rw [hc.1,hj.1]
    obtain ⟨i,_,_,ri⟩ := inv hf
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩; exact (bd hf x).mpr hx
    · intro hy; exact ⟨i y,(bd hf _).mp (by rwa [ri y]),ri y⟩)
  exact roundTransport ha (roundOfCap hc dc)

def Cylinder (V : Body.{u} 2) :=
  ∃ a : (Sphere 2 × unitInterval) ≃ₜ V.X,
    (∀ p, matchesAt (pair (ambient Subtype.val) (ambient Subtype.val))
      (charts V.smooth) a p) ∧
    ∀ p, a p ∈ boundary V.smooth ↔ p.2 = 0 ∨ p.2 = 1

def Insert (J : Input.{u} 1) (M : Joined J) (W : Body.{u} 2) :=
  ∃ (D : Input.{u} 1) (Q : Joined D), Full D ∧ D.M = W ∧ Cylinder D.N ∧
    Unchanged (resultBody M) (resultBody Q)

lemma finish (insert : ∀ (J : Input.{u} 1) (M : Joined J), Full J → RoundBase J.A →
    ∀ T : SumAtlas J.M J.N, Insert J M T.body) : crosscapJoinType.{u} := by
  intro X Y s C I P N hc hi dc di e he mark rp J M hj l r hy
  have := baseNonempty hc dc
  have := baseNonempty hi di
  have : Nonempty C.M.X := Nonempty.map C.F.map (baseNonempty hc dc)
  have : Nonempty I.M.X := Nonempty.map I.F.map (baseNonempty hi di)
  obtain ⟨T⟩ := sumAtlas C.M I.M
  have step : ∀ U V : Body.{u} 2, J.M = U → J.N = V →
      ∀ H : SumAtlas U V, Insert J M H.body := by
    rintro _ _ rfl rfl
    exact insert J M hj (roundOther hc dc hj l)
  obtain ⟨D,Q,hD,md,ann,f,hf⟩ := step _ _ l r T
  obtain ⟨B,L,u,hB,mb,ds,a,b,p,y,py⟩ := sumPresentation P N hc hi dc di T
  obtain ⟨G,g,hg⟩ := rp
  let E := (e.sumCongr g).trans u
  have em : ∀ x, E (Sum.inl x) ∈ range L.space.j ↔ x ∈ s := by
    intro x
    refine (p (e x)).trans ?_
    rw [← mark]
    exact e.injective.mem_set_image
  obtain ⟨w⟩ := disksNonempty dc
  let x := e.symm (P.space.j w)
  have px : E (Sum.inl x) ∈ range L.space.j :=
    (p (e x)).mpr (by simp [x])
  obtain ⟨z,rfl⟩ := g.surjective y
  obtain ⟨v,hv⟩ := px
  obtain ⟨t,ht⟩ := py
  obtain ⟨k,hk⟩ := hy
  have oe : openProduct (charts X.smooth) (charts P.smooth) e :=
    ⟨e.isOpenEmbedding,fun _ _ _ _ _ _ => diffeoPlots he _ _⟩
  refine ⟨B,D,L,Q,G,E,prodComp (g := u ∘ Sum.inl) oe a,prodComp (f := ⇑g) (g := u ∘ Sum.inr) ⟨g.isOpenEmbedding,hg⟩ b,
    Set.ext em,⟨_,mem_range_self z,t,ht⟩,
    ⟨⟨hB,ds,md.trans mb.symm,hD,ann⟩,v,t,?_⟩,f ∘ k,CapComparison.trans hk hf⟩
  rw [hv,ht]
  intro h
  have hmem : Sum.inr z ∈ connectedComponent (Sum.inl x : X.X ⊕ Bundles.Projective.Lines ℝ 2) := by
    change E (Sum.inr z) ∈ connectedComponent (E (Sum.inl x)) at h
    simpa using E.symm.continuous.mapsTo_connectedComponent _ h
  have self : (Sum.inl x : X.X ⊕ Bundles.Projective.Lines ℝ 2) ∈ connectedComponent (Sum.inl x) :=
    mem_connectedComponent
  rcases Sum.isPreconnected_iff.mp (isPreconnected_connectedComponent
      (x := (Sum.inl x : X.X ⊕ Bundles.Projective.Lines ℝ 2))) with ⟨_,_,h⟩|⟨_,_,h⟩
  · simp [h] at hmem
  · simp [h] at self

open scoped ContDiff
open private bridge Rising Rising.congr from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap

/-- Interpolate between translation and the identity with positive derivative. -/
lemma heightChange {a : ℝ} (ha : 0 < a) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ StrictMono F ∧
      (∀ t ≤ a, F t = t + a) ∧ (∀ t ≥ 3*a, F t = t) ∧
      ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ ∀ x, G (F x) = x := by
  have h (x : ℝ) : Rising (fun t => t+a) x :=
    ⟨contDiffAt_id.add contDiffAt_const,by rw [((hasDerivAt_id' x).add_const a).deriv]; norm_num⟩
  have k (x : ℝ) : Rising id x := ⟨contDiffAt_id,by simp⟩
  obtain ⟨F,l,r,p⟩ := bridge (a := a) (b := 3*a) (by linarith)
    (f := fun t => t+a) (g := id) (by simp; linarith)
    (Eventually.of_forall h) (Eventually.of_forall k)
  have m (x : ℝ) : Rising F x := by
    rcases le_total x a with hx|hx
    · exact Rising.congr (h x) (l x hx)
    rcases le_total (3*a) x with hy|hy
    · exact Rising.congr (k x) (r x hy)
    exact p x ⟨hx,hy⟩
  have mon := strictMono_of_deriv_pos (f := F) fun x => (m x).2
  refine ⟨F,contDiff_iff_contDiffAt.mpr fun x => (m x).1,mon,
    fun x hx => (l x hx).eq_of_nhds,fun x hx => (r x hx).eq_of_nhds,?_⟩
  have c : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.mpr fun x => (m x).1
  have sur : Function.Surjective F := by
    intro y
    let u := min a (y-a)
    let v := max (3*a) y
    have hu : u ≤ a := min_le_left _ _
    have hv : 3*a ≤ v := le_max_left _ _
    have z : y ∈ Icc (F u) (F v) := by
      rw [(l _ hu).eq_of_nhds,(r _ hv).eq_of_nhds]
      exact ⟨le_sub_iff_add_le.mp (min_le_right _ _),le_max_right _ _⟩
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show u ≤ v by linarith) c.continuous.continuousOn z
    exact ⟨t,ht⟩
  let E := (mon.orderIsoOfSurjective F sur).toHomeomorph
  exact ⟨E.symm,E.contDiff_symm_deriv (f' := deriv F) (fun x => (m x).2.ne')
    (fun x => (c.differentiable (by simp) x).hasDerivAt) c,E.symm_apply_apply⟩

structure Shift (w a : ℝ) where
  f : Ico (0:ℝ) w → Ico (0:ℝ) w
  cont : Continuous f
  inj : Function.Injective f
  plots : ∀ t, matchesAt (ambient Subtype.val) (ambient Subtype.val) f t
  low : ∀ t, t.val ≤ a → (f t).val = t.val + a
  high : ∀ t, 3*a ≤ t.val → f t = t
  lower : ∀ t, a ≤ (f t).val
  onto : ∀ t : Ico (0:ℝ) w, a ≤ t.val → t ∈ range f

lemma shiftExists {w a : ℝ} (ha : 0 < a) (hw : 3*a < w) : Nonempty (Shift w a) := by
  obtain ⟨F,c,m,l,r,g⟩ := heightChange ha
  have h0 : F 0 = a := by rw [l 0 ha.le,zero_add]
  have hw' := r w hw.le
  have lo (t : Ico (0:ℝ) w) : a ≤ F t := h0 ▸ m.monotone t.property.1
  let f : Ico (0:ℝ) w → Ico (0:ℝ) w := fun t =>
    ⟨F t,ha.le.trans (lo t),(m t.property.2).trans_eq hw'⟩
  refine ⟨f,(c.continuous.comp continuous_subtype_val).subtype_mk _,
    fun _ _ h => Subtype.ext (m.injective (congrArg Subtype.val h)),?_,
    fun t ht => l _ ht,fun t ht => Subtype.ext (r _ ht),lo,?_⟩
  · rintro _ d s p z rfl
    constructor
    · rintro ⟨U,o,b,G,H,e⟩
      exact ⟨U,o,b,F ∘ G,c.comp_contDiffOn H,e.fun_comp F⟩
    · rintro ⟨U,o,b,H,k,e⟩
      obtain ⟨G,hG,eg⟩ := g
      exact ⟨U,o,b,G ∘ H,hG.comp_contDiffOn k,
        (e.fun_comp G).trans (Eventually.of_forall fun y => eg (p y))⟩
  · intro t ht
    obtain ⟨x,hx,ex⟩ := intermediate_value_Icc (show (0:ℝ) ≤ w by linarith) c.continuous.continuousOn
      (show t.val ∈ Icc (F 0) (F w) by rw [h0,hw']; exact ⟨ht,t.property.2.le⟩)
    exact ⟨⟨x,hx.1,m.lt_iff_lt.mp (by rw [ex,hw']; exact t.property.2)⟩,Subtype.ext ex⟩

section
variable {A : HandleData.Closed.{u} 1} {W : Body.{u} 2} {i : A.X → W.X}
    (L : Collar A.smooth W i) {a : ℝ}

structure Push (a : ℝ) (L : Collar A.smooth W i) where
  f : W.X → W.X
  sm : IsSmoothEmbedding W.smooth W.smooth f
  off : ∀ x, f x ∉ range i
  near : ∀ x (s t : Ico (0:ℝ) L.width), s.val ≤ a → t.val = s.val + a →
    f (L.j (x,s)) = L.j (x,t)
  hit : ∀ x y (t : Ico (0:ℝ) L.width), t.val ≤ a →
    f x = L.j (y,t) → x = i y ∧ t.val = a
  cover : ∀ x, x ∈ range f ∨ ∃ p, p.2.val ≤ a ∧ L.j p = x

/-- Compress a collared body away from its original boundary. -/
lemma pushExists (ha : 0 < a) (hw : 3*a < L.width) [CompactSpace W.X] :
    Nonempty (Push (A := A) a L) := by
  classical
  obtain ⟨S⟩ := shiftExists ha hw
  have := A.closed.1
  have := W.smooth.topologicalManifold.hausdorff
  have e := L.product.1
  let k := Prod.map (id : A.X → A.X) S.f
  let f : W.X → W.X := fun x =>
    if h : x ∈ range L.j then L.j (k h.choose) else x
  have eq (p) : f (L.j p) = L.j (k p) := by
    unfold f
    rw [dite_eq_left (mem_range_self p)]
    exact congrArg (L.j ∘ k) (e.injective (mem_range_self (f := L.j) p).choose_spec)
  have fix (x) (h : x ∉ range L.j) : f x = x := dite_eq_right h
  have near (x) (h : x ∉ range L.j) : f =ᶠ[𝓝 x] id := by
    let b : A.X × Icc (0:ℝ) (3*a) → A.X × Ico (0:ℝ) L.width :=
      Prod.map id (inclusion (Icc_subset_Ico_right hw))
    have cb : Continuous b := continuous_id.prodMap (IsEmbedding.inclusion _).continuous
    have cl := (isCompact_range (e.continuous.comp cb)).isClosed
    have hx : x ∉ range (L.j ∘ b) := fun ⟨p,hp⟩ => h ⟨_,hp⟩
    filter_upwards [cl.isOpen_compl.mem_nhds hx] with y hy
    by_cases m : y ∈ range L.j
    · obtain ⟨⟨z,t⟩,rfl⟩ := m
      have ht : 3*a ≤ t.val := le_of_not_gt fun hh =>
        hy ⟨(z,⟨t.val,t.property.1,hh.le⟩),rfl⟩
      exact (eq _).trans (congrArg L.j (Prod.ext rfl (S.high t ht)))
    · exact fix y m
  have inj : Function.Injective f := by
    intro x y h
    by_cases hx : x ∈ range L.j <;> by_cases hy : y ∈ range L.j
    · obtain ⟨p,rfl⟩ := hx
      obtain ⟨q,rfl⟩ := hy
      rw [eq,eq] at h
      have u := e.injective h
      have u₁ := congrArg Prod.fst u
      have u₂ := congrArg Prod.snd u
      exact congrArg L.j (Prod.ext u₁ (S.inj u₂))
    · obtain ⟨p,rfl⟩ := hx
      rw [eq,fix _ hy] at h
      exact (hy ⟨_,h⟩).elim
    · obtain ⟨p,rfl⟩ := hy
      rw [eq,fix _ hx] at h
      exact (hx ⟨_,h.symm⟩).elim
    · rwa [fix _ hx,fix _ hy] at h
  have cf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ range L.j
    · obtain ⟨p,rfl⟩ := hx
      rw [ContinuousAt,← e.map_nhds_eq p, tendsto_map'_iff,eq]
      rw [show f ∘ L.j = L.j ∘ k from funext eq]
      exact (e.continuous.comp (continuous_id.prodMap S.cont)).continuousAt
    · exact continuousAt_id.congr (near x hx).symm
  have emb := (cf.isClosedEmbedding inj).isEmbedding
  have m : ∀ x, matchesAt (charts W.smooth) (charts W.smooth) f x := by
    intro x d s p z px
    have step (c : ContinuousAt p z) :
        charts W.smooth s p z ↔ charts W.smooth s (f ∘ p) z := by
      by_cases hx : p z ∈ range L.j
      · obtain ⟨q,hq⟩ := pullLocal c (e.isOpen_range.mem_nhds hx)
        have E : L.j ∘ k ∘ q =ᶠ[𝓝 z] f ∘ p :=
          (hq.fun_comp f).mono fun t ht => (eq (q t)).symm.trans ht
        exact (chartsCongr W.smooth hq).symm.trans <| (L.product.2 _ d s q z rfl).symm.trans <|
          (and_congr Iff.rfl (S.plots _ d s (Prod.snd ∘ q) z rfl)).trans <|
          (L.product.2 _ d s (k ∘ q) z rfl).trans (chartsCongr W.smooth E)
      · exact chartsCongr W.smooth (c.eventually (near _ hx).symm)
    exact ⟨fun h => (step h.1).mp h,fun h => (step (emb.isInducing.continuousAt_iff.mpr h.1)).mpr h⟩
  have hit (x y) (t : Ico (0:ℝ) L.width) (ht : t.val ≤ a) (h : f x = L.j (y,t)) :
      x = i y ∧ t.val = a := by
    by_cases hx : x ∈ range L.j
    · obtain ⟨⟨z,u⟩,rfl⟩ := hx
      rw [eq] at h
      have H := e.injective h
      have hu : S.f u = t := congrArg Prod.snd H
      subst t
      have v := le_antisymm ht (S.lower u)
      let t0 : Ico (0:ℝ) L.width := ⟨0,le_rfl,L.pos⟩
      have z0 : (S.f t0).val = a := (S.low t0 ha.le).trans (zero_add _)
      exact ⟨(congrArg L.j (Prod.ext (show z = y from congrArg Prod.fst H)
        (S.inj (Subtype.ext (v.trans z0.symm))))).trans (L.base _),v⟩
    · rw [fix x hx] at h
      exact (hx ⟨_,h.symm⟩).elim
  refine ⟨f,embeddingOfMatches emb (smoothOfMatches cf m) m,?_,?_,hit,?_⟩
  · rintro x ⟨y,hy⟩
    exact ha.ne (hit x y ⟨0,le_rfl,L.pos⟩ ha.le (hy.symm.trans (L.base y).symm)).2
  · intro x s t hs ht
    exact (eq _).trans (congrArg L.j (Prod.ext rfl (Subtype.ext ((S.low _ hs).trans ht.symm))))
  · intro x
    by_cases hx : x ∈ range L.j
    · obtain ⟨⟨y,t⟩,rfl⟩ := hx
      rcases le_total t.val a with h|h
      · exact .inr ⟨(y,t),h,rfl⟩
      obtain ⟨u,rfl⟩ := S.onto t h
      exact .inl ⟨L.j (y,u),eq _⟩
    · exact .inl ⟨x,fix _ hx⟩
end

section
open C3_1.Time
variable {X : Type u} [TopologicalSpace X] {B : Base 1 X} {S : Bulk 1 X}

lemma cylinderTest (h : Covers B S) {d : ℕ} (s : Set (ModelData.Euclidean d))
    (p : s → X × unitInterval) (z : s) :
    charts S s p z ↔ pair (charts B) (ambient Subtype.val) s p z := by
  obtain ⟨c,hc,b,hp⟩ := patches B (p z)
  have h1 := ((patch_source _ _ _).mp hp).1
  have e (y : X × unitInterval) : (patch c b y).val 0 = (c y.1).val 0 :=
    first c b y 0
  have e' (y : X × unitInterval) :
      (patch c b y).val 1 = if b then 1-y.2.val else y.2.val := last c b y
  refine (testChart S (h c hc b) s p z hp).trans ?_
  change _ ↔ charts B s (Prod.fst ∘ p) z ∧ _
  refine Iff.trans ?_ (and_congr (testChart B hc s (Prod.fst ∘ p) z h1).symm Iff.rfl)
  constructor
  · rintro ⟨cp,hp'⟩
    refine ⟨⟨continuous_fst.continuousAt.comp cp,?_⟩,?_⟩
    · apply DiskAtlas.post (j := fun y : X × unitInterval => (c y.1).val) hp' isOpen_univ (mem_univ _)
        (T := fun v => fun _ : Fin 1 => v 0) (by fun_prop)
      exact Eventually.of_forall fun y => funext fun i => by
        rw [Subsingleton.elim i 0]; exact e _
    · apply DiskAtlas.post (j := fun y : X × unitInterval => y.2.val) hp' isOpen_univ (mem_univ _)
        (T := fun v => if b then 1-v 1 else v 1) (by cases b <;> simp <;> fun_prop)
      exact Eventually.of_forall fun y => by dsimp; rw [e']; cases b <;> simp
  · rintro ⟨⟨cp,U,o,u,F,H,q⟩,V,v,w,G,K,r⟩
    have ct : ContinuousAt (Prod.snd ∘ p) z := IsInducing.subtypeVal.continuousAt_iff.mpr
      (((K.contDiffAt (v.mem_nhds w)).continuousAt.comp continuousAt_subtype_val).congr r)
    refine ⟨cp.prodMk_nhds ct,U ∩ V,o.inter v,⟨u,w⟩,
      fun x => ![F x 0,if b then 1-G x else G x],?_,?_⟩
    · apply contDiffOn_pi.mpr
      intro i
      fin_cases i
      · exact (contDiffOn_pi.mp H 0).mono inter_subset_left
      · cases b
        · exact K.mono inter_subset_right
        · exact contDiffOn_const.sub (K.mono inter_subset_right)
    · filter_upwards [q,r] with y hy hy'
      funext i
      fin_cases i
      · exact (congrFun hy 0).trans (e _).symm
      · change (if b then 1-G y.val else G y.val) = (patch c b (p y)).val 1
        rw [e',hy']; rfl
end

structure Tube (A : HandleData.Closed.{u} 1) where
  S : Manifold 2 .halfSpace (A.X × unitInterval)
  plots : ∀ {d} (s : Set (ModelData.Euclidean d)) (p : s → A.X × unitInterval) (z : s),
    charts S s p z ↔ pair (charts A.smooth) (ambient Subtype.val) s p z
  edge : ∀ p, p ∈ boundary S ↔ p.2 = 0 ∨ p.2 = 1

lemma tubeExists (A : HandleData.Closed.{u} 1) : Nonempty (Tube A) := by
  obtain ⟨B,h,k⟩ := exists_boundaryless_euclidean_smoothManifold A.smooth A.closed.2
  obtain ⟨S,c⟩ := Time.covers_exists B
  have e : IsDiffeomorphism B A.smooth id := ⟨k,id,h,fun _ => rfl,fun _ => rfl⟩
  refine ⟨S,fun s f z => (cylinderTest c s f z).trans
    (and_congr (diffeoPlots e (Prod.fst ∘ f) z) Iff.rfl),?_⟩
  rintro ⟨x,t⟩
  rw [Time.boundary_eq c]
  simp [mem_range,Time.slice,eq_comm]

abbrev Tube.body {A : HandleData.Closed.{u} 1} (D : Tube A) : Body 2 := ⟨_,_,D.S⟩

lemma Tube.cylinder {A : HandleData.Closed.{u} 1} (D : Tube A) (h : RoundBase A) :
    Cylinder D.body := by
  obtain ⟨e,m⟩ := h
  refine ⟨e.prodCongr (Homeomorph.refl _),?_,fun p => D.edge _⟩
  intro _ d s f z _
  exact (and_congr (m _ d s (Prod.fst ∘ f) z rfl) Iff.rfl).trans
    (D.plots s (Prod.map e id ∘ f) z).symm

section
variable {I J : Set ℝ}

lemma realMap (f : I → J) (F G : ℝ → ℝ) (hf : ContDiff ℝ ∞ F)
    (hg : ContDiff ℝ ∞ G) (a : ∀ t, (f t).val = F t)
    (b : ∀ t, G (f t) = t.val) :
    IsEmbedding f ∧ ∀ t, matchesAt (ambient Subtype.val) (ambient Subtype.val) f t := by
  have c : Continuous f := IsInducing.subtypeVal.continuous_iff.mpr
    (show Continuous (Subtype.val ∘ f) from (funext a : Subtype.val ∘ f = F ∘ Subtype.val).symm ▸
      hf.continuous.comp continuous_subtype_val)
  have eq : (G ∘ Subtype.val) ∘ f = Subtype.val := funext b
  refine ⟨IsEmbedding.of_comp c (hg.continuous.comp continuous_subtype_val)
    (by rw [eq]; exact IsEmbedding.subtypeVal),?_⟩
  intro _ d s p z _
  constructor
  · rintro ⟨U,o,u,H,k,e⟩
    exact ⟨U,o,u,F ∘ H,hf.comp_contDiffOn k,
      (e.fun_comp F).trans (Eventually.of_forall fun y => (a (p y)).symm)⟩
  · rintro ⟨U,o,u,H,k,e⟩
    exact ⟨U,o,u,G ∘ H,hg.comp_contDiffOn k,
      (e.fun_comp G).trans (Eventually.of_forall fun y => b (p y))⟩

variable {A : HandleData.Closed.{u} 1} {Z : Body.{u} 2}

def sides (f g : A.X × I → Z.X) : (A.X ⊕ A.X) × I → Z.X :=
  Sum.elim f g ∘ Equiv.sumProdDistrib _ _ _

lemma sideProduct (H : SumAtlas A.toBody A.toBody) {f g : A.X × I → Z.X}
    (hf : openProduct (pair (charts A.smooth) (ambient Subtype.val)) (charts Z.smooth) f)
    (hg : openProduct (pair (charts A.smooth) (ambient Subtype.val)) (charts Z.smooth) g)
    (dis : ∀ p q, f p ≠ g q) :
    openProduct (pair (charts H.S) (ambient Subtype.val)) (charts Z.smooth)
      (sides (A := A) (Z := Z) f g) := by
  have h : IsOpenEmbedding (Sum.elim f g) := by
    refine .of_continuous_injective_isOpenMap (hf.1.continuous.sumElim hg.1.continuous)
      ?_ (hf.1.isOpenMap.sumElim hg.1.isOpenMap)
    rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (hf.1.injective e)
    · exact (dis x y e).elim
    · exact (dis y x e.symm).elim
    · exact congrArg Sum.inr (hg.1.injective e)
  have e : IsOpenEmbedding (sides (A := A) (Z := Z) f g) :=
    h.comp Homeomorph.sumProdDistrib.isOpenEmbedding
  refine ⟨e,?_⟩
  rintro ⟨x|y,t⟩
  · exact localProduct H.l e.isEmbedding hf x t
  · exact localProduct H.r e.isEmbedding hg y t

lemma endProduct (D : Tube A) {f : I → unitInterval}
    (hf : openProduct (ambient Subtype.val) (ambient Subtype.val) f) :
    openProduct (pair (charts A.smooth) (ambient Subtype.val)) (charts D.S)
      (Prod.map id f) :=
  ⟨IsOpenEmbedding.id.prodMap hf.1,fun _ d s p z _ =>
    (and_congr Iff.rfl (hf.2 _ d s (Prod.snd ∘ p) z rfl)).trans
      (D.plots s (Prod.map id f ∘ p) z).symm⟩

lemma stripProduct {K : Input.{u} 1} (M : Joined K) {f : I → Ioo (-K.L.width) K.R.width}
    (hf : openProduct (ambient Subtype.val) (ambient Subtype.val) f) :
    openProduct (pair (charts K.A.smooth) (ambient Subtype.val)) (charts M.smooth)
      (M.space.seam ∘ Prod.map id f) :=
  ⟨M.seam.1.comp (IsOpenEmbedding.id.prodMap hf.1),fun _ d s p z _ =>
    (and_congr Iff.rfl (hf.2 _ d s (Prod.snd ∘ p) z rfl)).trans
      (M.seam.2 _ d s (Prod.map id f ∘ p) z rfl)⟩
end

structure Width (J : Input.{u} 1) where
  a : ℝ
  pos : 0 < a
  l : 3*a < J.L.width
  r : 3*a < J.R.width

namespace Width
variable {J : Input.{u} 1} (w : Width J)
abbrev Time := Ioo (-J.L.width) J.R.width
abbrev Half := Ico (0:ℝ) w.a
abbrev Window := Ioo (-w.a) w.a

def up (s : w.Half) : unitInterval :=
  ⟨s.val / (2*w.a),div_nonneg s.property.1 (by have := w.pos; positivity),
    (div_le_iff₀ (by have := w.pos; positivity : 0 < 2*w.a)).mpr (by linarith [s.property.2,w.pos])⟩

def down (s : w.Half) : unitInterval :=
  ⟨1-(w.up s).val,sub_nonneg.mpr (w.up s).property.2,sub_le_self _ (w.up s).property.1⟩

def mid (s : unitInterval) : Time (J := J) :=
  ⟨2*w.a*s.val-w.a,by constructor <;>
    nlinarith [s.property.1,s.property.2,w.pos,w.l,w.r]⟩

def left (s : w.Window) : Time (J := J) :=
  ⟨s.val-w.a,by constructor <;> linarith [w.pos,w.l,w.r,s.property.1,s.property.2]⟩

def right (s : w.Window) : Time (J := J) :=
  ⟨w.a-s.val,by constructor <;> linarith [w.pos,w.l,w.r,s.property.1,s.property.2]⟩

lemma upBound (s : w.Half) : (w.up s).val < 1/2 := by
  apply (div_lt_iff₀ (by have := w.pos; positivity : 0 < 2*w.a)).mpr
  linarith [s.property.2]

lemma upPlot : openProduct (ambient Subtype.val) (ambient Subtype.val) w.up := by
  have h := realMap w.up (fun s => s / (2*w.a)) (fun t => t*(2*w.a))
    (by fun_prop) (by fun_prop) (fun _ => rfl) (fun s => div_mul_cancel₀ _ (by have := w.pos; positivity))
  refine ⟨⟨h.1,?_⟩,h.2⟩
  have eq : range w.up = {s : unitInterval | s.val < 1/2} := by
    ext t
    constructor
    · rintro ⟨s,rfl⟩; exact w.upBound s
    · intro ht
      change t.val < 1/2 at ht
      have := w.pos
      refine ⟨⟨t.val*(2*w.a),mul_nonneg t.property.1 (by positivity),by nlinarith⟩,
        Subtype.ext (mul_div_cancel_right₀ _ (by positivity))⟩
  rw [eq]; exact isOpen_lt continuous_subtype_val continuous_const

lemma downPlot : openProduct (ambient Subtype.val) (ambient Subtype.val) w.down := by
  have := w.pos
  have h := realMap w.down (fun s => 1-s / (2*w.a)) (fun t => (1-t)*(2*w.a))
    (by fun_prop) (by fun_prop) (fun _ => rfl) (by
      intro s; simp only [down,up,sub_sub_cancel]; exact div_mul_cancel₀ _ (by positivity))
  refine ⟨⟨h.1,?_⟩,h.2⟩
  have eq : range w.down = {s : unitInterval | 1/2 < s.val} := by
    ext t
    constructor
    · rintro ⟨s,rfl⟩
      change 1/2 < 1-(w.up s).val
      linarith [w.upBound s]
    · intro ht
      change 1/2 < t.val at ht
      refine ⟨⟨(1-t.val)*(2*w.a),mul_nonneg (sub_nonneg.mpr t.property.2) (by positivity),
        by nlinarith⟩,Subtype.ext ?_⟩
      simp only [down,up,mul_div_cancel_right₀ _ (by positivity : 2*w.a ≠ 0),sub_sub_cancel]
  rw [eq]; exact isOpen_lt continuous_const continuous_subtype_val

lemma leftPlot : openProduct (ambient Subtype.val) (ambient Subtype.val) w.left := by
  have h := realMap w.left (fun s => s-w.a) (fun t => t+w.a)
    (by fun_prop) (by fun_prop) (fun _ => rfl) (fun _ => sub_add_cancel _ _)
  refine ⟨⟨h.1,?_⟩,h.2⟩
  have eq : range w.left = (fun t => t.val + w.a) ⁻¹' w.Window := by
    ext t
    constructor
    · rintro ⟨s,rfl⟩; simp [left]
    · intro ht; exact ⟨⟨_,ht⟩,Subtype.ext (add_sub_cancel_right _ _)⟩
  rw [eq]; exact isOpen_Ioo.preimage (continuous_subtype_val.add continuous_const)

lemma rightPlot : openProduct (ambient Subtype.val) (ambient Subtype.val) w.right := by
  have h := realMap w.right (fun s => w.a-s) (fun t => w.a-t)
    (by fun_prop) (by fun_prop) (fun _ => rfl) (fun _ => sub_sub_cancel _ _)
  refine ⟨⟨h.1,?_⟩,h.2⟩
  have eq : range w.right = (fun t => w.a-t.val) ⁻¹' w.Window := by
    ext t
    constructor
    · rintro ⟨s,rfl⟩; simp [right]
    · intro ht; exact ⟨⟨_,ht⟩,Subtype.ext (sub_sub_cancel _ _)⟩
  rw [eq]; exact isOpen_Ioo.preimage (continuous_const.sub continuous_subtype_val)

lemma midPlot : IsEmbedding w.mid ∧
    ∀ t, matchesAt (ambient Subtype.val) (ambient Subtype.val) w.mid t := by
  have := w.pos
  exact realMap w.mid (fun s => 2*w.a*s-w.a) (fun t => (t+w.a)/(2*w.a))
    (by fun_prop) (by fun_prop) (fun _ => rfl) (by
      intro s; simp only [mid,sub_add_cancel]; exact mul_div_cancel_left₀ _ (by positivity))

lemma midRange (t : Time (J := J)) (l : -w.a ≤ t.val) (r : t.val ≤ w.a) : t ∈ range w.mid := by
  have hp : 0 < 2*w.a := by linarith [w.pos]
  refine ⟨⟨(t.val+w.a)/(2*w.a),div_nonneg (by linarith) hp.le,
    (div_le_iff₀ hp).mpr (by linarith)⟩,Subtype.ext ?_⟩
  simp only [mid,mul_div_cancel₀ _ hp.ne',add_sub_cancel_right]

variable (H : SumAtlas J.A.toBody J.A.toBody) (D : Tube J.A) (M : Joined J)

def ends : J.A.X ⊕ J.A.X → D.body.X :=
  Sum.elim (fun x => (x,0)) (fun x => (x,1))

lemma endsFull : range (ends D) = boundary D.body.smooth := by
  ext ⟨x,t⟩
  refine Iff.trans ?_ (D.edge _).symm
  simp [mem_range,ends,eq_comm]

def collar : Collar H.S D.body (ends D) where
  width := w.a
  pos := w.pos
  j := sides (A := J.A) (Z := D.body) (Prod.map id w.up) (Prod.map id w.down)
  base := by
    rintro (x|x)
    · exact Prod.ext rfl (Subtype.ext (zero_div _))
    · exact Prod.ext rfl (Subtype.ext (by change 1-(0:ℝ)/(2*w.a) = 1; simp))
  inward := by
    have p : 2*w.a ≠ 0 := by linarith [w.pos]
    rintro ⟨x|x,t⟩
    · refine (D.edge (x,w.up t)).trans ?_
      change w.up t = 0 ∨ w.up t = 1 ↔ t.val = 0
      have ne : w.up t ≠ 1 := by
        intro h; have a := w.upBound t; rw [h] at a; norm_num at a
      rw [or_iff_left ne,Subtype.ext_iff]
      simp [up,div_eq_zero_iff,p]
    · refine (D.edge (x,w.down t)).trans ?_
      change w.down t = 0 ∨ w.down t = 1 ↔ t.val = 0
      have ne : w.down t ≠ 0 := by
        intro h
        have k : 1-(w.up t).val = 0 := congrArg Subtype.val h
        linarith [w.upBound t]
      rw [or_iff_right ne,Subtype.ext_iff]
      simp [down,up,div_eq_zero_iff,p]
  product := sideProduct (A := J.A) (Z := D.body) H
    (endProduct D w.upPlot) (endProduct D w.downPlot) (by
      intro p q h
      have e : (w.up p.2).val = 1-(w.up q.2).val := congrArg (fun t => t.2.val) h
      linarith [w.upBound p.2,w.upBound q.2])

def middle : D.body.X → M.space.Y := M.space.seam ∘ Prod.map id w.mid

lemma middleEmb : IsSmoothEmbedding D.body.smooth M.smooth (w.middle D M) := by
  have e : IsEmbedding (w.middle D M) :=
    M.space.patch.isEmbedding.comp (IsEmbedding.id.prodMap w.midPlot.1)
  have m : ∀ x, matchesAt (charts D.S) (charts M.smooth) (w.middle D M) x := by
    intro _ d s f z _
    exact (D.plots s f z).trans <|
      (and_congr Iff.rfl (w.midPlot.2 _ d s (Prod.snd ∘ f) z rfl)).trans
        (M.seam.2 _ d s (Prod.map id w.mid ∘ f) z rfl)
  exact embeddingOfMatches e (smoothOfMatches e.continuous m) m

def window : (J.A.X ⊕ J.A.X) × w.Window → M.space.Y :=
  sides (A := J.A) (Z := resultBody M)
    (M.space.seam ∘ Prod.map id w.left) (M.space.seam ∘ Prod.map id w.right)

include H in
lemma windowPlot : openProduct (pair (charts H.S) (ambient Subtype.val))
    (charts M.smooth) (w.window M) := by
  refine sideProduct (A := J.A) (Z := resultBody M) H
    (stripProduct M w.leftPlot) (stripProduct M w.rightPlot) ?_
  intro p q h
  have e : p.2.val-w.a = w.a-q.2.val :=
    congrArg (fun t => t.2.val) (M.space.patch.injective h)
  linarith [p.2.property.2,q.2.property.2]

lemma middleCover (x : J.A.X) (t : Time (J := J)) (l : -w.a ≤ t.val) (r : t.val ≤ w.a) :
    M.space.seam (x,t) ∈ range (w.middle D M) := by
  obtain ⟨s,rfl⟩ := w.midRange t l r
  exact ⟨(x,s),rfl⟩

lemma outsideEmb {W V Z : Body.{u} 2} (T : SumAtlas W V)
    {f : W.X → Z.X} {g : V.X → Z.X}
    (hf : IsSmoothEmbedding W.smooth Z.smooth f) (hg : IsSmoothEmbedding V.smooth Z.smooth g)
    (dis : ∀ x y, f x ≠ g y) [CompactSpace W.X] [CompactSpace V.X] :
    IsSmoothEmbedding T.S Z.smooth (Sum.elim f g) := by
  have := Z.smooth.topologicalManifold.hausdorff
  have ef := (continuous_iff_continuousAt.mpr fun x => (hf.1 x).1).isClosedEmbedding hf.2.1
  have eg := (continuous_iff_continuousAt.mpr fun x => (hg.1 x).1).isClosedEmbedding hg.2.1
  have c := ef.continuous.sumElim eg.continuous
  have e : IsEmbedding (Sum.elim f g) := by
    apply IsClosedEmbedding.isEmbedding
    apply c.isClosedEmbedding
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (hf.2.1 h)
    · exact (dis x y h).elim
    · exact (dis y x h.symm).elim
    · exact congrArg Sum.inr (hg.2.1 h)
  have m : ∀ x, matchesAt (charts T.S) (charts Z.smooth) (Sum.elim f g) x := by
    intro x d s p z px
    have step (h : ContinuousAt p z) :
        charts T.S s p z ↔ charts Z.smooth s (Sum.elim f g ∘ p) z := by
      cases x with
      | inl x =>
        obtain ⟨q,a⟩ := pullLocal h (isOpen_range_inl.mem_nhds (px.symm ▸ mem_range_self x))
        exact (chartsCongr T.S a).symm.trans <| (T.l.2 _ d s q z rfl).symm.trans <|
          Iff.trans ⟨smoothPlots hf.1,recoverPlot ef.isEmbedding hf⟩
            (chartsCongr Z.smooth (a.fun_comp (Sum.elim f g)))
      | inr x =>
        obtain ⟨q,a⟩ := pullLocal h (isOpen_range_inr.mem_nhds (px.symm ▸ mem_range_self x))
        exact (chartsCongr T.S a).symm.trans <| (T.r.2 _ d s q z rfl).symm.trans <|
          Iff.trans ⟨smoothPlots hg.1,recoverPlot eg.isEmbedding hg⟩
            (chartsCongr Z.smooth (a.fun_comp (Sum.elim f g)))
    exact ⟨fun h => (step h.1).mp h,fun h => (step (e.isInducing.continuousAt_iff.mpr h.1)).mpr h⟩
  exact embeddingOfMatches e (smoothOfMatches c m) m

variable (P : Push (A := J.A) w.a J.L) (Q : Push (A := J.A) w.a (rightCollar J))

def outer : J.M.X ⊕ J.N.X → M.space.Y := Sum.elim (M.space.i ∘ P.f) (M.space.j ∘ Q.f)

lemma outerEmb (T : SumAtlas J.M J.N) : IsSmoothEmbedding T.S M.smooth (w.outer M P Q) := by
  have := J.cm
  have := J.cn
  refine outsideEmb (Z := resultBody M) T ((paramEmb P.sm).comp (paramEmb M.left)).embedding
    ((paramEmb Q.sm).comp (paramEmb M.right)).embedding ?_
  intro x y h
  obtain ⟨z,hz,_⟩ := (M.space.meet _ _).mp h
  exact P.off x ⟨z,hz⟩

lemma midBounds (t : unitInterval) : -w.a ≤ (w.mid t).val ∧ (w.mid t).val ≤ w.a := by
  simp only [mid]
  constructor <;> nlinarith [w.pos,t.property.1,t.property.2]

lemma outerHit (z : J.M.X ⊕ J.N.X) (y : J.A.X) (t : unitInterval)
    (h : w.outer M P Q z = w.middle D M (y,t)) :
    ∃ x, Sum.map J.F.map (J.G.map ∘ J.h) x = z ∧ ends D x = (y,t) := by
  have ha := w.pos
  obtain ⟨l,r⟩ := w.midBounds t
  cases z with
  | inl x =>
    change M.space.i (P.f x) = M.space.seam (y,w.mid t) at h
    rcases le_total (w.mid t).val 0 with ht|ht
    · rw [M.space.minus _ ht] at h
      obtain ⟨hx,e⟩ := P.hit x y _ (neg_le.mp l) (M.space.left.injective h)
      change -(2*w.a*t.val-w.a) = w.a at e
      have et : t = 0 := Subtype.ext (mul_left_cancel₀ (by positivity : 2*w.a ≠ 0)
        (show 2*w.a*t.val = 2*w.a*0 by linarith))
      exact ⟨Sum.inl y,congrArg Sum.inl hx.symm,Prod.ext rfl et.symm⟩
    · rw [M.space.plus _ ht] at h
      obtain ⟨u,hu,_⟩ := (M.space.meet _ _).mp h
      exact (P.off x ⟨u,hu⟩).elim
  | inr x =>
    change M.space.j (Q.f x) = M.space.seam (y,w.mid t) at h
    rcases le_total 0 (w.mid t).val with ht|ht
    · rw [M.space.plus _ ht] at h
      obtain ⟨hx,e⟩ := Q.hit x y ⟨_,ht,(w.mid t).property.2⟩ r (M.space.right.injective h)
      change 2*w.a*t.val-w.a = w.a at e
      have et : t = 1 := Subtype.ext (mul_left_cancel₀ (by positivity : 2*w.a ≠ 0)
        (show 2*w.a*t.val = 2*w.a*1 by linarith))
      exact ⟨Sum.inr y,congrArg Sum.inr hx.symm,Prod.ext rfl et.symm⟩
    · rw [M.space.minus _ ht] at h
      obtain ⟨u,_,hu⟩ := (M.space.meet _ _).mp h.symm
      exact (Q.off x ⟨u,hu⟩).elim

lemma unionCover (z : M.space.Y) :
    z ∈ range (w.outer M P Q) ∨ z ∈ range (w.middle D M) := by
  rcases allSides M.space z with ⟨x,rfl⟩|⟨x,rfl⟩
  · rcases P.cover x with ⟨y,rfl⟩|⟨⟨y,t⟩,ht,rfl⟩
    · exact .inl ⟨Sum.inl y,rfl⟩
    change t.val ≤ w.a at ht
    let u : Time (J := J) := ⟨-t.val,neg_lt_neg t.property.2,
      (neg_nonpos.mpr t.property.1).trans_lt J.R.pos⟩
    have e : M.space.seam (y,u) = M.space.i (J.L.j (y,t)) := by
      rw [M.space.minus _ (neg_nonpos.mpr t.property.1)]
      exact congrArg (M.space.i ∘ J.L.j) (Prod.ext rfl (Subtype.ext (neg_neg t.val)))
    rw [← e]
    exact .inr (w.middleCover D M y u (neg_le_neg ht)
      ((neg_nonpos.mpr t.property.1).trans w.pos.le))
  · rcases Q.cover x with ⟨y,rfl⟩|⟨⟨y,t⟩,ht,rfl⟩
    · exact .inl ⟨Sum.inr y,rfl⟩
    change t.val ≤ w.a at ht
    let u : Time (J := J) :=
      ⟨t.val,(neg_lt_zero.mpr J.L.pos).trans_le t.property.1,t.property.2⟩
    exact .inr ((M.space.plus (y,u) t.property.1) ▸
      w.middleCover D M y u ((neg_nonpos.mpr w.pos.le).trans t.property.1) ht)

variable (T : SumAtlas J.M J.N)

def outsideCollar : Collar H.S T.body (Sum.map J.F.map (J.G.map ∘ J.h)) where
  width := w.a
  pos := w.pos
  j := both (cut (A := J.A) J.L (r := w.a) (by linarith [w.l,w.pos]))
    (cut (A := J.A) (rightCollar J) (r := w.a)
      (show w.a ≤ J.R.width by linarith [w.r,w.pos]))
  base := by
    rintro (x|x)
    · exact congrArg Sum.inl (J.L.base x)
    · exact congrArg Sum.inr ((rightCollar J).base x)
  inward := by
    rintro ⟨x|y,t⟩
    · exact (T.bl _).trans (J.L.inward _)
    · exact (T.br _).trans ((rightCollar J).inward _)
  product := bothProduct H T (cutProd (A := J.A) J.L _) (cutProd (A := J.A) (rightCollar J) _)

lemma negWindow (z : (J.A.X ⊕ J.A.X) × w.Window) (h : z.2.val ≤ 0) :
    w.window M z = w.outer M P Q ((w.outsideCollar H T).j
      (z.1,⟨-z.2.val,neg_nonneg.mpr h,by change -z.2.val < w.a; simpa using neg_lt_neg z.2.property.1⟩)) := by
  rcases z with ⟨x|x,t⟩ <;> change t.val ≤ 0 at h
  · change M.space.seam (x,w.left t) = M.space.i (P.f (J.L.j
      (x,⟨-t.val,neg_nonneg.mpr h,by linarith [t.property.1,w.l,w.pos]⟩)))
    have ht : (w.left t).val ≤ 0 := sub_nonpos.mpr (h.trans w.pos.le)
    rw [M.space.minus _ ht]
    exact congrArg M.space.i (P.near x _ _ (by dsimp; linarith [t.property.1])
      (by simp only [left]; ring)).symm
  · change M.space.seam (x,w.right t) = M.space.j (Q.f ((rightCollar J).j
      (x,⟨-t.val,neg_nonneg.mpr h,show -t.val < J.R.width by linarith [t.property.1,w.r,w.pos]⟩)))
    have ht : 0 ≤ (w.right t).val := sub_nonneg.mpr (h.trans w.pos.le)
    rw [M.space.plus _ ht]
    exact congrArg M.space.j (Q.near x _ ⟨_,ht,(w.right t).property.2⟩
      (by dsimp; linarith [t.property.1]) (by simp only [right]; ring)).symm

lemma posWindow (z : (J.A.X ⊕ J.A.X) × w.Window) (h : 0 ≤ z.2.val) :
    w.window M z = w.middle D M ((w.collar H D).j (z.1,⟨z.2.val,h,z.2.property.2⟩)) := by
  have ha := w.pos
  rcases z with ⟨x|x,t⟩
  · change M.space.seam (x,w.left t) = M.space.seam (x,w.mid (w.up ⟨t.val,h,t.property.2⟩))
    apply congrArg M.space.seam
    exact Prod.ext rfl (Subtype.ext (by simp only [mid,left,up,mul_div_cancel₀ _ (by positivity : 2*w.a ≠ 0)]))
  · change M.space.seam (x,w.right t) = M.space.seam (x,w.mid (w.down ⟨t.val,h,t.property.2⟩))
    apply congrArg M.space.seam
    exact Prod.ext rfl (Subtype.ext (by
      simp only [mid,right,down,up,mul_sub,mul_one,mul_div_cancel₀ _ (by positivity : 2*w.a ≠ 0)]
      ring))

include H T in
lemma meet (x : J.M.X ⊕ J.N.X) (y : D.body.X) :
    w.outer M P Q x = w.middle D M y ↔
      ∃ a, Sum.map J.F.map (J.G.map ∘ J.h) a = x ∧ ends D a = y := by
  constructor
  · exact w.outerHit D M P Q x y.1 y.2
  rintro ⟨a,rfl,rfl⟩
  let t : w.Window := ⟨0,neg_lt_zero.mpr w.pos,w.pos⟩
  have e := (w.negWindow H M P Q T (a,t) le_rfl).symm.trans (w.posWindow H D M (a,t) le_rfl)
  have eq : -t.val = 0 := neg_zero
  have b : (w.outsideCollar H T).j (a,⟨-t.val,neg_nonneg.mpr le_rfl,
      by change -t.val < w.a; simpa using neg_lt_neg t.property.1⟩) = Sum.map J.F.map (J.G.map ∘ J.h) a :=
    by
      refine Eq.trans ?_ ((w.outsideCollar H T).base a)
      exact congrArg (w.outsideCollar H T).j (Prod.ext rfl (Subtype.ext eq))
  exact (congrArg (w.outer M P Q) b.symm).trans (e.trans (congrArg (w.middle D M)
    ((w.collar H D).base a)))
end Width

/-- Cut at heights ±a in the signed seam. The old pieces are compressed
by a translation near each end and stay fixed beyond height 3a. -/
theorem insertCylinder (J : Input.{u} 1) (M : Joined J) (hj : Full J) (round : RoundBase J.A)
    (T : SumAtlas J.M J.N) : Insert J M T.body := by
  have := J.cm
  have := J.cn
  have := J.A.closed.1
  have : Nonempty J.A.X := by
    obtain ⟨e,_⟩ := round
    exact ⟨e ⟨Polar.plane (1 : ℂ),by rw [Polar.plane.norm_map,norm_one]⟩⟩
  obtain ⟨H⟩ := sumAtlas J.A.toBody J.A.toBody
  obtain ⟨D⟩ := tubeExists J.A
  let a := min J.L.width J.R.width / 4
  have ha : 0 < a := div_pos (lt_min J.L.pos J.R.pos) (by norm_num)
  have h : 3*a < min J.L.width J.R.width := by unfold a at *; linarith
  let w : Width J := ⟨a,ha,(lt_min_iff.mp h).1,(lt_min_iff.mp h).2⟩
  obtain ⟨P⟩ := pushExists (A := J.A) J.L w.pos w.l
  obtain ⟨Q⟩ := pushExists (A := J.A) (rightCollar J) w.pos w.r
  obtain ⟨K,U,e,hK,m,n,he,_⟩ := present (sumBase (A := J.A) (B := J.A) H)
    T.body D.body (resultBody M) (inferInstanceAs (CompactSpace (J.M.X ⊕ J.N.X)))
    (inferInstanceAs (CompactSpace (J.A.X × unitInterval))) M.closed
    (w.outsideCollar H T) (w.collar H D) (sumRange T hj.1 (rightRange hj))
    (Width.endsFull D) (w.outer M P Q) (w.middle D M) (w.outerEmb M P Q T)
    (w.middleEmb D M) (w.meet H D M P Q T) (w.unionCover D M P Q)
    (w.window M) (w.windowPlot H M) (w.negWindow H M P Q T) (w.posWindow H D M)
  exact ⟨K,U,hK,m,n.symm ▸ D.cylinder round,e,he⟩

end JointTopology.Bands.Crosscap

namespace JointTopology.Bands
universe u

/-- A twisted local piece capped to the projective plane adds a crosscap
on precisely the marked disk, also for a disconnected starting surface. -/
theorem crosscapJoin : crosscapJoinType.{u} := Crosscap.finish Crosscap.insertCylinder

end JointTopology.Bands
