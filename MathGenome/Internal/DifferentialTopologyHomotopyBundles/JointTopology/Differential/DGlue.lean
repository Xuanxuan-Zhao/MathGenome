import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DGlue
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.Boundary
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.InteriorInverse
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Models
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
namespace JointTopology.DGlue
open GlueData HandleData Topology Set TopologicalSpace
universe u

section
variable {X Y A : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A]
  [CompactSpace X] [CompactSpace Y] [CompactSpace A] [T2Space X] [T2Space Y]
  (f : A → X) (g : A → Y)

private def rel : X ⊕ Y → X ⊕ Y → Prop
  | .inl x, .inl y => x = y
  | .inr x, .inr y => x = y
  | .inl x, .inr y => ∃ a, f a = x ∧ g a = y
  | .inr y, .inl x => ∃ a, f a = x ∧ g a = y

private def join (hf : Function.Injective f) (hg : Function.Injective g) : Setoid (X ⊕ Y) where
  r := rel f g
  iseqv := by
    constructor
    · rintro (x|y) <;> rfl
    · rintro (x|y) (z|w) h <;> simp only [rel] at * <;> first | exact h | exact h.symm
    · rintro (x|x) (y|y) (z|z) h k <;> simp only [rel] at *
      all_goals try subst_vars; first | assumption | rfl
      · obtain ⟨a,rfl,rfl⟩ := h
        obtain ⟨b,rfl,e⟩ := k
        rw [hg e]
      · obtain ⟨a,rfl,rfl⟩ := h
        obtain ⟨b,e,rfl⟩ := k
        rw [hf e]

omit [CompactSpace X] [CompactSpace Y] in
private lemma closedRel (cf : Continuous f) (cg : Continuous g) :
    IsClosed {p : (X ⊕ Y) × (X ⊕ Y) | rel f g p.1 p.2} := by
  let l : A → X ⊕ Y := Sum.inl ∘ f
  let r : A → X ⊕ Y := Sum.inr ∘ g
  have cl : Continuous l := continuous_inl.comp cf
  have cr : Continuous r := continuous_inr.comp cg
  have e : {p : (X ⊕ Y) × (X ⊕ Y) | rel f g p.1 p.2} =
      diagonal _ ∪ range (fun a => (l a,r a)) ∪ range (fun a => (r a,l a)) := by
    ext ⟨x,y⟩
    cases x <;> cases y <;> simp [rel, diagonal, l, r, Prod.ext_iff, and_comm]
  rw [e]
  exact (isClosed_diagonal.union (isCompact_range (cl.prodMk cr)).isClosed).union
    (isCompact_range (cr.prodMk cl)).isClosed
end

private lemma separated {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] {q : X → Y} (hq : IsQuotientMap q)
    (hc : IsClosed {p : X × X | q p.1 = q p.2}) : T2Space Y := by
  have hp : IsProperMap q := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hq.continuous, ?_, ?_⟩
    · intro s hs
      rw [← hq.isCoinducing.isClosed_preimage]
      have e : q ⁻¹' (q '' s) =
          Prod.snd '' (Prod.fst ⁻¹' s ∩ {p : X × X | q p.1 = q p.2}) := by
        ext x
        simp [Set.mem_image]
      rw [e]
      exact ((hs.preimage continuous_fst).inter hc).isCompact.image continuous_snd |>.isClosed
    · intro y
      obtain ⟨x,rfl⟩ := hq.surjective y
      exact (hc.preimage (continuous_id.prodMk (continuous_const (y := x)))).isCompact
  apply t2_iff_isClosed_diagonal.mpr
  have e : diagonal Y = Prod.map q q '' {p : X × X | q p.1 = q p.2} := by
    ext ⟨x,y⟩
    constructor
    · rintro (h : x = y)
      obtain ⟨a,rfl⟩ := hq.surjective x
      exact ⟨(a,a), rfl, Prod.ext rfl h⟩
    · rintro ⟨⟨a,b⟩,h,he⟩
      rw [← he]
      exact h
  rw [e]
  exact (hp.prodMap hp).isClosedMap _ hc

variable {n : ℕ} (D : Input.{u} n)
private abbrev L := D.A.X × Ico (0 : ℝ) D.L.width
private abbrev R := D.B.X × Ico (0 : ℝ) D.R.width

private def back : D.B.X → D.A.X := D.diffeo.2.choose
private lemma invL : Function.LeftInverse (back D) D.h := D.diffeo.2.choose_spec.2.1
private lemma invR : Function.RightInverse (back D) D.h := D.diffeo.2.choose_spec.2.2
private lemma ch : Continuous D.h := continuous_iff_continuousAt.mpr fun x => (D.diffeo.1 x).1
private lemma cb : Continuous (back D) :=
  continuous_iff_continuousAt.mpr fun x => (D.diffeo.2.choose_spec.1 x).1

private def l : L D → Strip D := fun p =>
  (p.1, ⟨-p.2.val, neg_lt_neg p.2.property.2, (neg_nonpos.mpr p.2.property.1).trans_lt D.R.pos⟩)
private def r : R D → Strip D := fun p =>
  (back D p.1, ⟨p.2.val, (neg_lt_zero.mpr D.L.pos).trans_le p.2.property.1, p.2.property.2⟩)

private lemma cl : Continuous (l D) :=
  continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).neg.subtype_mk _)
private lemma cr : Continuous (r D) :=
  ((cb D).comp continuous_fst).prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

private def zL (a : D.A.X) : L D := (a, ⟨0,le_rfl,D.L.pos⟩)
private def zR (a : D.A.X) : R D := (D.h a, ⟨0,le_rfl,D.R.pos⟩)

private lemma matchZero (a : D.A.X) : l D (zL D a) = r D (zR D a) :=
  Prod.ext ((invL D a).symm) (Subtype.ext (neg_zero))

private lemma baseL (a : D.A.X) : D.L.j (zL D a) = D.F.map a := D.L.base a
private lemma baseR (a : D.A.X) : D.R.j (zR D a) = D.G.map (D.h a) := D.R.base _

variable {D} {Y : Type u} [TopologicalSpace Y]
private structure Maps (D : Input.{u} n) (Y : Type u) [TopologicalSpace Y] where
  i : D.M.X → Y
  j : D.N.X → Y
  left : IsEmbedding i
  right : IsEmbedding j
  meet : ∀ x y, i x = j y ↔ ∃ a, D.F.map a = x ∧ D.G.map (D.h a) = y
  quot : IsQuotientMap (Sum.elim i j)

variable (P : Maps D Y)
private def negPart (z : Strip D) (hz : z.2.val ≤ 0) : L D :=
  (z.1, ⟨-z.2.val, neg_nonneg.mpr hz, by simpa using neg_lt_neg z.2.property.1⟩)
private def posPart (z : Strip D) (hz : 0 ≤ z.2.val) : R D :=
  (D.h z.1, ⟨z.2.val, hz, z.2.property.2⟩)

private def seam (z : Strip D) : Y :=
  if h : z.2.val ≤ 0 then P.i (D.L.j (negPart z h))
  else P.j (D.R.j (posPart z (le_of_not_ge h)))

private lemma minus (z : Strip D) (hz : z.2.val ≤ 0) :
    seam P z = P.i (D.L.j (negPart z hz)) := dite_eq_left hz

private lemma plus (z : Strip D) (hz : 0 ≤ z.2.val) :
    seam P z = P.j (D.R.j (posPart z hz)) := by
  unfold seam
  split
  next h =>
    apply (P.meet _ _).mpr
    refine ⟨z.1, ?_, ?_⟩
    · rw [← baseL]
      exact congrArg D.L.j (Prod.ext rfl (Subtype.ext (by simp [zL, negPart, le_antisymm h hz])))
    · rw [← baseR]
      exact congrArg D.R.j (Prod.ext rfl (Subtype.ext (le_antisymm hz h)))
  next => rfl

private lemma seamL (p : L D) : seam P (l D p) = P.i (D.L.j p) := by
  rw [minus P _ (neg_nonpos.mpr p.2.property.1)]
  exact congrArg (P.i ∘ D.L.j) (Prod.ext rfl (Subtype.ext (neg_neg _)))

private lemma seamR (p : R D) : seam P (r D p) = P.j (D.R.j p) := by
  rw [plus P _ p.2.property.1]
  exact congrArg (P.j ∘ D.R.j) (Prod.ext (invR D _) (Subtype.ext rfl))

private lemma cover (z : Strip D) : (∃ p, l D p = z) ∨ (∃ p, r D p = z) := by
  rcases le_total z.2.val 0 with h|h
  · exact .inl ⟨negPart z h, Prod.ext rfl (Subtype.ext (neg_neg _))⟩
  · exact .inr ⟨posPart z h, Prod.ext (invL D _) (Subtype.ext rfl)⟩

private lemma seamCont : Continuous (seam P) := by
  let s := {z : Strip D | z.2.val ≤ 0}
  let t := {z : Strip D | 0 ≤ z.2.val}
  have c : Continuous (fun z : Strip D => z.2.val) := continuous_subtype_val.comp continuous_snd
  have hs : ContinuousOn (seam P) s := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : s.domRestrict (seam P) = (P.i ∘ D.L.j) ∘ fun x : s => negPart x.val x.property :=
      funext fun x => minus P _ _
    rw [e]
    exact (P.left.continuous.comp D.L.product.1.continuous).comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((c.comp continuous_subtype_val).neg.subtype_mk _))
  have ht : ContinuousOn (seam P) t := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : t.domRestrict (seam P) = (P.j ∘ D.R.j) ∘ fun x : t => posPart x.val x.property :=
      funext fun x => plus P _ _
    rw [e]
    exact (P.right.continuous.comp D.R.product.1.continuous).comp
      (((ch D).comp (continuous_fst.comp continuous_subtype_val)).prodMk
        ((c.comp continuous_subtype_val).subtype_mk _))
  have u : s ∪ t = univ := eq_univ_of_forall fun z => le_total z.2.val 0
  exact continuousOn_univ.mp (u ▸ hs.union_of_isClosed ht (isClosed_le c continuous_const)
    (isClosed_le continuous_const c) : ContinuousOn (seam P) univ)

private lemma liftL {z : Strip D} {x : D.M.X} (e : seam P z = P.i x) :
    ∃ p, l D p = z ∧ D.L.j p = x := by
  rcases cover z with ⟨p,rfl⟩|⟨p,rfl⟩
  · rw [seamL] at e
    exact ⟨p,rfl,P.left.injective e⟩
  rw [seamR] at e
  obtain ⟨a,rfl,h⟩ := (P.meet _ _).mp e.symm
  have hp := D.R.product.1.injective ((baseR D a).trans h)
  exact ⟨zL D a, (matchZero D a).trans (congrArg _ hp), baseL D a⟩

private lemma liftR {z : Strip D} {y : D.N.X} (e : seam P z = P.j y) :
    ∃ p, r D p = z ∧ D.R.j p = y := by
  rcases cover z with ⟨p,rfl⟩|⟨p,rfl⟩
  · rw [seamL] at e
    obtain ⟨a,h,rfl⟩ := (P.meet _ _).mp e
    have hp := D.L.product.1.injective ((baseL D a).trans h)
    exact ⟨zR D a, (matchZero D a).symm.trans (congrArg _ hp), baseR D a⟩
  rw [seamR] at e
  exact ⟨p,rfl,P.right.injective e⟩

private lemma patch : IsOpenEmbedding (seam P) := by
  refine .of_continuous_injective_isOpenMap (seamCont P) ?_ ?_
  · intro x y h
    rcases cover y with ⟨p,rfl⟩|⟨p,rfl⟩
    · obtain ⟨q,rfl,e⟩ := liftL P (h.trans (seamL P p))
      exact congrArg _ (D.L.product.1.injective e)
    · obtain ⟨q,rfl,e⟩ := liftR P (h.trans (seamR P p))
      exact congrArg _ (D.R.product.1.injective e)
  intro s hs
  rw [← P.quot.isCoinducing.isOpen_preimage, isOpen_sum_iff]
  change IsOpen (P.i ⁻¹' (seam P '' s)) ∧ IsOpen (P.j ⁻¹' (seam P '' s))
  have hl : P.i ⁻¹' (seam P '' s) = D.L.j '' (l D ⁻¹' s) := by
    ext x
    constructor
    · rintro ⟨z,hz,e⟩
      obtain ⟨p,rfl,rfl⟩ := liftL P e
      exact ⟨p,hz,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨_,hp,seamL P p⟩
  have hr : P.j ⁻¹' (seam P '' s) = D.R.j '' (r D ⁻¹' s) := by
    ext x
    constructor
    · rintro ⟨z,hz,e⟩
      obtain ⟨p,rfl,rfl⟩ := liftR P e
      exact ⟨p,hz,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨_,hp,seamR P p⟩
  rw [hl,hr]
  exact ⟨D.L.product.1.isOpenMap _ (hs.preimage (cl D)),
    D.R.product.1.isOpenMap _ (hs.preimage (cr D))⟩

private lemma embL (D : Input.{u} n) : IsEmbedding D.F.map := by
  have e : D.F.map = D.L.j ∘ zL D := funext fun a => (baseL D a).symm
  rw [e]
  exact D.L.product.1.toIsEmbedding.comp
    (.of_comp (continuous_id.prodMk continuous_const) continuous_fst .id)

private lemma embR (D : Input.{u} n) : IsEmbedding (D.G.map ∘ D.h) := by
  have e : D.G.map ∘ D.h = D.R.j ∘ zR D := funext fun a => (baseR D a).symm
  rw [e]
  have := D.A.closed.1
  have := D.B.smooth.topologicalManifold.hausdorff
  exact D.R.product.1.toIsEmbedding.comp
    ((ch D).prodMk continuous_const |>.isClosedEmbedding
      (fun _ _ h => (invL D).injective (congrArg Prod.fst h))).toIsEmbedding

include P in
private lemma countable : SecondCountableTopology Y := by
  let := D.A.closed.1
  let := D.M.smooth.topologicalManifold.hausdorff
  let := D.N.smooth.topologicalManifold.hausdorff
  let := D.M.smooth.topologicalManifold.secondCountable
  let := D.N.smooth.topologicalManifold.secondCountable
  let := D.A.smooth.topologicalManifold.secondCountable
  let U := (range D.F.map)ᶜ
  let V := (range (D.G.map ∘ D.h))ᶜ
  have hu : IsOpen U := (isCompact_range (embL D).continuous).isClosed.isOpen_compl
  have hv : IsOpen V := (isCompact_range (embR D).continuous).isClosed.isOpen_compl
  let a : U → Y := P.i ∘ Subtype.val
  let b : V → Y := P.j ∘ Subtype.val
  have ha : IsOpenMap a := by
    intro s hs
    rw [← P.quot.isCoinducing.isOpen_preimage, isOpen_sum_iff]
    change IsOpen (P.i ⁻¹' (a '' s)) ∧ IsOpen (P.j ⁻¹' (a '' s))
    constructor
    · unfold a
      rw [image_comp, preimage_image_eq _ P.left.injective]
      exact hu.isOpenMap_subtype_val _ hs
    · convert isOpen_empty using 1
      exact eq_empty_of_forall_notMem fun y ⟨x,_,e⟩ => by
        obtain ⟨t,h,_⟩ := (P.meet _ _).mp e
        exact x.property ⟨t,h⟩
  have hb : IsOpenMap b := by
    intro s hs
    rw [← P.quot.isCoinducing.isOpen_preimage, isOpen_sum_iff]
    change IsOpen (P.i ⁻¹' (b '' s)) ∧ IsOpen (P.j ⁻¹' (b '' s))
    constructor
    · convert isOpen_empty using 1
      exact eq_empty_of_forall_notMem fun x ⟨y,_,e⟩ => by
        obtain ⟨t,_,h⟩ := (P.meet _ _).mp e.symm
        exact y.property ⟨t,h⟩
    · unfold b
      rw [image_comp, preimage_image_eq _ P.right.injective]
      exact hv.isOpenMap_subtype_val _ hs
  have c : Continuous a := P.left.continuous.comp continuous_subtype_val
  have d : Continuous b := P.right.continuous.comp continuous_subtype_val
  have sur : Function.Surjective (Sum.elim (Sum.elim a b) (seam P)) := by
    intro y
    obtain ⟨x,rfl⟩ := P.quot.surjective y
    cases x with
    | inl x =>
      by_cases h : x ∈ U
      · exact ⟨.inl (.inl ⟨x,h⟩),rfl⟩
      obtain ⟨t,rfl⟩ := not_not.mp h
      exact ⟨.inr (l D (zL D t)), (seamL P _).trans (congrArg P.i (baseL D t))⟩
    | inr x =>
      by_cases h : x ∈ V
      · exact ⟨.inl (.inr ⟨x,h⟩),rfl⟩
      obtain ⟨t,rfl⟩ := not_not.mp h
      exact ⟨.inr (r D (zR D t)), (seamR P _).trans (congrArg P.j (baseR D t))⟩
  exact (IsOpenQuotientMap.mk sur ((c.sumElim d).sumElim (seamCont P))
    ((ha.sumElim hb).sumElim (patch P).isOpenMap)).secondCountableTopology

theorem topology : topologyType.{u} := by
  intro n D
  have := D.cm
  have := D.cn
  have := D.A.closed.1
  have := D.M.smooth.topologicalManifold.hausdorff
  have := D.N.smooth.topologicalManifold.hausdorff
  let s := join D.F.map (D.G.map ∘ D.h) (embL D).injective (embR D).injective
  let q := Quotient.mk s
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hc : IsClosed {p : (D.M.X ⊕ D.N.X) × (D.M.X ⊕ D.N.X) | q p.1 = q p.2} := by
    convert closedRel _ _ (embL D).continuous (embR D).continuous using 1
    ext p
    exact Quotient.eq
  have sep := separated hq hc
  let i := q ∘ Sum.inl
  let j := q ∘ Sum.inr
  have hi : IsEmbedding i := (hq.continuous.comp continuous_inl |>.isClosedEmbedding
    (fun _ _ e => Quotient.exact e)).toIsEmbedding
  have hj : IsEmbedding j := (hq.continuous.comp continuous_inr |>.isClosedEmbedding
    (fun _ _ e => Quotient.exact e)).toIsEmbedding
  have e : Sum.elim i j = q := by funext x; cases x <;> rfl
  let P : Maps D (Quotient s) := ⟨i,j,hi,hj,fun _ _ => Quotient.eq, e.symm ▸ hq⟩
  exact ⟨⟨Quotient s, inferInstance, sep, countable P,
    i,j,hi,hj,P.meet,P.quot,seam P,patch P,minus P,plus P⟩⟩

open SmoothManifolds OrientationData
section Zero
variable {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
  {a b : ModelKind}

private lemma discreteZero (S : Manifold 0 a X) : DiscreteTopology X := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  obtain ⟨c,_,hx⟩ := S.smoothStructure.property.1.1 x
  have e : c.source = {x} := by
    ext y
    exact ⟨fun hy => c.injOn hy hx (Subsingleton.elim _ _), fun h => (mem_singleton_iff.mp h).symm ▸ hx⟩
  rw [← e]
  exact c.open_source

private def pointChart [DiscreteTopology X] (x : X) : ModelData.ModelChart 0 .euclidean X where
  source := {x}
  target := univ
  toFun := fun _ => ⟨0,mem_univ _⟩
  invFun := fun _ => x
  map_source' := fun _ _ => mem_univ _
  map_target' := fun _ _ => rfl
  left_inv' := fun _ h => (mem_singleton_iff.mp h).symm
  right_inv' := fun _ _ => Subsingleton.elim _ _
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const
  open_source := isOpen_discrete _
  open_target := isOpen_univ

private def discreteManifold (X : Type u) [TopologicalSpace X] [DiscreteTopology X]
    [SecondCountableTopology X] : Manifold 0 .euclidean X := by
  have cov : AtlasData.IsAtlas (univ : Set (ModelData.ModelChart 0 .euclidean X)) :=
    fun x => ⟨pointChart x,mem_univ _,rfl⟩
  refine ⟨⟨inferInstance,inferInstance,univ,cov⟩, univ, ⟨cov,?_⟩, fun B _ h => eq_univ_of_univ_subset h⟩
  intro c _ d _
  constructor <;> intro x hx <;>
    exact ⟨univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,fun _ _ _ => Subsingleton.elim _ _⟩

private lemma plotsZero (S : Manifold 0 a X) {d : ℕ} (s : Set (ModelData.Euclidean d))
    (f : s → X) (x : s) : charts S s f x ↔ ContinuousAt f x := by
  refine ⟨And.left, fun h => ⟨h,fun c _ _ => ?_⟩⟩
  exact ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,Filter.Eventually.of_forall fun _ => Subsingleton.elim _ _⟩

private lemma prodZero (S : Manifold 0 a X) (T : Manifold 0 b Z) {f : X → Z}
    (hf : IsOpenEmbedding f) : openProduct (charts S) (charts T) f := by
  refine ⟨hf,fun _ _ s g x _ => ?_⟩
  change charts S s g x ↔ charts T s (f ∘ g) x
  rw [plotsZero, plotsZero, hf.toIsEmbedding.toIsInducing.continuousAt_iff]

private lemma tangentZero (S : Manifold 0 a X) (x : X) : Subsingleton (TangentSpace S x) := by
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
  exact (coordinateDerivationEquiv S x c hc hx).injective.subsingleton

private def zeroEquiv (S : Manifold 0 a X) (T : Manifold 0 b Z) (x : X) (z : Z) :
    TangentSpace S x ≃ₗ[ℝ] TangentSpace T z := by
  letI := tangentZero S x
  letI := tangentZero T z
  exact LinearEquiv.ofSubsingleton _ _

private lemma diffZero (S : Manifold 0 a X) (T : Manifold 0 b Z) (f : X → Z) (x : X) :
    DifferentialData.IsDifferential S T f x (zeroEquiv S T x (f x)).toLinearMap := by
  intro v h k _ _ _
  rw [(tangentZero S x).elim v 0, map_zero]
  rfl

theorem zero : zeroType.{u} := by
  intro M N cm cn
  have := discreteZero M.smooth
  have := discreteZero N.smooth
  have := M.smooth.topologicalManifold.secondCountable
  have := N.smooth.topologicalManifold.secondCountable
  let S := discreteManifold (M.X ⊕ N.X)
  refine ⟨inferInstance,S,?_,prodZero _ _ ?_,prodZero _ _ ?_,?_⟩
  · exact eq_empty_of_forall_notMem fun _ ⟨_,_,_,h⟩ => h
  · exact .of_continuous_injective_isOpenMap continuous_inl Sum.inl_injective
      (fun _ _ => isOpen_discrete _)
  · exact .of_continuous_injective_isOpenMap continuous_inr Sum.inr_injective
      (fun _ _ => isOpen_discrete _)
  intro o p
  let q : RayField S := fun
    | .inl x => Module.Ray.map (OrientationProductData.determinantMap 0
        (zeroEquiv M.smooth S x (.inl x))) (o.val x)
    | .inr y => Module.Ray.map (OrientationProductData.determinantMap 0
        (zeroEquiv N.smooth S y (.inr y))) (p.val y)
  exact ⟨⟨q,fun _ _ _ _ => isOpen_discrete _⟩,
    fun x => ⟨_,diffZero M.smooth S Sum.inl x,rfl⟩,
    fun y => ⟨_,diffZero N.smooth S Sum.inr y,rfl⟩⟩

end Zero

section Plot
open Filter
variable {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
  {m k d : ℕ} {a b : ModelKind} {s : Set (ModelData.Euclidean d)}
  {S : Manifold m a X} {T : Manifold k b Z}

lemma smoothPlots {f : X → Z} (hf : IsSmooth S T f) {g : s → X} {x : s}
    (hg : charts S s g x) : charts T s (f ∘ g) x := by
  refine ⟨(hf (g x)).1.comp hg.1, ?_⟩
  intro c hc hcx
  obtain ⟨e,he,hex⟩ := S.smoothStructure.property.1.1 (g x)
  obtain ⟨V,hV,hv,G,hG,eg⟩ := hg.2 e he hex
  obtain ⟨U,hU,hx,F,hF,ef⟩ := (hf (g x)).2 e he c hc hex hcx
  have hu : G x.val ∈ U := by rw [show G x.val = (e (g x)).val from eg.eq_of_nhds]; exact hx
  refine ⟨V ∩ G ⁻¹' U,hG.continuousOn.isOpen_inter_preimage hV hU,⟨hv,hu⟩,
    F ∘ G,hF.comp (hG.mono inter_subset_left) (fun _ ht => ht.2),?_⟩
  filter_upwards [eg, hg.1.eventually ef] with y hy h
  exact (congrArg F hy).trans h

lemma diffeoPlots {f : X → Z} (hf : IsDiffeomorphism S T f) (g : s → X) (x : s) :
    charts S s g x ↔ charts T s (f ∘ g) x := by
  refine ⟨smoothPlots hf.1, fun h => ?_⟩
  obtain ⟨i,hi,hl,_⟩ := hf.2
  have e : i ∘ f ∘ g = g := funext fun y => hl (g y)
  exact e ▸ smoothPlots hi h

private lemma negPlot {E : Type} (i : E → ℝ) (g : s → E) (x : s) :
    ambient i s g x ↔ ambient (fun z => -i z) s g x := by
  constructor
  · rintro ⟨U,hU,hu,F,hF,h⟩
    exact ⟨U,hU,hu,-F,hF.neg,h.mono fun y hy => congrArg Neg.neg hy⟩
  · rintro ⟨U,hU,hu,F,hF,h⟩
    refine ⟨U,hU,hu,-F,hF.neg,h.mono fun y hy => ?_⟩
    exact (congrArg Neg.neg hy).trans (neg_neg _)

def stripPlots (D : Input.{u} n) : Plots (Strip D) :=
  pair (charts D.A.smooth) (ambient Subtype.val)

lemma leftOverlap (D : Input.{u} n) (g : s → L D) (x : s) :
    charts D.M.smooth s (D.L.j ∘ g) x ↔ stripPlots D s (l D ∘ g) x := by
  refine (D.L.product.2 _ d s g x rfl).symm.trans ?_
  exact and_congr_right fun _ => negPlot Subtype.val (Prod.snd ∘ g) x

lemma rightOverlap (D : Input.{u} n) (g : s → R D) (x : s) :
    charts D.N.smooth s (D.R.j ∘ g) x ↔ stripPlots D s (r D ∘ g) x := by
  have hb : IsDiffeomorphism D.B.smooth D.A.smooth (back D) :=
    ⟨D.diffeo.2.choose_spec.1,D.h,D.diffeo.1,invR D,invL D⟩
  refine (D.R.product.2 _ d s g x rfl).symm.trans ?_
  exact and_congr_left fun _ => diffeoPlots hb (Prod.fst ∘ g) x
end Plot

section Atlas
open Filter InteriorInverse
variable {X : Type u} [TopologicalSpace X] {m : ℕ} {a : ModelKind}
  {A : Set (ModelData.ModelChart m a X)}
  {c d : ModelData.ModelChart m a X} {x : X}

/-- Plot test for a chart on its open source. -/
def Tests (P : Plots X) (c : ModelData.ModelChart m a X) : Prop :=
  ∀ {k : ℕ} (s : Set (ModelData.Euclidean k)) (f : s → X) (z : s), f z ∈ c.source →
    (P s f z ↔ ContinuousAt f z ∧ ambient (fun y => (c y).val) s f z)

lemma testChart (S : Manifold m a X) (hc : c ∈ S.smoothStructure.val) :
    Tests (charts S) c := by
  intro k s f z hz
  refine ⟨fun h => ⟨h.1,h.2 c hc hz⟩, ?_⟩
  rintro ⟨h,V,hV,hv,g,hg,eg⟩
  refine ⟨h,fun e he hzf => ?_⟩
  obtain ⟨U,hU,hm,F,hF,ef⟩ :=
    chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 c hc e he) hz hzf
  have hu : g z.val ∈ U := by rw [show g z.val = (c (f z)).val from eg.eq_of_nhds]; exact hm
  refine ⟨V ∩ g ⁻¹' U,hg.continuousOn.isOpen_inter_preimage hV hU,⟨hv,hu⟩,
    F ∘ g,hF.comp (hg.mono inter_subset_left) (fun _ ht => ht.2),?_⟩
  filter_upwards [eg,h.eventually ef] with y hy hy'
  exact (congrArg F hy).trans hy'

lemma transitionInterior {P : Plots X} (hc : Tests P c) (hd : Tests P d)
    (hx : x ∈ c.source) (hy : x ∈ d.source)
    (hi : (c x).val ∈ interior (ModelData.modelSet m a)) :
    MapData.ChartContDiffAt (⊤ : ℕ∞) c d id x := by
  let e := ambientChart c
  have hxe : x ∈ e.source := ⟨hx,hi⟩
  let U := e.target ∩ e.symm ⁻¹' d.source
  have ho : IsOpen U := (e.symm.trans d).open_source
  have hu : e x ∈ U := ⟨e.map_source hxe,by rw [mem_preimage, e.left_inv hxe]; exact hy⟩
  let F := fun y => (d (e.symm y)).val
  refine ⟨U,ho,hu,F,?_,?_⟩
  · intro y h
    have he : y ∈ e.target := h.1
    have hcy : e.symm y ∈ c.source := (e.map_target he).1
    have hdy : e.symm y ∈ d.source := h.2
    let s : Set (ModelData.Euclidean m) := univ
    let z : s := ⟨y,mem_univ _⟩
    let f : s → X := e.symm ∘ Subtype.val
    have hf : ContinuousAt f z := (e.symm.continuousAt he).comp continuousAt_subtype_val
    have ha : ambient (fun t => (c t).val) s f z := by
      refine ⟨univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,?_⟩
      filter_upwards [continuousAt_subtype_val (x := z) |>.eventually
        (e.open_target.eventually_mem he)] with w hw
      exact (e.right_inv hw).symm
    obtain ⟨V,hV,hv,G,hG,hg⟩ := ((hd s f z hdy).mp ((hc s f z hcy).mpr ⟨hf,ha⟩)).2
    have eq : F =ᶠ[𝓝 y] G := by
      have ht : Tendsto (fun y => (⟨y,mem_univ _⟩ : s)) (𝓝 y) (𝓝 z) :=
        (continuous_id.subtype_mk _).continuousAt
      exact (ht.eventually hg).mono fun w hw => hw.symm
    exact ((hG.contDiffAt (hV.mem_nhds hv)).congr_of_eventuallyEq eq).contDiffWithinAt
  · filter_upwards [e.open_source.eventually_mem hxe] with y hy'
    exact congrArg (fun z => (d z).val) (e.left_inv hy')

/-- Only the transitions on the marked boundary need separate extension
proofs. On its complement the plot test yields smoothness on open sets. -/
theorem assemble [T2Space X] [SecondCountableTopology X]
    (P : Plots X) (B : Set X) (cov : AtlasData.IsAtlas A)
    (tests : ∀ c ∈ A, Tests P c)
    (marks : ∀ c ∈ A, ∀ x ∈ c.source, x ∈ B ↔ (c x).val ∈ BoundaryData.modelFace m a)
    (atBoundary : ∀ c ∈ A, ∀ d ∈ A, ∀ x ∈ B, x ∈ c.source → x ∈ d.source →
      MapData.ChartContDiffAt (⊤ : ℕ∞) c d id x) :
    ∃ S : Manifold m a X, A ⊆ S.smoothStructure.val ∧ boundary S = B ∧
      ∀ {k : ℕ} (s : Set (ModelData.Euclidean k)) (f : s → X) (z : s),
        charts S s f z ↔ P s f z := by
  have tr : ∀ c ∈ A, ∀ d ∈ A, ∀ x ∈ c.source, x ∈ d.source →
      MapData.ChartContDiffAt (⊤ : ℕ∞) c d id x := by
    intro c hc d hd x hx hy
    by_cases h : x ∈ B
    · exact atBoundary c hc d hd x h hx hy
    apply transitionInterior (tests c hc) (tests d hd) hx hy
    exact not_not.mp (mt (mem_modelFace_iff_not_mem_interior (c x)).mpr
      (mt (marks c hc x hx).mpr h))
  have atlas : AtlasData.IsContDiffAtlas (⊤ : ℕ∞) A :=
    ⟨cov,fun c hc d hd => contDiffCompatible_of_germs (tr c hc d hd) (tr d hd c hc)⟩
  let S : Manifold m a X :=
    ⟨⟨inferInstance,inferInstance,A,cov⟩,_,maximalExtension_isMaximal atlas⟩
  have sub : A ⊆ S.smoothStructure.val := subset_maximalExtension atlas
  refine ⟨S,sub,?_,?_⟩
  · ext x
    obtain ⟨c,hc,hx⟩ := cov x
    exact (intrinsicBoundary_iff_chart S c (sub hc) x hx).trans (marks c hc x hx).symm
  · intro k s f z
    obtain ⟨c,hc,hx⟩ := cov (f z)
    exact (testChart S (sub hc) s f z hx).trans (tests c hc s f z hx).symm

end Atlas

section Descent
open Filter
variable {k : ℕ} {s : Set (ModelData.Euclidean k)} {z : s}
  {X : Type u} [TopologicalSpace X] {a : ModelKind} {m : ℕ}

lemma chartsCongr (S : Manifold m a X) {f g : s → X} (e : f =ᶠ[𝓝 z] g) :
    charts S s f z ↔ charts S s g z := by
  have step : ∀ {f g : s → X}, f =ᶠ[𝓝 z] g → charts S s f z → charts S s g z := by
    intro p q h hp
    refine ⟨hp.1.congr h,fun c hc hx => ?_⟩
    obtain ⟨V,hV,hv,G,hG,eg⟩ := hp.2 c hc (h.eq_of_nhds.symm ▸ hx)
    exact ⟨V,hV,hv,G,hG,eg.trans (h.fun_comp (fun y => (c y).val))⟩
  exact ⟨step e,step e.symm⟩

lemma stripCongr {f g : s → Strip D} (e : f =ᶠ[𝓝 z] g) :
    stripPlots D s f z ↔ stripPlots D s g z := by
  refine and_congr (chartsCongr D.A.smooth (e.fun_comp Prod.fst)) ?_
  have h := e.fun_comp (fun y => y.2.val)
  exact ⟨fun ⟨U,hU,hu,F,hF,he⟩ => ⟨U,hU,hu,F,hF,he.trans h⟩,fun ⟨U,hU,hu,F,hF,he⟩ => ⟨U,hU,hu,F,hF,he.trans h.symm⟩⟩

lemma stripContinuous {g : s → Strip D} (h : stripPlots D s g z) : ContinuousAt g z := by
  obtain ⟨U,hU,hu,F,hF,he⟩ := h.2
  refine h.1.1.prodMk_nhds ?_
  exact IsInducing.subtypeVal.continuousAt_iff.mpr
    (((hF.contDiffAt (hU.mem_nhds hu)).continuousAt.comp continuousAt_subtype_val).congr he)

private lemma localLift {i : X → Y} (hi : IsOpenEmbedding i)
    {f : s → Y} (hf : ContinuousAt f z) (hx : f z ∈ range i) :
    ∃ g : s → X, i ∘ g =ᶠ[𝓝 z] f := by
  obtain ⟨x,hx⟩ := hx
  let : Nonempty X := ⟨x⟩
  refine ⟨(hi.toOpenPartialHomeomorph i).symm ∘ f, ?_⟩
  filter_upwards [hf.eventually (hi.isOpen_range.eventually_mem ⟨x,hx⟩)] with y hy
  exact hi.toOpenPartialHomeomorph_right_inv i hy

variable (Q : Space D)
private def toMaps : Maps D Q.Y := ⟨Q.i,Q.j,Q.left,Q.right,Q.meet,Q.quotient⟩
private lemma same : seam (toMaps Q) = Q.seam := by
  funext x
  rcases le_total x.2.val 0 with h|h
  · exact (minus _ x h).trans (Q.minus x h).symm
  · exact (plus _ x h).trans (Q.plus x h).symm

def gluedPlots : Plots Q.Y := fun s f z =>
  (∃ g : s → Strip D, stripPlots D s g z ∧ Q.seam ∘ g =ᶠ[𝓝 z] f) ∨
  (f z ∉ range Q.seam ∧
    ((∃ g : s → D.M.X, charts D.M.smooth s g z ∧ Q.i ∘ g =ᶠ[𝓝 z] f) ∨
     (∃ g : s → D.N.X, charts D.N.smooth s g z ∧ Q.j ∘ g =ᶠ[𝓝 z] f)))

lemma gluedContinuous {f : s → Q.Y} (h : gluedPlots Q s f z) : ContinuousAt f z := by
  rcases h with ⟨g,hg,e⟩|⟨_,⟨g,hg,e⟩|⟨g,hg,e⟩⟩
  · exact (Q.patch.continuous.continuousAt.comp (stripContinuous hg)).congr e
  · exact (Q.left.continuous.continuousAt.comp hg.1).congr e
  · exact (Q.right.continuous.continuousAt.comp hg.1).congr e

lemma gluedStrip (g : s → Strip D) (z : s) :
    gluedPlots Q s (Q.seam ∘ g) z ↔ stripPlots D s g z := by
  refine ⟨?_,fun h => .inl ⟨g,h,.rfl⟩⟩
  rintro (⟨p,hp,e⟩|⟨h,_⟩)
  · exact (stripCongr (e.mono fun _ h => Q.patch.injective h)).mp hp
  · exact (h ⟨_,rfl⟩).elim

lemma gluedLeft (g : s → D.M.X) (z : s) :
    gluedPlots Q s (Q.i ∘ g) z ↔ charts D.M.smooth s g z := by
  by_cases h : Q.i (g z) ∈ range Q.seam
  · have hm : g z ∈ range D.L.j := by
      obtain ⟨p,hp⟩ := h
      obtain ⟨q,_,hq⟩ := liftL (toMaps Q) ((congrFun (same Q) p).trans hp)
      exact ⟨q,hq⟩
    have hl (p : s → L D) : Q.seam ∘ l D ∘ p = Q.i ∘ D.L.j ∘ p :=
      funext fun y => (congrFun (same Q) _).symm.trans (seamL (toMaps Q) _)
    constructor
    · intro hg
      obtain ⟨p,ep⟩ := localLift D.L.product.1
        (Q.left.toIsInducing.continuousAt_iff.mpr (gluedContinuous Q hg)) hm
      rcases hg with ⟨q,hq,eq⟩|⟨hn,_⟩
      · have e : q =ᶠ[𝓝 z] l D ∘ p := by
          have t := eq.trans (ep.fun_comp Q.i).symm
          exact t.mono fun y hy => Q.patch.injective (hy.trans (congrFun (hl p) y).symm)
        exact (chartsCongr _ ep).mp ((leftOverlap D p z).mpr ((stripCongr e).mp hq))
      · exact (hn h).elim
    · intro hg
      obtain ⟨p,ep⟩ := localLift D.L.product.1 hg.1 hm
      exact .inl ⟨l D ∘ p,(leftOverlap D p z).mp ((chartsCongr _ ep).mpr hg),
        (hl p) ▸ ep.fun_comp Q.i⟩
  constructor
  · rintro (⟨p,_,e⟩|⟨_,⟨p,hp,e⟩|⟨p,_,e⟩⟩)
    · exact (h ⟨_,e.eq_of_nhds⟩).elim
    · exact (chartsCongr _ (e.mono fun _ he => Q.left.injective he)).mp hp
    · obtain ⟨a,ha,_⟩ := (Q.meet _ _).mp e.eq_of_nhds.symm
      exact (h ⟨_, (congrFun (same Q) _).symm.trans ((seamL (toMaps Q) (zL D a)).trans
        (congrArg Q.i ((baseL D a).trans ha)))⟩).elim
  · exact fun hg => .inr ⟨h,.inl ⟨g,hg,.rfl⟩⟩

lemma gluedRight (g : s → D.N.X) (z : s) :
    gluedPlots Q s (Q.j ∘ g) z ↔ charts D.N.smooth s g z := by
  by_cases h : Q.j (g z) ∈ range Q.seam
  · have hm : g z ∈ range D.R.j := by
      obtain ⟨p,hp⟩ := h
      obtain ⟨q,_,hq⟩ := liftR (toMaps Q) ((congrFun (same Q) p).trans hp)
      exact ⟨q,hq⟩
    have hl (p : s → R D) : Q.seam ∘ r D ∘ p = Q.j ∘ D.R.j ∘ p :=
      funext fun y => (congrFun (same Q) _).symm.trans (seamR (toMaps Q) _)
    constructor
    · intro hg
      obtain ⟨p,ep⟩ := localLift D.R.product.1
        (Q.right.toIsInducing.continuousAt_iff.mpr (gluedContinuous Q hg)) hm
      rcases hg with ⟨q,hq,eq⟩|⟨hn,_⟩
      · have e : q =ᶠ[𝓝 z] r D ∘ p := by
          have t := eq.trans (ep.fun_comp Q.j).symm
          exact t.mono fun y hy => Q.patch.injective (hy.trans (congrFun (hl p) y).symm)
        exact (chartsCongr _ ep).mp ((rightOverlap D p z).mpr ((stripCongr e).mp hq))
      · exact (hn h).elim
    · intro hg
      obtain ⟨p,ep⟩ := localLift D.R.product.1 hg.1 hm
      exact .inl ⟨r D ∘ p,(rightOverlap D p z).mp ((chartsCongr _ ep).mpr hg),
        (hl p) ▸ ep.fun_comp Q.j⟩
  constructor
  · rintro (⟨p,_,e⟩|⟨_,⟨p,_,e⟩|⟨p,hp,e⟩⟩)
    · exact (h ⟨_,e.eq_of_nhds⟩).elim
    · obtain ⟨a,_,ha⟩ := (Q.meet _ _).mp e.eq_of_nhds
      exact (h ⟨_, (congrFun (same Q) _).symm.trans ((seamR (toMaps Q) (zR D a)).trans
        (congrArg Q.j ((baseR D a).trans ha)))⟩).elim
    · exact (chartsCongr _ (e.mono fun _ he => Q.right.injective he)).mp hp
  · exact fun hg => .inr ⟨h,.inr ⟨g,hg,.rfl⟩⟩

end Descent
section Transfer
open Filter
variable (Q : Space D) {X : Type u} [TopologicalSpace X]

lemma gluedCongr {k : ℕ} {s : Set (ModelData.Euclidean k)} {f g : s → Q.Y} {z : s}
    (e : f =ᶠ[𝓝 z] g) : gluedPlots Q s f z ↔ gluedPlots Q s g z := by
  have step : ∀ {f g : s → Q.Y}, f =ᶠ[𝓝 z] g → gluedPlots Q s f z → gluedPlots Q s g z := by
    intro p q h hp
    rcases hp with ⟨u,hu,t⟩|⟨hn,⟨u,hu,t⟩|⟨u,hu,t⟩⟩
    · exact .inl ⟨u,hu,t.trans h⟩
    · exact .inr ⟨h.eq_of_nhds ▸ hn,.inl ⟨u,hu,t.trans h⟩⟩
    · exact .inr ⟨h.eq_of_nhds ▸ hn,.inr ⟨u,hu,t.trans h⟩⟩
  exact ⟨step e,step e.symm⟩

lemma transfer {P : Plots X} {e : OpenPartialHomeomorph X Q.Y}
    {c : ModelData.ModelChart (n+1) .halfSpace X}
    (he : ∀ {k : ℕ} {s : Set (ModelData.Euclidean k)} (g : s → X) (z : s),
      gluedPlots Q s (e ∘ g) z ↔ P s g z)
    (hc : Tests P c) : Tests (gluedPlots Q) (e.symm.trans c) := by
  intro k s f z hz
  have hs : f z ∈ e.target := hz.1
  have hx : e.symm (f z) ∈ c.source := hz.2
  have iff (h : ContinuousAt f z) : gluedPlots Q s f z ↔ P s (e.symm ∘ f) z := by
    have eq : e ∘ e.symm ∘ f =ᶠ[𝓝 z] f :=
      (h.eventually (e.open_target.eventually_mem hs)).mono fun _ hy => e.right_inv hy
    exact (gluedCongr Q eq).symm.trans (he _ _)
  constructor
  · intro h
    have ht := gluedContinuous Q h
    exact ⟨ht,((hc s _ z hx).mp ((iff ht).mp h)).2⟩
  · rintro ⟨h,g⟩
    exact (iff h).mpr ((hc s _ z hx).mpr ⟨(e.symm.continuousAt hs).comp h,g⟩)

def unused := Q.i '' (boundary D.M.smooth \ range D.F.map) ∪
  Q.j '' (boundary D.N.smooth \ range D.G.map)

abbrev HalfChart (n : ℕ) (X : Type u) [TopologicalSpace X] :=
  ModelData.ModelChart (n+1) .halfSpace X

def Copies (S : Body.{u} (n+1)) (i : S.X → Q.Y) (x : S.X) (d : HalfChart n Q.Y) : Prop :=
  ∃ c ∈ S.smooth.smoothStructure.val, x ∈ c.source ∧
    (fun y => (d (i y)).val) =ᶠ[𝓝 x] fun y => (c y).val

def Good (d : HalfChart n Q.Y) : Prop :=
  Tests (gluedPlots Q) d ∧
  (∀ y ∈ d.source, y ∈ unused Q ↔ (d y).val ∈ BoundaryData.modelFace (n+1) .halfSpace) ∧
  (∀ x ∈ boundary D.M.smooth \ range D.F.map, Q.i x ∈ d.source → Copies Q D.M Q.i x d) ∧
  (∀ x ∈ boundary D.N.smooth \ range D.G.map, Q.j x ∈ d.source → Copies Q D.N Q.j x d)

lemma copiesTransition {S : Body.{u} (n+1)} {i : S.X → Q.Y} {x : S.X}
    {c d : HalfChart n Q.Y} (hc : Copies Q S i x c) (hd : Copies Q S i x d)
    (hi : Filter.map i (𝓝 x) = 𝓝 (i x)) :
    MapData.ChartContDiffAt (⊤ : ℕ∞) c d id (i x) := by
  obtain ⟨p,hp,hx,ep⟩ := hc
  obtain ⟨q,hq,hy,eq⟩ := hd
  obtain ⟨U,hU,hu,F,hF,ef⟩ :=
    chartContDiffAt_of_compatible (S.smooth.smoothStructure.property.1.2 p hp q hq) hx hy
  refine ⟨U,hU,by change (c (i x)).val ∈ U; rw [ep.eq_of_nhds]; exact hu,F,hF,?_⟩
  rw [← hi]
  apply eventually_map.mpr
  filter_upwards [ep,eq,ef] with y py qy fy
  exact (congrArg F py).trans (fy.trans qy.symm)

lemma partialSide {i : X → Q.Y} (hi : IsEmbedding i) {U : Set Q.Y} (hu : IsOpen U)
    (hs : U ⊆ range i) [Nonempty X] :
    ∃ e : OpenPartialHomeomorph X Q.Y, (⇑e = i) ∧ e.target = U := by
  let s := i ⁻¹' U
  have ho : IsOpen s := hu.preimage hi.continuous
  have hmap : IsOpenMap (s.domRestrict i) := by
    intro t ht
    obtain ⟨v,hv,ev⟩ := hi.toIsInducing.isOpen_iff.mp (ho.isOpenMap_subtype_val _ ht)
    change IsOpen ((i ∘ Subtype.val) '' t)
    rw [image_comp, ← ev, image_preimage_eq_inter_range]
    have sub : v ∩ range i ⊆ U := by
      rintro _ ⟨hx,⟨x,rfl⟩⟩
      have h : x ∈ i ⁻¹' v := hx
      rw [ev] at h
      obtain ⟨y,_,rfl⟩ := h
      exact y.property
    rw [show v ∩ range i = v ∩ U from
      le_antisymm (subset_inter inter_subset_left sub) (inter_subset_inter_right _ hs)]
    exact hv.inter hu
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hi.injective.injOn.toPartialEquiv i s) hi.continuous.continuousOn hmap ho,rfl,?_⟩
  exact image_preimage_eq_of_subset hs

lemma allSides (y : Q.Y) : y ∈ range Q.i ∨ y ∈ range Q.j := by
  obtain ⟨x,rfl⟩ := Q.quotient.surjective y
  cases x
  · exact .inl ⟨_,rfl⟩
  · exact .inr ⟨_,rfl⟩

lemma leftOnly {x : D.M.X} (hx : x ∉ range D.F.map) : Q.i x ∉ range Q.j := by
  rintro ⟨y,hy⟩
  obtain ⟨a,e,_⟩ := (Q.meet _ _).mp hy.symm
  exact hx ⟨a,e⟩

lemma rightOnly {x : D.N.X} (hx : x ∉ range D.G.map) : Q.j x ∉ range Q.i := by
  rintro ⟨y,hy⟩
  obtain ⟨a,_,e⟩ := (Q.meet _ _).mp hy
  exact hx ⟨D.h a,e⟩

lemma openLeft : IsOpen (range Q.j)ᶜ := by
  have := D.cn
  have := Q.hausdorff
  exact (isCompact_range Q.right.continuous).isClosed.isOpen_compl

lemma openRight : IsOpen (range Q.i)ᶜ := by
  have := D.cm
  have := Q.hausdorff
  exact (isCompact_range Q.left.continuous).isClosed.isOpen_compl

lemma goodTransition (c : HalfChart n Q.Y) (hc : Good Q c) (d : HalfChart n Q.Y)
    (hd : Good Q d) (y : Q.Y) (h : y ∈ unused Q) (hx : y ∈ c.source) (hy : y ∈ d.source) :
    MapData.ChartContDiffAt (⊤ : ℕ∞) c d id y := by
  rcases h with ⟨x,hx',rfl⟩|⟨x,hx',rfl⟩
  · apply copiesTransition Q (hc.2.2.1 x hx' hx) (hd.2.2.1 x hx' hy)
    apply Q.left.map_nhds_of_mem
    exact Filter.mem_of_superset ((openLeft Q).mem_nhds (leftOnly Q hx'.2))
      fun t ht => (allSides Q t).resolve_right ht
  · apply copiesTransition Q (hc.2.2.2 x hx' hx) (hd.2.2.2 x hx' hy)
    apply Q.right.map_nhds_of_mem
    exact Filter.mem_of_superset ((openRight Q).mem_nhds (rightOnly Q hx'.2))
      fun t ht => (allSides Q t).resolve_left ht

open InteriorInverse
abbrev E := ModelData.Euclidean

def EuclideanTests (P : Plots X) (c : OpenPartialHomeomorph X (E (n+1))) : Prop :=
  ∀ {k : ℕ} (s : Set (E k)) (f : s → X) (z : s), f z ∈ c.source →
    (P s f z ↔ ContinuousAt f z ∧ ambient c s f z)

lemma toHalf {P : Plots X} {c : OpenPartialHomeomorph X (E (n+1))}
    (hc : EuclideanTests P c) {x : X} (hx : x ∈ c.source) :
    ∃ d : HalfChart n X, x ∈ d.source ∧ Tests P d ∧ d.source ⊆ c.source ∧
    (∀ y ∈ d.source, (d y).val ∉ BoundaryData.modelFace (n+1) .halfSpace) ∧
    ∃ b, ∀ y ∈ d.source, (d y).val = c y + b := by
  let b : E (n+1) := (fun _ => 1) - c x
  let t := (Homeomorph.addRight b).toOpenPartialHomeomorph
  let m := modelInteriorChart (n+1) .halfSpace
  let d := (c.trans t).trans m.symm
  have hd (y : X) (h : y ∈ d.source) : (d y).val = c y + b := m.right_inv h.2
  refine ⟨d,⟨⟨hx,mem_univ _⟩,?_⟩,?_,fun y h => h.1.1,?_,b,hd⟩
  · change c x + b ∈ interior (ModelData.modelSet (n+1) .halfSpace)
    rw [show c x + b = fun _ => 1 by unfold b; abel]
    exact mem_interior.mpr ⟨{v : E (n+1) | 0 < v (Fin.last n)},fun v h => (show 0 ≤ v (Fin.last n) from le_of_lt h),
      isOpen_lt continuous_const (continuous_apply _),(zero_lt_one : (0:ℝ) < 1)⟩
  · intro k s f z hz
    rw [hc s f z hz.1.1]
    refine and_congr_right fun h => ?_
    have h' := h.eventually (d.open_source.eventually_mem hz)
    constructor
    · rintro ⟨V,hV,hv,G,hG,eg⟩
      refine ⟨V,hV,hv,fun y => G y + b,hG.add contDiffOn_const,?_⟩
      filter_upwards [h',eg] with y hy he
      exact (congrArg (· + b) he).trans (hd _ hy).symm
    · rintro ⟨V,hV,hv,G,hG,eg⟩
      refine ⟨V,hV,hv,fun y => G y - b,hG.sub contDiffOn_const,?_⟩
      filter_upwards [h',eg] with y hy he
      exact (congrArg (· - b) (he.trans (hd _ hy))).trans (add_sub_cancel_right _ _)
  · intro y hy h
    exact (mem_modelFace_iff_not_mem_interior (d y)).mp h (m.map_target hy.2)

lemma standard {a : ModelKind} (S : Manifold (n+1) a X) (x : X) :
    ∃ d : HalfChart n X, x ∈ d.source ∧ Tests (charts S) d ∧
      (∀ y ∈ d.source, y ∈ boundary S ↔ (d y).val ∈ BoundaryData.modelFace (n+1) .halfSpace) ∧
      (∀ y ∈ d.source, y ∈ boundary S → ∃ c ∈ S.smoothStructure.val,
        y ∈ c.source ∧ (fun z => (d z).val) =ᶠ[𝓝 y] fun z => (c z).val) := by
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
  cases a with
  | halfSpace =>
    exact ⟨c,hx,testChart S hc,intrinsicBoundary_iff_chart S c hc,
      fun y hy _ => ⟨c,hc,hy,.rfl⟩⟩
  | euclidean =>
    have ht : EuclideanTests (charts S) (ambientChart c) :=
      fun s f z hz => testChart S hc s f z hz.1
    have h : x ∈ (ambientChart c).source := ⟨hx,by change (c x).val ∈ interior (univ : Set (E (n+1))); simp⟩
    obtain ⟨d,hd,td,_,nd,_⟩ := toHalf ht h
    have empty : boundary S = ∅ := intrinsicBoundary_euclidean S
    exact ⟨d,hd,td,fun y hy => iff_of_false (by rw [empty]; simp) (nd y hy),
      fun y _ h => (show False by rw [empty] at h; exact h).elim⟩

lemma leftChart {y : Q.Y} (hy : y ∉ range Q.j) :
    ∃ d : HalfChart n Q.Y, Good Q d ∧ y ∈ d.source := by
  have sub : (range Q.j)ᶜ ⊆ range Q.i := fun t h => (allSides Q t).resolve_right h
  obtain ⟨x,rfl⟩ := sub hy
  have : Nonempty D.M.X := ⟨x⟩
  obtain ⟨e,he,ht⟩ := partialSide Q Q.left (openLeft Q) sub
  have hm : Q.i x ∈ e.target := ht.symm ▸ (show Q.i x ∈ (range Q.j)ᶜ from hy)
  obtain ⟨c,hc,tc,bc,oc⟩ := standard D.M.smooth (e.symm (Q.i x))
  have hpres (u : Q.Y) (hu : u ∈ e.target) : Q.i (e.symm u) = u := by
    rw [← he]; exact e.right_inv hu
  refine ⟨e.symm.trans c,⟨transfer Q (P := charts D.M.smooth) (e := e)
    (fun g z => by rw [he]; exact gluedLeft Q g z) tc,?_,?_,?_⟩,hm,hc⟩
  · intro t h
    change t ∈ unused Q ↔ (c (e.symm t)).val ∈ BoundaryData.modelFace (n+1) .halfSpace
    rw [← bc (e.symm t) h.2]
    have hn : t ∉ range Q.j := (show t ∈ (range Q.j)ᶜ by rw [← ht]; exact h.1)
    constructor
    · rintro (⟨z,hz,rfl⟩|⟨z,_,rfl⟩)
      · rw [Q.left.injective (hpres _ h.1)]; exact hz.1
      · exact (hn ⟨_,rfl⟩).elim
    · intro hb
      refine .inl ⟨_,⟨hb,?_⟩,hpres _ h.1⟩
      rintro ⟨a,ha⟩
      exact hn ⟨_,((Q.meet _ _).mpr ⟨a,ha,rfl⟩).symm.trans (hpres _ h.1)⟩
  · intro z hz h
    have hz' : z ∈ c.source := (Q.left.injective (hpres _ h.1)) ▸ h.2
    obtain ⟨d,hd,zd,ed⟩ := oc z hz' hz.1
    refine ⟨d,hd,zd,EventuallyEq.trans ?_ ed⟩
    filter_upwards [Q.left.continuous.continuousAt.eventually (e.open_target.eventually_mem h.1)]
      with w hw
    exact congrArg (fun t => (c t).val) (Q.left.injective (hpres _ hw))
  · intro z _ h
    have hn : Q.j z ∉ range Q.j := (show Q.j z ∈ (range Q.j)ᶜ by rw [← ht]; exact h.1)
    exact (hn ⟨_,rfl⟩).elim

lemma rightChart {y : Q.Y} (hy : y ∉ range Q.i) :
    ∃ d : HalfChart n Q.Y, Good Q d ∧ y ∈ d.source := by
  have sub : (range Q.i)ᶜ ⊆ range Q.j := fun t h => (allSides Q t).resolve_left h
  obtain ⟨x,rfl⟩ := sub hy
  have : Nonempty D.N.X := ⟨x⟩
  obtain ⟨e,he,ht⟩ := partialSide Q Q.right (openRight Q) sub
  have hm : Q.j x ∈ e.target := ht.symm ▸ (show Q.j x ∈ (range Q.i)ᶜ from hy)
  obtain ⟨c,hc,tc,bc,oc⟩ := standard D.N.smooth (e.symm (Q.j x))
  have hpres (u : Q.Y) (hu : u ∈ e.target) : Q.j (e.symm u) = u := by
    rw [← he]; exact e.right_inv hu
  refine ⟨e.symm.trans c,⟨transfer Q (P := charts D.N.smooth) (e := e)
    (fun g z => by rw [he]; exact gluedRight Q g z) tc,?_,?_,?_⟩,hm,hc⟩
  · intro t h
    change t ∈ unused Q ↔ (c (e.symm t)).val ∈ BoundaryData.modelFace (n+1) .halfSpace
    rw [← bc (e.symm t) h.2]
    have hn : t ∉ range Q.i := (show t ∈ (range Q.i)ᶜ by rw [← ht]; exact h.1)
    constructor
    · rintro (⟨z,_,rfl⟩|⟨z,hz,rfl⟩)
      · exact (hn ⟨_,rfl⟩).elim
      · rw [Q.right.injective (hpres _ h.1)]; exact hz.1
    · intro hb
      refine .inr ⟨_,⟨hb,?_⟩,hpres _ h.1⟩
      rintro ⟨a,ha⟩
      exact hn ⟨_,((Q.meet _ _).mpr ⟨back D a,rfl,by rw [invR D a]; exact ha⟩).trans (hpres _ h.1)⟩
  · intro z _ h
    have hn : Q.i z ∉ range Q.i := (show Q.i z ∈ (range Q.i)ᶜ by rw [← ht]; exact h.1)
    exact (hn ⟨_,rfl⟩).elim
  · intro z hz h
    have hz' : z ∈ c.source := (Q.right.injective (hpres _ h.1)) ▸ h.2
    obtain ⟨d,hd,zd,ed⟩ := oc z hz' hz.1
    refine ⟨d,hd,zd,EventuallyEq.trans ?_ ed⟩
    filter_upwards [Q.right.continuous.continuousAt.eventually (e.open_target.eventually_mem h.1)]
      with w hw
    exact congrArg (fun t => (c t).val) (Q.right.injective (hpres _ hw))

lemma stripChart (p : Strip D) :
    ∃ d : HalfChart n (Strip D), p ∈ d.source ∧ Tests (stripPlots D) d ∧
    (∀ y ∈ d.source, (d y).val ∉ BoundaryData.modelFace (n+1) .halfSpace) ∧
    ∃ b : ℝ, ∀ y ∈ d.source, (d y).val 0 = y.2.val + b := by
  obtain ⟨c,hc,hx⟩ := D.A.smooth.smoothStructure.property.1.1 p.1
  have ha : p.1 ∈ (ambientChart c).source := by
    refine ⟨hx,?_⟩
    exact not_not.mp (mt (mem_modelFace_iff_not_mem_interior (c p.1)).mpr
      fun h => D.A.closed.2.subset (show p.1 ∈ boundary D.A.smooth from ⟨c,hc,hx,h⟩))
  let J := Ioo (-D.L.width) D.R.width
  let : Nonempty J := ⟨p.2⟩
  let t := ((show IsOpen J from isOpen_Ioo).isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph
  let H : (E n × ℝ) ≃L[ℝ] E (n+1) :=
    ((LinearEquiv.prodComm ℝ (E n) ℝ).trans
      (Fin.consLinearEquiv ℝ (fun _ : Fin (n+1) => ℝ))).toContinuousLinearEquiv
  let e := ((ambientChart c).prod t).trans H.toHomeomorph.toOpenPartialHomeomorph
  have hp : p ∈ e.source := ⟨⟨ha,mem_univ _⟩,mem_univ _⟩
  have ht : EuclideanTests (stripPlots D) e := by
    intro k s f z hz
    have hcz : (f z).1 ∈ c.source := hz.1.1.1
    have htest := testChart D.A.smooth hc s (Prod.fst ∘ f) z hcz
    constructor
    · intro h
      refine ⟨stripContinuous h,?_⟩
      obtain ⟨V,hV,hv,G,hG,eg⟩ := (htest.mp h.1).2
      obtain ⟨U,hU,hu,F,hF,ef⟩ := h.2
      refine ⟨V ∩ U,hV.inter hU,⟨hv,hu⟩,fun y => H (G y,F y),
        H.contDiff.comp_contDiffOn ((hG.mono inter_subset_left).prodMk (hF.mono inter_subset_right)),?_⟩
      filter_upwards [eg,ef] with y gy fy
      exact congrArg H (Prod.ext gy fy)
    · rintro ⟨h,U,hU,hu,F,hF,ef⟩
      have he : (fun y : s => H.symm (F y.val)) =ᶠ[𝓝 z]
          fun y => ((c (f y).1).val,(f y).2.val) := by
        filter_upwards [ef] with y hy
        exact (congrArg H.symm hy).trans (H.symm_apply_apply _)
      have hd := H.symm.contDiff.comp_contDiffOn hF
      exact ⟨htest.mpr ⟨continuous_fst.continuousAt.comp h,U,hU,hu,_,hd.fst,he.fun_comp Prod.fst⟩,
        U,hU,hu,_,hd.snd,he.fun_comp Prod.snd⟩
  obtain ⟨d,hd,td,_,nd,b,hb⟩ := toHalf ht hp
  refine ⟨d,hd,td,nd,b 0,?_⟩
  intro y hy
  rw [hb y hy]
  exact congrArg (· + b 0) (Fin.cons_zero (α := fun _ : Fin (n+1) => ℝ) y.2.val (c y.1).val)

lemma cleanStrip (p : Strip D) : Q.seam p ∉ unused Q := by
  rintro (⟨x,hx,e⟩|⟨x,hx,e⟩)
  · obtain ⟨q,_,rfl⟩ := liftL (toMaps Q) ((congrFun (same Q) p).trans e.symm)
    have h := (D.L.inward q).mp hx.1
    exact hx.2 ⟨q.1,(baseL D _).symm.trans
      (congrArg D.L.j (Prod.ext rfl (Subtype.ext h.symm)))⟩
  · obtain ⟨q,_,rfl⟩ := liftR (toMaps Q) ((congrFun (same Q) p).trans e.symm)
    have h := (D.R.inward q).mp hx.1
    exact hx.2 ⟨q.1,(D.R.base _).symm.trans
      (congrArg D.R.j (Prod.ext rfl (Subtype.ext h.symm)))⟩

lemma centralChart (p : Strip D) :
    ∃ d : HalfChart n Q.Y, Good Q d ∧ Q.seam p ∈ d.source ∧
      ∃ b : ℝ, ∀ y ∈ d.source, (y ∈ range Q.i → (d y).val 0 ≤ b) ∧
        (y ∈ range Q.j → b ≤ (d y).val 0) := by
  let : Nonempty (Strip D) := ⟨p⟩
  let e := Q.patch.toOpenPartialHomeomorph Q.seam
  obtain ⟨c,hc,tc,ic,b,ec⟩ := stripChart p
  have hi : Q.seam p ∈ e.target := e.map_source (show p ∈ e.source from mem_univ _)
  have hn (y : Q.Y) (hy : y ∈ e.target) : y ∉ unused Q :=
    e.right_inv hy ▸ (show e (e.symm y) ∉ unused Q from cleanStrip Q _)
  refine ⟨e.symm.trans c,⟨transfer Q (P := stripPlots D) (e := e) (gluedStrip Q) tc,
    fun y h => iff_of_false (hn y h.1) (ic _ h.2),?_,?_⟩,⟨hi,?_⟩,b,?_⟩
  · exact fun x hx h => (hn _ h.1 (.inl ⟨x,hx,rfl⟩)).elim
  · exact fun x hx h => (hn _ h.1 (.inr ⟨x,hx,rfl⟩)).elim
  · change e.symm (e p) ∈ c.source
    rwa [e.left_inv (show p ∈ e.source from mem_univ _)]
  · intro y hy
    let z := e.symm y
    have eq : Q.seam z = y := e.right_inv hy.1
    have val : ((e.symm.trans c) y).val 0 = z.2.val + b := ec _ hy.2
    rw [val]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨u,hu,_⟩ := liftL (toMaps Q) (((congrFun (same Q) z).trans eq).trans hx.symm)
      rw [← hu]
      exact add_le_of_nonpos_left (neg_nonpos.mpr u.2.property.1)
    · rintro ⟨x,hx⟩
      obtain ⟨u,hu,_⟩ := liftR (toMaps Q) (((congrFun (same Q) z).trans eq).trans hx.symm)
      rw [← hu]
      exact le_add_of_nonneg_left u.2.property.1

lemma covers : AtlasData.IsAtlas {d | Good Q d} := by
  intro y
  by_cases hi : y ∈ range Q.i
  · by_cases hj : y ∈ range Q.j
    · obtain ⟨x,rfl⟩ := hi
      obtain ⟨z,hz⟩ := hj
      obtain ⟨a,h,_⟩ := (Q.meet _ _).mp hz.symm
      have e : Q.seam (l D (zL D a)) = Q.i x :=
        (congrFun (same Q) _).symm.trans ((seamL (toMaps Q) _).trans
          (congrArg Q.i ((baseL D a).trans h)))
      rw [← e]
      obtain ⟨c,hc,hx,_⟩ := centralChart Q (l D (zL D a))
      exact ⟨c,hc,hx⟩
    · exact leftChart Q hj
  · exact rightChart Q hi

theorem gluedAtlas :
    ∃ S : Manifold (n+1) .halfSpace Q.Y,
      {d | Good Q d} ⊆ S.smoothStructure.val ∧ boundary S = unused Q ∧
      (∀ x, matchesAt (charts D.M.smooth) (charts S) Q.i x) ∧
      (∀ y, matchesAt (charts D.N.smooth) (charts S) Q.j y) ∧
      openProduct (stripPlots D) (charts S) Q.seam := by
  have := Q.hausdorff
  have := Q.countable
  obtain ⟨S,hS,bS,t⟩ := assemble (gluedPlots Q) (unused Q) (covers Q)
    (fun _ h => h.1) (fun _ h => h.2.1) (goodTransition Q)
  exact ⟨S,hS,bS,
    fun _ _ _ f x _ => ((t _ _ _).trans (gluedLeft Q f x)).symm,
    fun _ _ _ f x _ => ((t _ _ _).trans (gluedRight Q f x)).symm,
    Q.patch,fun _ _ _ f x _ => ((t _ _ _).trans (gluedStrip Q f x)).symm⟩

end Transfer
section Immersion
open Filter FiniteRegularity
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {a b : ModelKind}
  {S : Manifold n a X} {T : Manifold n b Y} {f : X → Y}

lemma inverseGerm (hf : IsEmbedding f)
    (h : ∀ x, matchesAt (charts S) (charts T) f x)
    {x : X} {c : ModelData.ModelChart n a X} {d : ModelData.ModelChart n b Y}
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (hx : x ∈ c.source) (hy : f x ∈ d.source) :
    ∃ G : E n → E n, ContDiffAt ℝ (⊤ : ℕ∞) G (d (f x)).val ∧
      (fun t => G (d (f t)).val) =ᶠ[𝓝 x] fun t => (c t).val := by
  let i (t : X) := (d (f t)).val
  let s := i '' (f ⁻¹' d.source)
  let z : s := ⟨i x,x,hy,rfl⟩
  have ex (p : s) : ∃ t, f t ∈ d.source ∧ i t = p.val := p.property
  choose g hg using ex
  have inv (t : X) (ht : f t ∈ d.source) (p : s) (e : i t = p.val) : g p = t :=
    hf.injective (d.injOn (hg p).1 ht (Subtype.ext ((hg p).2.trans e.symm)))
  have gz : g z = x := inv x hy z rfl
  have gc : ContinuousAt (f ∘ g) z := by
    let j : s → ModelData.ModelSpace n b := d ∘ f ∘ g
    have hj : Continuous j := IsInducing.subtypeVal.continuous_iff.mpr (by
      exact continuous_subtype_val.congr fun p => (hg p).2.symm)
    have eq : f ∘ g = d.symm ∘ j :=
      funext fun p => (d.left_inv (hg p).1).symm
    rw [eq]
    exact (d.symm.continuousAt (d.map_source (hg z).1)).comp (f := j) hj.continuousAt
  have gt : charts T s (f ∘ g) z :=
    (testChart T hd s _ z (hg z).1).mpr ⟨gc,univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,
      Eventually.of_forall fun p => (hg p).2.symm⟩
  have gs : charts S s g z := (h x n s g z gz).mpr gt
  obtain ⟨V,hV,hv,G,hG,eg⟩ := gs.2 c hc (gz.symm ▸ hx)
  refine ⟨G,hG.contDiffAt (hV.mem_nhds hv),?_⟩
  let j (t : X) : s := by
    classical
    exact if ht : f t ∈ d.source then ⟨i t,t,ht,rfl⟩ else z
  have hj : ∀ᶠ t in 𝓝 x, i t = (j t).val := by
    filter_upwards [hf.continuous.continuousAt.eventually (d.open_source.eventually_mem hy)]
      with t ht
    simp [j,ht]
  have cj : ContinuousAt j x := IsInducing.subtypeVal.continuousAt_iff.mpr
    ((continuousAt_subtype_val.comp ((d.continuousAt hy).comp hf.continuous.continuousAt)).congr hj)
  have jx : j x = z := Subtype.ext hj.self_of_nhds.symm
  have tj : Tendsto j (𝓝 x) (𝓝 z) := jx ▸ cj
  filter_upwards [hj,tj.eventually eg,hf.continuous.continuousAt.eventually
    (d.open_source.eventually_mem hy)] with t ht he hm
  exact (congrArg G ht).trans (he.trans (congrArg (fun y => (c y).val) (inv t hm _ ht)))

lemma embeddingOfMatches (hf : IsEmbedding f) (hs : IsSmooth S T f)
    (h : ∀ x, matchesAt (charts S) (charts T) f x) :
    IsSmoothEmbedding S T f := by
  refine ⟨hs,hf.injective,?_,hf.toHomeomorph,fun _ => rfl⟩
  intro x
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨d,hd,hy⟩ := T.smoothStructure.property.1.1 (f x)
  have h1 := manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ f (by simp) hs
  apply (MapClasses.chart_invariants S T f h1 x c d hc hd hx hy).2.1.mpr
  obtain ⟨G,hG,eg⟩ := inverseGerm hf h hc hd hx hy
  obtain ⟨F,hF,ef⟩ := chartDerivative_exists (⊤ : ℕ∞) (by simp) c d f x
    ((hs x).2 c hc d hd hx hy)
  have hg : DifferentiableAt ℝ G (F (c x).val) := by
    rw [ef.eq_of_nhds]
    exact hG.differentiableAt (by simp)
  have H := hg.hasFDerivAt.comp (c x).val hF
  have eq := extension_independence c (fun y => (c y).val) x hx _ _
    ⟨G ∘ F,H,(ef.fun_comp G).trans eg⟩ ⟨id,hasFDerivAt_id _,.rfl⟩
  intro v w e
  have t := congrArg (fderiv ℝ G (F (c x).val)) e
  change (ContinuousLinearMap.comp (fderiv ℝ G (F (c x).val)) (chartDerivative c d f x)) v =
    (ContinuousLinearMap.comp (fderiv ℝ G (F (c x).val)) (chartDerivative c d f x)) w at t
  rw [eq] at t
  exact t


lemma forwardPlots (h : ∀ x, matchesAt (charts S) (charts T) f x)
    {c : ModelData.ModelChart n a X} {d : ModelData.ModelChart n b Y}
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (z : ModelData.ModelSpace n a) (hz : z ∈ c.target ∩ c.symm ⁻¹' (f ⁻¹' d.source)) :
    ambient id (ModelData.modelSet n a) (fun w => (d (f (c.symm w))).val) z := by
  have g : charts S (ModelData.modelSet n a) c.symm z :=
    (testChart S hc _ _ _ (c.map_target hz.1)).mpr ⟨c.symm.continuousAt hz.1,
      univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,(c.open_target.eventually_mem hz.1).mono fun _ hw => congrArg Subtype.val (c.right_inv hw).symm⟩
  exact ((h _ n _ c.symm z rfl).mp g).2 d hd hz.2

lemma smoothOfMatches (hf : Continuous f)
    (h : ∀ x, matchesAt (charts S) (charts T) f x) : IsSmooth S T f := by
  intro x
  refine ⟨hf.continuousAt,?_⟩
  intro c hc d hd hx hy
  have hz : c x ∈ c.target ∩ c.symm ⁻¹' (f ⁻¹' d.source) :=
    ⟨c.map_source hx,by simp only [mem_preimage,c.left_inv hx]; exact hy⟩
  obtain ⟨V,hV,hxV,F,hF,ef⟩ := forwardPlots h hc hd _ hz
  refine ⟨V,hV,hxV,F,hF,?_⟩
  filter_upwards [(c.continuousAt hx).eventually ef,c.open_source.eventually_mem hx] with y ey hy'
  exact ey.trans (congrArg (fun t => (d (f t)).val) (c.left_inv hy'))

end Immersion
section Sign
open BoundaryOrientationData BoundaryOrientations OrientationProductData
variable {A B V W : Type u} {Z : Type*}
  [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup Z] [Module ℝ Z]

/-- The two changes of sign cancel in the ambient determinant line.
The tangential exterior degree may be zero. -/
lemma seamSign (i : A →ₗ[ℝ] V) (j : B →ₗ[ℝ] W) (h : A ≃ₗ[ℝ] B)
    (l : V ≃ₗ[ℝ] Z) (r : W ≃ₗ[ℝ] Z) (v : V) (w : W)
    (a : Module.Ray ℝ (⋀[ℝ]^n A)) (b : Module.Ray ℝ (⋀[ℝ]^n B))
    (o : Module.Ray ℝ (⋀[ℝ]^(n+1) V)) (p : Module.Ray ℝ (⋀[ℝ]^(n+1) W))
    (hl : ∀ η, IsPositive a η → IsPositive o (normalWedge i v η))
    (hr : ∀ η, IsPositive b η → IsPositive p (normalWedge j w η))
    (rev : Module.Ray.map (determinantMap n h) a = -b)
    (normal : l v = -r w)
    (tangent : l.toLinearMap.comp i = (r.toLinearMap.comp j).comp h.toLinearMap) :
    Module.Ray.map (determinantMap (n+1) l) o = Module.Ray.map (determinantMap (n+1) r) p := by
  obtain ⟨η,hη⟩ : ∃ η, IsPositive a η := by
    induction a using Module.Ray.ind with | h x hx => exact ⟨x,hx,rfl⟩
  have hn := (positive_map_iff (determinantMap n h) a η).mpr hη
  rw [rev] at hn
  have hb : IsPositive b (-(determinantMap n h η)) := by
    obtain ⟨hne,he⟩ := hn
    exact ⟨neg_ne_zero.mpr hne, by rw [← neg_rayOfNeZero ℝ _ hne,he]; exact neg_neg b⟩
  have hm := (positive_map_iff (determinantMap (n+1) l) o _).mpr (hl η hη)
  have hp := (positive_map_iff (determinantMap (n+1) r) p _).mpr (hr _ hb)
  rw [normalWedge_map,normal,tangent] at hm
  rw [normalWedge_map] at hp
  have he : normalWedge ((r.toLinearMap.comp j).comp h.toLinearMap) (-r w) η =
      normalWedge (r.toLinearMap.comp j) (r w) (-(determinantMap n h η)) := by
    have ht := normalWedge_source_equiv (r.toLinearMap.comp j) h.symm (-(r w)) η
    rw [LinearEquiv.symm_symm] at ht
    rw [← ht]
    apply Subtype.ext
    simp only [coe_normalWedge, map_neg, neg_mul, Submodule.coe_neg, mul_neg]
  rw [he] at hm
  exact hm.choose_spec.symm.trans hp.choose_spec

end Sign
section Orientation
open Filter OrientationProductData OrientationProducts TangentBundleData
variable {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z] {m : ℕ} {a b : ModelKind}
  {S : Manifold m a X} {T : Manifold m b Z} {f : X → Z}

def pushed (o : Orientation S)
    (L : ∀ x, TangentSpace S x ≃ₗ[ℝ] TangentSpace T (f x)) (x : X) : DeterminantRay T (f x) :=
  Module.Ray.map (determinantMap m (L x)) (o.val x)

def Coherent (T : Manifold m b Z) (f : X → Z) (R : ∀ x, DeterminantRay T (f x)) : Prop :=
  ∀ (K : FiberCoordinates T) (d : ModelData.ModelChart m b Z) (hd : d ∈ T.smoothStructure.val),
  IsLocallyConstant (fun x : f ⁻¹' d.source =>
    Module.Ray.map (determinantCoordinates K d hd ⟨f x.val,x.property⟩) (R x.val))

private lemma focus {W : Type*} [TopologicalSpace W] {B : Type*} (f : W → B)
    {x : W} {V : Set W} (h : IsOpen V) (hx : x ∈ V)
    (g : V → B) (hg : IsLocallyConstant g)
    (e : ∀ y : V, f y.val = g y) : ∀ᶠ y in 𝓝 x, f y = f x := by
  rw [← h.nhdsWithin_eq hx, ← map_nhds_subtype_val (⟨x,hx⟩ : V)]
  exact eventually_map.mpr ((hg.eventually_eq ⟨x,hx⟩).mono fun y hy =>
    (e y).trans (hy.trans (e ⟨x,hx⟩).symm))

private lemma detCoordEq (K : FiberCoordinates S) (c : ModelData.ModelChart m a X)
    (hc : c ∈ S.smoothStructure.val) (x : c.source) :
    determinantCoordinates K c hc x = determinantMap m (K.equiv c hc x.val x.property) := rfl

private lemma lcOfEq {V B : Type*} [TopologicalSpace V] {g h : V → B} (hg : IsLocallyConstant g)
    (he : ∀ v, g v = h v) : IsLocallyConstant h := funext he ▸ hg

set_option maxHeartbeats 175000 in
lemma rayChange (o : Orientation S) (x : X) (y : Z)
    (L : TangentSpace S x ≃ₗ[ℝ] TangentSpace T y)
    (J : FiberCoordinates S) (K : FiberCoordinates T)
    (c : ModelData.ModelChart m a X) (d : ModelData.ModelChart m b Z)
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (px : x ∈ c.source) (py : y ∈ d.source) :
    Module.Ray.map (determinantCoordinates K d hd ⟨y,py⟩)
      (Module.Ray.map (determinantMap m L) (o.val x)) =
    Module.Ray.map (determinantMap m ((J.equiv c hc x px).symm.trans
      (L.trans (K.equiv d hd y py))))
      (Module.Ray.map (determinantCoordinates J c hc ⟨x,px⟩) (o.val x)) := by
  simp only [detCoordEq]
  have transport := determinantRay_conjugate (V := TangentData.TangentSpace S x) (W := TangentData.TangentSpace T y) (n := m) (J.equiv c hc x px) (K.equiv d hd y py) L (o.val x)
  exact transport

set_option maxHeartbeats 150000 in
lemma pushInChart (o : Orientation S) (hf : IsSmooth S T f)
    (L : ∀ x, TangentSpace S x ≃ₗ[ℝ] TangentSpace T (f x))
    (hl : ∀ x, DifferentialData.IsDifferential S T f x (L x).toLinearMap)
    {V : Type u} [TopologicalSpace V] (j : V → X) (cj : Continuous j)
    (J : FiberCoordinates S) (K : FiberCoordinates T)
    (c : ModelData.ModelChart m a X) (d : ModelData.ModelChart m b Z)
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (pj : ∀ t, j t ∈ c.source) (qj : ∀ t, f (j t) ∈ d.source) :
    IsLocallyConstant (fun t => Module.Ray.map (determinantCoordinates K d hd ⟨f (j t),qj t⟩)
      (pushed (T := T) (f := f) o L (j t))) := by
  let u (y : V) := J.equiv c hc (j y) (pj y)
  let v (y : V) := K.equiv d hd (f (j y)) (qj y)
  let A (y : V) := (u y).symm.trans ((L (j y)).trans (v y))
  have det : Continuous (fun y => (A y).toLinearMap.det) := by
    rw [continuous_iff_continuousAt]
    intro y
    obtain ⟨W,hW,hw,F,hF,hg⟩ := (hf (j y)).2 c hc d hd (pj y) (qj y)
    have cc : ContinuousAt (fun t => (c (j t)).val) y :=
      continuousAt_subtype_val.comp (f := c ∘ j) ((c.continuousAt (x := j y) (pj y)).comp (f := j) cj.continuousAt)
    have der := (hF.contDiffAt (hW.mem_nhds hw)).fderiv_right (m := 1) (by simp)
    have dh : ContinuousAt (fun t => fderiv ℝ F (c (j t)).val) y := der.continuousAt.comp (f := fun t => (c (j t)).val) cc
    apply (ContinuousLinearMap.continuous_det.continuousAt.comp (f := fun t => fderiv ℝ F (c (j t)).val) dh).congr
    filter_upwards [cc.eventually (hW.eventually_mem hw),cj.continuousAt.eventually
      (eventually_eventually_nhds.mpr hg)] with t ht hgt
    change (fderiv ℝ F (c (j t)).val).det = _
    have eq : (A t).toLinearMap = (fderiv ℝ F (c (j t)).val).toLinearMap := by
      apply LinearMap.ext; intro w
      have H := differential_jacobian S T f hf (j t) _ (hl _) c d hc hd
        (pj t) (qj t) (u t) (v t) (J.isCoordinates _ _ _ _) (K.isCoordinates _ _ _ _)
        W F hW ht hF hgt ((u t).symm w)
      rw [LinearEquiv.apply_symm_apply] at H
      exact H
    rw [eq]
  let R (y : V) := Module.Ray.map (determinantMap m (u y)) (o.val (j y))
  have hr : IsLocallyConstant R :=
    (o.property J c hc).comp_continuous (f := fun t : V => (⟨j t,(pj t)⟩ : c.source))
      (cj.subtype_mk _)
  have h := coordinateRayTransport_locallyConstant A det R hr
  exact lcOfEq h (fun t => (rayChange o (j t) (f (j t)) (L _) J K c d hc hd (pj t) (qj t)).symm)

set_option maxHeartbeats 150000 in
lemma pushedCoherent (o : Orientation S) (hf : IsSmooth S T f)
    (L : ∀ x, TangentSpace S x ≃ₗ[ℝ] TangentSpace T (f x))
    (hl : ∀ x, DifferentialData.IsDifferential S T f x (L x).toLinearMap) :
    Coherent T f (pushed (T := T) (f := f) o L) := by
  intro K d hd
  let J := Classical.choice (TangentBundle.fiberCoordinates_exists S)
  let U := f ⁻¹' d.source
  let val : U → X := Subtype.val
  have cv : Continuous val := continuous_subtype_val
  let H : U → Module.Ray ℝ (⋀[ℝ]^m (E m)) := fun y => Module.Ray.map (determinantCoordinates K d hd ⟨f y.val,y.property⟩) (pushed (T := T) (f := f) o L y.val)
  change IsLocallyConstant H
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  let c := (S.smoothStructure.property.1.1 x.val).choose
  have hc := (S.smoothStructure.property.1.1 x.val).choose_spec.1
  have hx : x.val ∈ c.source := (S.smoothStructure.property.1.1 x.val).choose_spec.2
  let V := val ⁻¹' c.source
  have hv : IsOpen V := c.open_source.preimage cv
  let j : V → X := val ∘ Subtype.val
  have cj : Continuous j := cv.comp continuous_subtype_val
  exact focus H hv hx _ (pushInChart o hf L hl j cj J K c d hc hd
    (fun t => t.property) (fun t => t.val.property)) (fun _ => rfl)

lemma openAlong {R : RayField T} (hf : Continuous f)
    (hr : Coherent T f (fun x => R (f x))) (K : FiberCoordinates T)
    (d : ModelData.ModelChart m b Z) (hd : d ∈ T.smoothStructure.val)
    (s : Set (Module.Ray ℝ (⋀[ℝ]^m (E m)))) :
    IsOpen (f ⁻¹' (Subtype.val '' ((fun y : d.source =>
      Module.Ray.map (determinantCoordinates K d hd y) (R y.val)) ⁻¹' s))) := by
  convert (d.open_source.preimage hf).isOpenMap_subtype_val _ (hr K d hd s) using 1
  ext x
  constructor
  · rintro ⟨⟨z,hz⟩,h,hx⟩
    change z = f x at hx
    subst z
    exact ⟨⟨x,hz⟩,h,rfl⟩
  · rintro ⟨⟨y,hy⟩,h,rfl⟩
    exact ⟨⟨_,hy⟩,h,rfl⟩

variable (Q : Space D)
lemma descendRays {k : ModelKind} {B : Manifold (n+1) k Q.Y}
    (R : RayField B)
    (hi : Coherent B Q.i (fun x => R (Q.i x)))
    (hj : Coherent B Q.j (fun x => R (Q.j x))) : IsContinuousRayField R := by
  intro K d hd s
  let t := (fun y : d.source =>
    Module.Ray.map (determinantCoordinates K d hd y) (R y.val)) ⁻¹' s
  have ho : IsOpen (Subtype.val '' t) := by
    rw [← Q.quotient.isCoinducing.isOpen_preimage,isOpen_sum_iff]
    exact ⟨openAlong (R := R) Q.left.continuous hi K d hd s,
      openAlong (R := R) Q.right.continuous hj K d hd s⟩
  have ht := ho.preimage (continuous_subtype_val (p := fun x => x ∈ d.source))
  rwa [preimage_image_eq _ Subtype.val_injective] at ht

lemma pasteDependent {F : Q.Y → Type u} (l : ∀ x, F (Q.i x)) (r : ∀ y, F (Q.j y))
    (h : ∀ x y, Q.i x = Q.j y → HEq (l x) (r y)) :
    ∃ g : ∀ z, F z, (∀ x, g (Q.i x) = l x) ∧ (∀ y, g (Q.j y) = r y) := by
  have point (z : Q.Y) : ∃ a : F z,
      (∀ x, Q.i x = z → HEq a (l x)) ∧ (∀ y, Q.j y = z → HEq a (r y)) := by
    rcases allSides Q z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨l x,fun t ht => by rw [Q.left.injective ht],fun y hy => h x y hy.symm⟩
    · exact ⟨r y,fun x hx => (h x y hx).symm,fun t ht => by rw [Q.right.injective ht]⟩
  choose g hg using point
  exact ⟨g,fun x => eq_of_heq ((hg _).1 x rfl),fun y => eq_of_heq ((hg _).2 y rfl)⟩

theorem pasteOrientation {k : ModelKind} {B : Manifold (n+1) k Q.Y}
    (o : Orientation D.M.smooth) (p : Orientation D.N.smooth)
    (hi : IsSmooth D.M.smooth B Q.i) (hj : IsSmooth D.N.smooth B Q.j)
    (L : ∀ x, TangentSpace D.M.smooth x ≃ₗ[ℝ] TangentSpace B (Q.i x))
    (R : ∀ y, TangentSpace D.N.smooth y ≃ₗ[ℝ] TangentSpace B (Q.j y))
    (hl : ∀ x, DifferentialData.IsDifferential D.M.smooth B Q.i x (L x).toLinearMap)
    (hr : ∀ y, DifferentialData.IsDifferential D.N.smooth B Q.j y (R y).toLinearMap)
    (h : ∀ a, HEq (pushed (T := B) (f := Q.i) o L (D.F.map a))
      (pushed (T := B) (f := Q.j) p R (D.G.map (D.h a)))) :
    ∃ q : Orientation B, signed o q Q.i false ∧ signed p q Q.j false := by
  obtain ⟨g,gl,gr⟩ := pasteDependent Q (F := DeterminantRay B)
    (pushed (T := B) (f := Q.i) o L) (pushed (T := B) (f := Q.j) p R)
    (fun x y e => by obtain ⟨a,rfl,rfl⟩ := (Q.meet x y).mp e; exact h a)
  have cont : IsContinuousRayField g := by
    apply descendRays Q
    · rw [funext gl]
      exact pushedCoherent o hi L hl
    · rw [funext gr]
      exact pushedCoherent p hj R hr
  exact ⟨⟨g,cont⟩, fun x => ⟨L x,hl x,(gl x).symm⟩,fun y => ⟨R y,hr y,(gr y).symm⟩⟩

end Orientation

section Alignment
open BoundaryOrientationData BoundaryOrientations OrientationProductData
  OrientationProducts DifferentialData

lemma faceNormal {M : Body.{u} (n+1)} {A : Closed.{u} n}
    (F : Face M A) (o : Orientation M.smooth) (a : Orientation A.smooth)
    (b : Orientation F.natural) (hb : DetData.IsBoundaryOrientation o b)
    (ha : signed a b F.incl false) (x : A.X) :
    ∃ i : TangentSpace A.smooth x →ₗ[ℝ] TangentSpace M.smooth (F.map x),
      IsDifferential A.smooth M.smooth F.map x i ∧
      ∀ v, IsOutward M.smooth (F.incl x) v →
      ∀ η, IsPositive (a.val x) η → IsPositive (o.val (F.map x)) (normalWedge i v η) := by
  obtain ⟨P,hP,hp⟩ := ha x
  obtain ⟨L,hL,_⟩ := differential_exists F.natural M.smooth Subtype.val F.induced.1 (F.incl x)
  refine ⟨L.comp P.toLinearMap,differential_comp_of_target_smooth
    A.smooth F.natural M.smooth F.incl Subtype.val F.induced.1 x _ L hP hL,?_⟩
  intro v hv η hη
  have pos := (positive_map_iff (determinantMap (W := TangentSpace F.natural (F.incl x)) n P) (a.val x) η).mpr hη
  rw [hp] at pos
  have h := (hb.2 (F.incl x) L hL v hv _).mp pos
  have e := normalWedge_source_equiv (V := TangentSpace M.smooth (F.map x)) (Y := TangentSpace F.natural (F.incl x)) (W := TangentSpace A.smooth x) L P.symm v η
  exact (congrArg (IsPositive (o.val (F.map x))) e).mp h

lemma faceSmooth {M : Body.{u} (n+1)} {A : Closed.{u} n} (F : Face M A) :
    IsSmooth A.smooth M.smooth F.map :=
  manifoldContDiff_comp _ _ _ _ F.natural.smoothStructure.property.1.1
    F.incl Subtype.val F.embedding.1 F.induced.1

lemma sameDerivative {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {m : ℕ} {a b : ModelKind} (S : Manifold n a X) (T : Manifold m b Y)
    (K : ∀ y, TangentSpace T y ≃ₗ[ℝ] E m) {f g : X → Y} (e : f = g)
    (hf : IsSmooth S T f) (x : X)
    {L : TangentSpace S x →ₗ[ℝ] TangentSpace T (f x)}
    {R : TangentSpace S x →ₗ[ℝ] TangentSpace T (g x)}
    (l : IsDifferential S T f x L) (r : IsDifferential S T g x R) :
    (K (f x)).toLinearMap.comp L = (K (g x)).toLinearMap.comp R := by
  subst g
  rw [(differential_exists S T f hf x).unique l r]

private lemma cancelRay {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℝ X] [Module ℝ Y] [Module ℝ Z] (K : Z ≃ₗ[ℝ] E n)
    (L : X ≃ₗ[ℝ] Z) (R : Y ≃ₗ[ℝ] Z) (o : Module.Ray ℝ (⋀[ℝ]^n X))
    (p : Module.Ray ℝ (⋀[ℝ]^n Y))
    (h : Module.Ray.map (determinantMap n (L.trans K)) o =
         Module.Ray.map (determinantMap n (R.trans K)) p) :
    HEq (Module.Ray.map (determinantMap n L) o) (Module.Ray.map (determinantMap n R) p) := by
  rw [determinantMap_trans,determinantMap_trans,rayMap_trans,rayMap_trans] at h
  exact heq_of_eq ((Module.Ray.map (determinantMap n K)).injective h)

lemma unframe {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {a b c : ModelKind} {S : Manifold n a X} {T : Manifold n b Y} {U : Manifold n c Z}
    {x : X} {y : Y} {z w : Z} (e : z = w)
    (K : ∀ t, TangentSpace U t ≃ₗ[ℝ] E n)
    (L : TangentSpace S x ≃ₗ[ℝ] TangentSpace U z)
    (R : TangentSpace T y ≃ₗ[ℝ] TangentSpace U w)
    (o : DeterminantRay S x) (p : DeterminantRay T y)
    (h : Module.Ray.map (determinantMap n (L.trans (K z))) o =
         Module.Ray.map (determinantMap n (R.trans (K w))) p) :
    HEq (Module.Ray.map (determinantMap (W := TangentSpace U z) n L) o) (Module.Ray.map (determinantMap (W := TangentSpace U w) n R) p) := by
  subst w
  have hc := cancelRay (X := TangentSpace S x) (Y := TangentSpace T y) (Z := TangentSpace U z) (K z) L R o p
  exact hc h

variable (Q : Space D) {k : ModelKind} {B : Manifold (n+1) k Q.Y}

def Opposite (L : ∀ x, TangentSpace D.M.smooth x ≃ₗ[ℝ] TangentSpace B (Q.i x))
    (R : ∀ y, TangentSpace D.N.smooth y ≃ₗ[ℝ] TangentSpace B (Q.j y)) : Prop :=
  ∀ (K : ∀ z, TangentSpace B z ≃ₗ[ℝ] E (n+1)) (x : D.A.X),
    ∃ v w, IsOutward D.M.smooth (D.F.incl x) v ∧
      IsOutward D.N.smooth (D.G.incl (D.h x)) w ∧
      K (Q.i (D.F.map x)) (L _ v) = -K (Q.j (D.G.map (D.h x))) (R _ w)

set_option maxHeartbeats 350000 in
theorem alignment (o : Orientation D.M.smooth) (p : Orientation D.N.smooth)
    (hi : IsSmooth D.M.smooth B Q.i) (hj : IsSmooth D.N.smooth B Q.j)
    (L : ∀ x, TangentSpace D.M.smooth x ≃ₗ[ℝ] TangentSpace B (Q.i x))
    (R : ∀ y, TangentSpace D.N.smooth y ≃ₗ[ℝ] TangentSpace B (Q.j y))
    (hl : ∀ x, IsDifferential D.M.smooth B Q.i x (L x).toLinearMap)
    (hr : ∀ y, IsDifferential D.N.smooth B Q.j y (R y).toLinearMap)
    (opp : Opposite Q (B := B) L R) (h : reverses D o p) :
    ∃ q : Orientation B, signed o q Q.i false ∧ signed p q Q.j false := by
  apply pasteOrientation Q o p hi hj L R hl hr
  obtain ⟨a,b,u,v,hu,hv,ha,hb,rev⟩ := h
  intro x
  let K (z : Q.Y) : TangentSpace B z ≃ₗ[ℝ] E (n+1) := by
    let hx := B.smoothStructure.property.1.1 z
    exact coordinateDerivationEquiv B z hx.choose hx.choose_spec.1 hx.choose_spec.2
  obtain ⟨s,t,hs,ht,hn⟩ := opp K x
  obtain ⟨i,di,pi⟩ := faceNormal D.F o a u hu ha x
  obtain ⟨j,dj,pj⟩ := faceNormal D.G p b v hv hb (D.h x)
  obtain ⟨H,dH,hH⟩ := rev x
  have eq : Q.i ∘ D.F.map = Q.j ∘ D.G.map ∘ D.h :=
    funext fun y => (Q.meet _ _).mpr ⟨y,rfl,rfl⟩
  have de := differential_comp_of_target_smooth D.A.smooth D.M.smooth B
    D.F.map Q.i hi x i _ di (hl _)
  have dg := differential_comp_of_target_smooth D.A.smooth D.B.smooth D.N.smooth
    D.h D.G.map (faceSmooth D.G) x H.toLinearMap j dH dj
  have dh := differential_comp_of_target_smooth D.A.smooth D.N.smooth B
    (D.G.map ∘ D.h) Q.j hj x _ _ dg (hr _)
  have htang := sameDerivative D.A.smooth B K eq
    (manifoldContDiff_comp _ _ _ _ D.M.smooth.smoothStructure.property.1.1
      D.F.map Q.i (faceSmooth D.F) hi) x de dh
  let X := D.F.map x
  let Y := D.G.map (D.h x)
  have hsigned := seamSign (A := TangentSpace D.A.smooth x)
    (B := TangentSpace D.B.smooth (D.h x))
    (V := TangentSpace D.M.smooth X) (W := TangentSpace D.N.smooth Y)
    (Z := E (n+1)) i j H ((L X).trans (K (Q.i X))) ((R Y).trans (K (Q.j Y)))
    s t (a.val x) (b.val (D.h x)) (o.val X) (p.val Y)
  have hu' := unframe (S := D.M.smooth) (T := D.N.smooth) (U := B)
    (x := X) (y := Y) (congrFun eq x) K (L X) (R Y) (o.val X) (p.val Y)
  apply hu'
  apply hsigned
  · exact pi s hs
  · exact pj t ht
  · exact hH
  · exact hn
  · exact htang

end Alignment

section Normal
open BoundaryOrientationData DifferentialData Filter

lemma slopeNonpos {f : ℝ → ℝ} {v : ℝ} (hd : HasDerivWithinAt f v (Ici 0) 0)
    (h : ∀ᶠ t in 𝓝[Ici (0:ℝ)] 0, f t ≤ f 0) : v ≤ 0 := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ Ici 0 \ {0} from
      fun t ht => ⟨mem_Ici.mpr (le_of_lt (mem_Ioi.mp ht)),ne_of_gt (mem_Ioi.mp ht)⟩))
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,h.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)]
    with t ht he
  simp only [slope_def_field,sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (le_of_lt ht)

lemma forwardOfNotOut {X : Type u} [TopologicalSpace X] {a : ModelKind}
    (S : Manifold (n+1) a X) (p : boundary S) (v : TangentSpace S p.val)
    (h : ¬IsOutward S p v) : ∃ c, TangentData.CurveRepresentsDerivation S p.val .forward c v := by
  cases a with
  | euclidean => exact (show False from (intrinsicBoundary_euclidean S).subset p.property).elim
  | halfSpace =>
    obtain ⟨d,hd,hp⟩ := S.smoothStructure.property.1.1 p.val
    have H := coordinateDerivationEquiv_isChartCoordinates S p.val d hd hp
    apply (boundary_curve_cones S p d hd hp _ H .forward v).mpr
    apply le_of_not_gt
    intro he
    apply h
    have heq := (coordinateDerivationEquiv S p.val d hd hp).map_neg v
    exact ⟨d,hd,hp,_,H,(neg_pos.mpr he).trans_eq (congrFun heq.symm (Fin.last n))⟩

lemma outOfSign {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z] {a b : ModelKind}
    (S : Manifold (n+1) a X) (T : Manifold (n+1) b Z) (p : boundary S) (f : X → Z)
    (hf : IsSmooth S T f) (v : TangentSpace S p.val)
    (L : TangentSpace S p.val ≃ₗ[ℝ] TangentSpace T (f p.val))
    (hL : IsDifferential S T f p.val L.toLinearMap)
    (d : ModelData.ModelChart (n+1) b Z) (hd : d ∈ T.smoothStructure.val)
    (hp : f p.val ∈ d.source)
    (h : (0 < coordinateDerivationEquiv T (f p.val) d hd hp (L v) 0 ∧
      ∀ z ∈ d.source, z ∈ range f → (d z).val 0 ≤ (d (f p.val)).val 0) ∨
      (coordinateDerivationEquiv T (f p.val) d hd hp (L v) 0 < 0 ∧
      ∀ z ∈ d.source, z ∈ range f → (d (f p.val)).val 0 ≤ (d z).val 0)) :
    IsOutward S p v := by
  by_contra hn
  obtain ⟨c,hc⟩ := forwardOfNotOut S p v hn
  have ht := differential_curve S T f hf _ _ hL .forward c v hc
  let g := fun t => (d (f (c t))).val 0
  have hg : HasDerivWithinAt g (coordinateDerivationEquiv T (f p.val) d hd hp (L v) 0)
      (Ici 0) 0 :=
    ht.2 (coordinateGerm T _ d hd hp 0) (fun y => (d y).val 0) rfl
  have hz : ∀ᶠ t in 𝓝[Ici (0:ℝ)] 0, f (c t) ∈ d.source :=
    ht.1.2.1.eventually (d.open_source.eventually_mem (by rw [ht.1.1]; exact hp))
  have e : g 0 = (d (f p.val)).val 0 := by unfold g; rw [hc.1.1]
  rcases h with ⟨hpos,hm⟩|⟨hneg,hm⟩
  · apply (not_le_of_gt hpos)
    apply slopeNonpos hg
    rw [e]
    exact hz.mono fun _ he => hm _ he ⟨_,rfl⟩
  · apply (not_le_of_gt (neg_pos.mpr hneg))
    apply slopeNonpos hg.neg
    filter_upwards [hz] with t he
    exact neg_le_neg (e.trans_le (hm _ he ⟨_,rfl⟩))

variable (Q : Space D) {B : Manifold (n+1) .halfSpace Q.Y}
theorem oppositeNormals (sub : {d | Good Q d} ⊆ B.smoothStructure.val)
    (hi : IsSmooth D.M.smooth B Q.i) (hj : IsSmooth D.N.smooth B Q.j)
    (L : ∀ x, TangentSpace D.M.smooth x ≃ₗ[ℝ] TangentSpace B (Q.i x))
    (R : ∀ y, TangentSpace D.N.smooth y ≃ₗ[ℝ] TangentSpace B (Q.j y))
    (hl : ∀ x, IsDifferential D.M.smooth B Q.i x (L x).toLinearMap)
    (hr : ∀ y, IsDifferential D.N.smooth B Q.j y (R y).toLinearMap) :
    Opposite Q (B := B) L R := by
  intro K x
  let X := D.F.map x
  let Y := D.G.map (D.h x)
  have eq : Q.i X = Q.j Y := (Q.meet _ _).mpr ⟨x,rfl,rfl⟩
  obtain ⟨d,gd,hz,b,hb⟩ := centralChart Q (l D (zL D x))
  have hd := sub gd
  have e : Q.seam (l D (zL D x)) = Q.i X :=
    (congrFun (same Q) _).symm.trans ((seamL (toMaps Q) _).trans
      (congrArg Q.i (baseL D x)))
  rw [e] at hz
  have hw : Q.j Y ∈ d.source := eq ▸ hz
  have h0 : (d (Q.i X)).val 0 = b :=
    le_antisymm ((hb _ hz).1 ⟨_,rfl⟩) ((hb _ hz).2 ⟨_,eq.symm⟩)
  let U (z : Q.Y) (h : z ∈ d.source) :=
    (coordinateDerivationEquiv B z d hd h).symm.trans (K z)
  let A := U (Q.i X) hz
  let C := U (Q.j Y) hw
  have sameUC : A = C := by
    have h : ∀ z (hz' : z ∈ d.source), z = Q.i X → U z hz' = A := by
      rintro _ _ rfl
      rfl
    exact (h _ hw eq.symm).symm
  let a : E (n+1) := fun _ => 1
  let v := (L X).symm ((coordinateDerivationEquiv B (Q.i X) d hd hz).symm a)
  let w := (R Y).symm ((coordinateDerivationEquiv B (Q.j Y) d hd hw).symm (-a))
  have ev := (L X).apply_symm_apply ((coordinateDerivationEquiv B (Q.i X) d hd hz).symm a)
  have ew := (R Y).apply_symm_apply ((coordinateDerivationEquiv B (Q.j Y) d hd hw).symm (-a))
  refine ⟨v,w,?_,?_,?_⟩
  · apply outOfSign D.M.smooth B (D.F.incl x) Q.i hi v (L X) (hl X) d hd hz
    left
    refine ⟨?_,?_⟩
    · have h := congrArg (coordinateDerivationEquiv B (Q.i X) d hd hz) ev
      exact (show (0 : ℝ) < a 0 from zero_lt_one).trans_eq
        (congrFun (h.trans (LinearEquiv.apply_symm_apply _ _)).symm 0)
    · exact fun z h r => ((hb z h).1 r).trans_eq h0.symm
  · apply outOfSign D.N.smooth B (D.G.incl (D.h x)) Q.j hj w (R Y) (hr Y) d hd hw
    right
    refine ⟨?_,?_⟩
    · have h := congrArg (coordinateDerivationEquiv B (Q.j Y) d hd hw) ew
      exact (congrFun (h.trans (LinearEquiv.apply_symm_apply _ _)) 0).trans_lt
        (neg_lt_zero.mpr (show (0 : ℝ) < a 0 from zero_lt_one))
    · rw [eq] at h0
      exact fun z h r => h0.trans_le ((hb z h).2 r)
  · have t : A a = -(C (-a)) := by rw [sameUC, map_neg, neg_neg]
    exact (congrArg (K (Q.i X)) ev).trans (t.trans
      (congrArg Neg.neg (congrArg (K (Q.j Y)) ew.symm)))

end Normal

section Reduce
open DifferentialData
lemma embeddingEquiv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {a b : ModelKind} (S : Manifold n a X) (T : Manifold n b Y)
    (f : X → Y) (hf : IsSmoothEmbedding S T f) (x : X) :
    ∃ L : TangentSpace S x ≃ₗ[ℝ] TangentSpace T (f x),
      IsDifferential S T f x L.toLinearMap := by
  obtain ⟨P,hP,_⟩ := differential_exists S T f hf.1 x
  have h := (MapClasses.smooth_tangent_invariants S T f hf.1 x P hP).2.1.mp (hf.2.2.1 x)
  have := (tangent_dimension S x).1
  have := (tangent_dimension T (f x)).1
  have eq := (tangent_dimension S x).2.trans (tangent_dimension T (f x)).2.symm
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (V := TangentSpace S x) (V₂ := TangentSpace T (f x)) eq (f := P)).mp h
  exact ⟨LinearEquiv.ofBijective P ⟨h,sur⟩,hP⟩

theorem extendOrientation (Q : Space D) {B : Manifold (n+1) .halfSpace Q.Y}
    (sub : {d | Good Q d} ⊆ B.smoothStructure.val)
    (hi : IsSmoothEmbedding D.M.smooth B Q.i) (hj : IsSmoothEmbedding D.N.smooth B Q.j)
    (o : Orientation D.M.smooth) (p : Orientation D.N.smooth) (h : reverses D o p) :
    ∃ q : Orientation B, signed o q Q.i false ∧ signed p q Q.j false := by
  choose L hl using embeddingEquiv _ _ _ hi
  choose R hr using embeddingEquiv _ _ _ hj
  have opp := oppositeNormals Q sub hi.1 hj.1 L R hl hr
  exact alignment Q o p hi.1 hj.1 L R hl hr opp h

def InclusionGoal : Prop :=
  ∀ {n : ℕ} (D : Input.{u} n) (Q : Space D) (B : Manifold (n+1) .halfSpace Q.Y),
    {d | Good Q d} ⊆ B.smoothStructure.val →
    (∀ x, matchesAt (charts D.M.smooth) (charts B) Q.i x) →
    (∀ y, matchesAt (charts D.N.smooth) (charts B) Q.j y) →
    IsSmoothEmbedding D.M.smooth B Q.i ∧ IsSmoothEmbedding D.N.smooth B Q.j

theorem glueOfInclusions (h : InclusionGoal.{u}) : glueType.{u} := by
  intro n D Q
  obtain ⟨B,sub,bd,l,r,s⟩ := gluedAtlas Q
  obtain ⟨hi,hj⟩ := h D Q B sub l r
  exact ⟨.halfSpace,B,hi,hj,fun x _ => l x,fun y _ => r y,s,bd,
    extendOrientation Q sub hi hj⟩

end Reduce

theorem glue : glueType.{u} := by
  apply glueOfInclusions
  intro n D Q B _ hl hr
  exact ⟨embeddingOfMatches Q.left (smoothOfMatches Q.left.continuous hl) hl,
    embeddingOfMatches Q.right (smoothOfMatches Q.right.continuous hr) hr⟩

end JointTopology.DGlue
