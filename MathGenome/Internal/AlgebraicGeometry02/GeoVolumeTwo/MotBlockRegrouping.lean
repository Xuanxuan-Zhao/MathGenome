import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotBlockRegrouping
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotBlockProductCalculation

/-!
# Regrouping the diagram of block operations

For an elementary listing B and the reindexing functor R, fix A to be
the list of all output atoms. Every map B ⟶ R X factors as a fixed
η : B ⟶ R A followed by R applied to an arrow A ⟶ X natural in X.
For each factorization through R D, the corresponding lift A ⟶ D
gives a morphism from this chosen factorization to the given one.
We realize its two triangles as a homotopy on the path comma category.

Objectwise descent and assembly then give the left extension with the
specified legs. The product criterion converts the right extension into
the product test. The product calculation carries this test across
reindexing, with the projections of the regrouped list.
-/

open CategoryTheory MonoidalCategory Opposite MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based.Blocks.Repartition
section Listings

variable {n m : ℕ}
abbrev L (n : ℕ) := Listing (⟨n⟩ : PointedArity.{u+2})

/-- Every operation out of an elementary list factors through the reindexed list
of all atoms. The chosen second map is natural in the target list. -/
lemma factor (a : (⟨n⟩ : PointedArity.{u+2}) ⟶ ⟨m⟩) (B : L.{u} n)
    (h : elementary n (nerveEquiv.symm B)) :
    ∃ (η : B ⟶ (reindex a).obj (atoms _))
      (s : ∀ X : L.{u} m, (B ⟶ (reindex a).obj X) → (atoms _ ⟶ X)),
      (∀ X f, η ≫ (reindex a).map (s X f) = f) ∧
      ∀ X Y (f : B ⟶ (reindex a).obj X) (g : X ⟶ Y),
        s X f ≫ g = s Y (f ≫ (reindex a).map g) := by
  obtain ⟨i,q,hi⟩ := Regroup.elementary_retract B h
  let R := reindex a
  -- The quotient with every block live groups the input atoms. Precomposing
  -- with i gives the requested operation even when B omits some inputs.
  let η := i ≫ Regroup.quotient (R.obj (atoms _)) Set.univ
  let s (X : L.{u} m) (f : B ⟶ R.obj X) :=
    Regroup.quotient X ((q ≫ f).run Set.univ)
  refine ⟨η,s,?_,?_⟩
  · intro X f
    have e : ((reindex a).map (s X f)).run Set.univ = (q ≫ f).run Set.univ :=
      Regroup.quotient_top X _
    unfold η
    rw [Category.assoc,Regroup.quotient_comp,e,Regroup.quotient_unique,
      ← Category.assoc,hi,Category.id_comp]
  · intro X Y f g
    exact Regroup.quotient_comp X _ g

end Listings

/-! Families of arrows with a fixed source in an ordinary nerve. -/

section Families
open GeoVolumeTwo.MotMappingCore Pointwise.Comparison SSet
open GeoVolumeTwo.Mot.MappingCore
variable {I : Type u} [Category.{0} I] {T : SSet.{u}}
namespace FixSource
variable {B : I} (d : T ⟶ nerve I)
  (v : ∀ t : Vertex T, B ⟶ nerveEquiv (d.app _ t))
  (h : ∀ (x y : Vertex T) (e : T.Edge x y), v x ≫ nerve.homEquiv (e.map d) = v y)

set_option backward.isDefEq.respectTransparency false

open Regroup (vAt node_at eAt edge_at)

def branch {n : ℕ} (z : T _⦋n⦌) (i : Fin (n+1)) : B ⟶ (d.app _ z).obj i :=
  v (vAt z i) ≫ eqToHom (node_at d z i)

include h
lemma branch_comp {n : ℕ} (z : T _⦋n⦌) (i j : Fin (n+1)) (g : i ⟶ j) :
    branch d v z i ≫ (d.app _ z).map g = branch d v z j := by
  have w : v (vAt z i) ≫ Regroup.edgeHom d (eAt (l := op ⦋n⦌) z g) = v (vAt z j) :=
    h _ _ _
  rw [edge_at] at w
  unfold branch
  rw [← w]
  simp only [Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id]

def chain {n : ℕ} (z : T _⦋n⦌) : ComposableArrows (CategoryTheory.Under B) n :=
  (d.app _ z).toUnder B (branch d v z) (branch_comp d v h z _ _)

omit h in
lemma object_eq {x y : Vertex T} (e : x = y) {D D' : I}
    (p : nerveEquiv (d.app _ x) = D) (q : nerveEquiv (d.app _ y) = D') :
    CategoryTheory.Under.mk (v x ≫ eqToHom p) = CategoryTheory.Under.mk (v y ≫ eqToHom q) := by
  subst y D D'
  rfl

def throughUnder : T ⟶ nerve (CategoryTheory.Under B) where
  app n := ↾fun z => chain d v h (n := n.unop.len) z
  naturality := by
    rintro ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ α
    apply ConcreteCategory.hom_ext
    intro z
    change chain d v h (n := m) (T.map α z) = (nerve _).map α (chain d v h z)
    refine CategoryTheory.Functor.ext (fun i => ?_) ?_
    · exact object_eq d v (Regroup.vAt_map α z i)
        (node_at d (T.map α z) i) (node_at d z (α.unop.toOrderHom i))
    · intro i j f
      apply CategoryTheory.Under.UnderMorphism.ext
      rw [CategoryTheory.Under.comp_right, CategoryTheory.Under.comp_right,
        CategoryTheory.Under.eqToHom_right, CategoryTheory.Under.eqToHom_right]
      exact Functor.congr_hom (d.naturality_apply α z) f

lemma chain_vertex (x : Vertex T) :
    (throughUnder d v h).app _ x = nerveEquiv.symm (CategoryTheory.Under.mk (v x)) := by
  apply ComposableArrows.ext₀
  have w := object_eq d v (Regroup.vAt_zero x 0) (node_at d x 0) rfl
  rw [eqToHom_refl,Category.comp_id] at w
  exact w

omit h in
lemma edge_read (p : T ⟶ Arr (nerve I)) (x : Vertex T) :
    Relations.component p x = Regroup.line p x := by
  change _ = (uncurry p).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),T.σ 0 x)
  rw [Relations.component,← SSet.const_comp,uncurry_natural_left]
  have t : T.σ 0 x = T.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x := by
    change T.map (SimplexCategory.σ 0).op x = _
    rw [Subsingleton.elim (SimplexCategory.σ 0) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)]
  rw [t]
  rfl

omit h in
private lemma unique (B : I) (p q : T ⟶ Arr (nerve I))
    (s : p ≫ src _ = SSet.const (nerveEquiv.symm B))
    (s' : q ≫ src _ = SSet.const (nerveEquiv.symm B))
    (t : p ≫ tgt _ = q ≫ tgt _)
    (c : ∀ x : Vertex T, Relations.component p x = Relations.component q x) : p = q := by
  refine Regroup.path_ext s t s' rfl ?_
  intro x
  exact (edge_read p x).symm.trans ((c x).trans (edge_read q x))

end FixSource

/-- A family from B is specified by compatible arrows at all vertices.
The simplicial realization factors through the nerve of the category under B. -/
theorem incoming (B : I) (d : T ⟶ nerve I)
    (v : ∀ t : Vertex T, B ⟶ nerveEquiv (d.app _ t))
    (h : ∀ (x y : Vertex T) (e : T.Edge x y), v x ≫ nerve.homEquiv (e.map d) = v y) :
    ∃! p : T ⟶ Arr (nerve I), p ≫ src _ = SSet.const (nerveEquiv.symm B) ∧
      p ≫ tgt _ = d ∧ ∀ x : Vertex T, Relations.component p x = (nerve.edgeMk (v x)).edge := by
  let u := FixSource.throughUnder d v h
  let p := u ≫ Regroup.arrowFamily (CategoryTheory.Under.forgetCone B).π
  have a : p ≫ src _ = SSet.const (nerveEquiv.symm B) := by
    unfold p
    rw [src,Category.assoc,Regroup.family_source]
    ext l c
    apply Functor.hext
    · intro; rfl
    · intros; rfl
  have b : p ≫ tgt _ = d := by
    unfold p
    rw [tgt,Category.assoc,Regroup.family_target]
    rfl
  have value (x : Vertex T) : Relations.component p x = (nerve.edgeMk (v x)).edge := by
    unfold p u
    rw [FixSource.edge_read,Regroup.line_pre,Regroup.family_line,FixSource.chain_vertex]
    rfl
  exact ⟨p, ⟨a,b,value⟩, fun q hq =>
    FixSource.unique B q p hq.1 a (hq.2.1.trans b.symm)
      (fun x => (hq.2.2 x).trans (value x).symm)⟩

open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingPointwise
open Pointwise Pointwise.Comparison SSet

set_option backward.isDefEq.respectTransparency false in
theorem readIncoming (B : I) (d : T ⟶ nerve I) (p : T ⟶ Arr (nerve I))
    (l : p ≫ src _ = SSet.const (nerveEquiv.symm B)) (r : p ≫ tgt _ = d) :
    ∃ v : ∀ t : Vertex T, B ⟶ nerveEquiv (d.app _ t),
      (∀ x : Vertex T, Relations.component p x = (nerve.edgeMk (v x)).edge) ∧
      ∀ (x y : Vertex T) (e : T.Edge x y), v x ≫ nerve.homEquiv (e.map d) = v y := by
  let F := Regroup.cells p l r
  refine ⟨F.app, fun x => (FixSource.edge_read p x).trans (Regroup.cells_line p l r x).symm, ?_⟩
  intro x y e
  have hi : Regroup.edgeHom (SSet.const (X := T) (nerveEquiv.symm B)) e = 𝟙 B := by
    apply Regroup.mk_inj
    exact (Regroup.edge_raw _ e).trans (nerve.σ_zero_nerveEquiv_symm B)
  have hn := F.nat e
  rw [hi] at hn
  exact hn.symm.trans (Category.id_comp (F.app y))

end Families

open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.MappingUniversal
open GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingExistence SSet
open GeoVolumeTwo.MotKan GeoVolumeTwo.MotMappingPointwise
open Pointwise Pointwise.Comparison Family
open GeoVolumeTwo.MotYonedaFree GeoVolumeTwo.MotYonedaFree.Transport
open GeoVolumeTwo.MotYonedaFree.Interchange
open GeoVolumeTwo.MotYonedaFree.Contraction
open GeoVolumeTwo.MotYonedaFree.Restriction

open Border
set_option maxHeartbeats 600000

/-! Passing from comparison maps to pointwise extensions. -/

section Transfer
variable {D E C J F : SSet.{u}}

/-- Test the weighted colimit on each object of the smaller diagram.
The triangles use exactly the legs of the proposed cocone. -/
def ComparisonAt (x : Vertex C) (f : J ⟶ C) (y : Vertex C) (e : J ⟶ Arr C) : Prop :=
  ∀ (q : Evaluated x f ⟶ mappingSpace x y) (t : Evaluated x f ⟶ Tri C),
    t ≫ edgeRestriction _ 2 = leg (SSet.const x) f →
    t ≫ edgeRestriction _ 0 = MappingUniversal.base _ _ ≫ e →
    t ≫ edgeRestriction _ 1 = q ≫ forgetEndpoints _ _ → WeakEquivalence q

lemma transfer [C.Quasicategory] [E.Quasicategory]
    (i : D ⟶ C) (p : C ⟶ E) (hp : PointwiseExtension i p)
    (f : J ⟶ C) (y : Vertex C) (e : J ⟶ Arr C)
    (l : e ≫ src _ = f) (r : e ≫ tgt _ = SSet.const y)
    (h : ∀ a : Vertex D, ComparisonAt (i.app _ a) f y e) :
    ∃ d : Vertex (Mot.cocones (f ≫ p)), d.val.1 = p.app _ y ∧
      Mot.legs _ d = e ≫ act p ∧ IsColimit _ d := by
  obtain ⟨c,hc,he⟩ := realizeCocone f y e l r
  obtain ⟨M⟩ := comparison i f c
  have all (a : Vertex D) : WeakEquivalence (M.component a) := by
    have k := h a
    rw [← hc,← he] at k
    obtain ⟨t,u,v,w⟩ := M.componentTriangles a
    exact k _ t u v w
  have test := objectDescentOfStep Transformations.relativeStep i f c M all (i ≫ p)
  have ht : RestrictionTest M.restrict ((objects i c.val.1 ≫ i) ≫ p) := by
    rw [Category.assoc]; exact test
  obtain ⟨d,w,hd⟩ := imageOfTests i f p hp c M ht (assembly i p hp f)
  exact ⟨d,w.1.trans (congrArg (p.app _) hc),by rw [legsImage w,he],hd⟩

theorem changeIndex [C.Quasicategory] [E.Quasicategory]
    (i : D ⟶ C) (j : J ⟶ F) (R : F ⟶ C) (p : C ⟶ E) (hp : PointwiseExtension i p)
    (h : ∀ (y : Vertex F) (b : Vertex D), ComparisonAt (i.app _ b) ((objects j y ≫ j) ≫ R)
      (R.app _ y) (arrows j y ≫ act R)) :
    PointwiseExtension j (R ≫ p) := by
  intro y
  have s : arrows j y ≫ src _ = objects j y ≫ j := (endsOf (𝟙 (elements j y))).1
  have t : arrows j y ≫ tgt _ = SSet.const y :=
    (endsOf (𝟙 (elements j y))).2.trans (comp_const _ _)
  have result := transfer i p hp _ _ _
    (by rw [src,ev]; exact congrArg (· ≫ R) s)
    (by rw [tgt,ev,show arrows j y ≫ evalAt F 1 1 = _ from t,const_comp]) (h y)
  rw [Category.assoc (objects j y ≫ j),actComp] at result
  exact result

lemma partFull (P : Vertex C → Prop) : FullOnVertices (fullPart C P).ι := by
  intro T p hp
  refine ⟨intoPart p (P := P) ?_,rfl⟩
  intro x
  obtain ⟨a,h⟩ := hp x
  rw [← h]
  exact onPart a

end Transfer

/-! Deformations in the two path comma categories. -/

section
variable {A C T U : SSet.{u}}

/-- A deformation to a section suffices for testing weak equivalences against Kan complexes. -/
lemma weakViaSection (q : T ⟶ U) (r : U ⟶ T) (hr : r ≫ q = 𝟙 U)
    (H : T ⟶ Arr T) (hs : H ≫ src _ = q ≫ r) (ht : H ≫ tgt _ = 𝟙 T) :
    WeakEquivalence q := by
  apply (testsWeak _).mp
  intro K _
  refine Function.bijective_iff_has_inverse.mpr ⟨pull r K,?_,?_⟩
  · intro z
    induction z using Quot.inductionOn with
    | _ d => exact congrArg (Quot.mk _) (show r ≫ q ≫ d = d by rw [← Category.assoc,hr,Category.id_comp])
  · intro z
    induction z using Quot.inductionOn with
    | _ d =>
      apply Quot.sound
      refine ⟨(β_ _ _).hom ≫ uncurry H ≫ d,?_,?_⟩
      · exact congrArg (· ≫ d) ((end_uncurry H 0).trans hs)
      · exact congrArg (· ≫ d) ((end_uncurry H 1).trans ht)

/-- A triangle over the base gives an arrow in the slice. -/
lemma moveSource {i : A ⟶ C} {x : Vertex C} (a b : T ⟶ elements i x)
    (d : T ⟶ Arr A) (hs : d ≫ src _ = a ≫ objects i x) (ht : d ≫ tgt _ = b ≫ objects i x)
    (t : T ⟶ Tri C) (l : t ≫ edgeRestriction _ 2 = d ≫ act i)
    (r : t ≫ edgeRestriction _ 0 = b ≫ arrows i x)
    (m : t ≫ edgeRestriction _ 1 = a ≫ arrows i x) :
    ∃ H : T ⟶ Arr (elements i x), H ≫ act (objects i x) = d ∧
      H ≫ src _ = a ∧ H ≫ tgt _ = b := by
  obtain ⟨w,w₀,w₁⟩ := Square.glue (deg 1 (a ≫ arrows i x)) t
    ((degId 1 _ 1 (.inl rfl)).trans m.symm)
  obtain ⟨H,hb,hl⟩ := bundle (f := i) (g := SSet.const x) d w
    (by rw [← Square.left,w₁,l])
    (by
      rw [← Square.right,w₀,deg1 _ x ((endsOf a).2.trans (comp_const _ _)),constantArrow])
  refine ⟨H,hb,over_ext ?_ ?_,over_ext ?_ ?_⟩
  · erw [src,← ev,hb]; exact hs
  · erw [src,← ev,hl,← Square.bottom,w₀,degId 1 _ 2 (.inr rfl)]
    rfl
  · erw [tgt,← ev,hb]; exact ht
  · erw [tgt,← ev,hl,← Square.top,w₁,r]; rfl

/-- The opposite triangle changes the target of a map with fixed source. -/
lemma moveTarget {f : A ⟶ C} {x : Vertex C} (a b : T ⟶ Evaluated x f)
    (d : T ⟶ Arr A) (hs : d ≫ src _ = a ≫ MappingUniversal.base _ _)
    (ht : d ≫ tgt _ = b ≫ MappingUniversal.base _ _)
    (t : T ⟶ Tri C) (l : t ≫ edgeRestriction _ 2 = a ≫ leg _ _)
    (r : t ≫ edgeRestriction _ 0 = d ≫ act f)
    (m : t ≫ edgeRestriction _ 1 = b ≫ leg _ _) :
    ∃ H : T ⟶ Arr (Evaluated x f), H ≫ src _ = a ∧ H ≫ tgt _ = b := by
  obtain ⟨w,w₀,w₁⟩ := Square.glue t (deg 0 (b ≫ leg _ _))
    (m.trans (degId 0 _ 1 (.inr rfl)).symm)
  obtain ⟨H,hb,hl⟩ := bundle (f := SSet.const x) (g := f) d w
    (by rw [← Square.left,w₁,deg0 _ x ((endsOf b).1.trans (comp_const _ _)),constantArrow])
    (by rw [← Square.right,w₀,r])
  refine ⟨H,over_ext ?_ ?_,over_ext ?_ ?_⟩
  · erw [src,← ev,hb]; exact hs
  · erw [src,← ev,hl,← Square.bottom,w₀,l]; rfl
  · erw [tgt,← ev,hb]; exact ht
  · erw [tgt,← ev,hl,← Square.top,w₁,degId 0 _ 0 (.inl rfl)]; rfl

lemma liftInside (i : A ⟶ C) [Mono i] (hi : FullOnVertices i)
    (f g : T ⟶ A) (p : T ⟶ Arr C) (l : p ≫ src _ = f ≫ i) (r : p ≫ tgt _ = g ≫ i) :
    ∃ d : T ⟶ Arr A, d ≫ src _ = f ∧ d ≫ tgt _ = g ∧ d ≫ act i = p := by
  have hv (z : Vertex (Δ[1] ⊗ T)) : (uncurry p).app _ z ∈ Set.range (i.app _) := by
    obtain ⟨v,t⟩ := z
    obtain ⟨k,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    have e : (MappingCore.atEnd k T).app _ t = (stdSimplex.obj₀Equiv.symm k,t) := by
      refine Prod.ext ?_ rfl
      change (SSet.const (X := T) (stdSimplex.const 1 k _)).app _ t = _
      rw [constVertex]; rfl
    rw [← e,← ConcreteCategory.comp_apply,← NatTrans.comp_app,end_uncurry]
    fin_cases k
    · exact ⟨f.app _ t,ConcreteCategory.congr_hom (NatTrans.congr_app l.symm _) t⟩
    · exact ⟨g.app _ t,ConcreteCategory.congr_hom (NatTrans.congr_app r.symm _) t⟩
  obtain ⟨q,hq⟩ := hi _ _ hv
  have e : curry q ≫ act i = p := by rw [act,← curry_natural_right,hq,curry_uncurry]
  refine ⟨curry q,?_,?_,e⟩
  · apply (cancel_mono i).mp; rw [src,← ev,e]; exact l
  · apply (cancel_mono i).mp; rw [tgt,← ev,e]; exact r
end

/-! Lift a family to the chosen factorization and compare its composites. -/

open GeoVolumeTwo.Mot.Relations (component)
variable {I J : Type u} [Category.{0} I] [Category.{0} J] {T U : SSet.{u}}
abbrev point (B : I) : Vertex (nerve I) := nerveEquiv.symm B

lemma observed {d e : T ⟶ nerve I} (p : T ⟶ Arr (nerve I))
    (l : p ≫ src _ = d) (r : p ≫ tgt _ = e) (t : Vertex T) :
    ∃ f : nerveEquiv (d.app _ t) ⟶ nerveEquiv (e.app _ t),
      component p t = (nerve.edgeMk f).edge := by
  exact ⟨(Regroup.cells p l r).app t,
    (FixSource.edge_read p t).trans (Regroup.cells_line p l r t).symm⟩

lemma observedMap {X Y : I} {f : X ⟶ Y} {p : T ⟶ Arr (nerve I)} (R : I ⥤ J) (t : Vertex T)
    (h : component p t = (nerve.edgeMk f).edge) :
    component (p ≫ act (nerveMap R)) t = (nerve.edgeMk (R.map f)).edge := by
  rw [FixSource.edge_read,act,Regroup.line_post,← FixSource.edge_read,h]
  exact nerveMap_app_mk₁ R f

lemma observedCompose {X Y Z : I} {f : X ⟶ Y} {g : Y ⟶ Z}
    {p q r : T ⟶ Arr (nerve I)} (w : T ⟶ Tri (nerve I))
    (l : w ≫ edgeRestriction _ 2 = p) (k : w ≫ edgeRestriction _ 0 = q)
    (m : w ≫ edgeRestriction _ 1 = r)
    (t : Vertex T) (hp : component p t = (nerve.edgeMk f).edge)
    (hq : component q t = (nerve.edgeMk g).edge) :
    component r t = (nerve.edgeMk (f ≫ g)).edge := by
  rw [FixSource.edge_read] at hp hq ⊢
  rw [← m]
  exact Calculation.Atoms.composite_line f g w t (by rw [l]; exact hp) (by rw [k]; exact hq)

lemma mapAlong {x y : Vertex T} (e : T.Edge x y) (d : T ⟶ nerve I) (R : I ⥤ J) :
    nerve.homEquiv (e.map (d ≫ nerveMap R)) = R.map (nerve.homEquiv (e.map d)) := by
  have aux {a b : Vertex (nerve I)} (f : (nerve I).Edge a b) :
      nerve.homEquiv (f.map (nerveMap R)) = R.map (nerve.homEquiv f) := by
    obtain ⟨a,rfl⟩ := nerveEquiv.symm.surjective a
    obtain ⟨b,rfl⟩ := nerveEquiv.symm.surjective b
    obtain ⟨g,rfl⟩ := nerve.edgeMk_surjective f
    rw [nerve.homEquiv_edgeMk]
    exact nerve.homEquiv_edgeMk_map_nerveMap _ _
  exact aux (e.map d)

/-- A natural section of the map induced by precomposition with η. -/
structure Factorization (R : I ⥤ J) (A : I) (B : J) where
  η : B ⟶ R.obj A
  lift : ∀ X : I, (B ⟶ R.obj X) → (A ⟶ X)
  section_eq : ∀ X f, η ≫ R.map (lift X f) = f
  natural : ∀ X Y (f : B ⟶ R.obj X) (g : X ⟶ Y), lift X f ≫ g = lift Y (f ≫ R.map g)

namespace Factorization
variable {R : I ⥤ J} {A : I} {B : J} (S : Factorization R A B)

/-- The lifted family is characterized by its values on edges out of the fixed source. -/
structure Lifts (d : T ⟶ nerve I) (p : T ⟶ Arr (nerve J)) (q : T ⟶ Arr (nerve I)) : Prop where
  left : q ≫ src _ = SSet.const (point A)
  right : q ≫ tgt _ = d
  value : ∀ (t : Vertex T) (f : B ⟶ R.obj (nerveEquiv (d.app _ t))),
    component p t = (nerve.edgeMk f).edge →
      component q t = (nerve.edgeMk (S.lift _ f)).edge

lemma Lifts.pre {d : T ⟶ nerve I} {p : T ⟶ Arr (nerve J)} {q : T ⟶ Arr (nerve I)}
    {S : Factorization R A B} (h : S.Lifts d p q) (a : U ⟶ T) :
    S.Lifts (a ≫ d) (a ≫ p) (a ≫ q) :=
  ⟨by rw [Category.assoc,h.left,comp_const],by rw [Category.assoc,h.right],
    fun t f hf => h.value (a.app _ t) f hf⟩

lemma liftFamily (d : T ⟶ nerve I) (p : T ⟶ Arr (nerve J))
    (l : p ≫ src _ = SSet.const (point B)) (r : p ≫ tgt _ = d ≫ nerveMap R) :
    ∃ q : T ⟶ Arr (nerve I), S.Lifts d p q := by
  obtain ⟨v,hv,nat⟩ := readIncoming B _ p l r
  let u (t : Vertex T) : A ⟶ nerveEquiv (d.app _ t) := S.lift _ (v t)
  have hn (x y : Vertex T) (e : T.Edge x y) :
      u x ≫ nerve.homEquiv (e.map d) = u y := by
    unfold u
    erw [S.natural]
    exact congrArg (S.lift _) ((congrArg (v x ≫ ·) (mapAlong e d R).symm).trans (nat x y e))
  obtain ⟨q,⟨h,k,c⟩,_⟩ := incoming A d u hn
  refine ⟨q,h,k,?_⟩
  intro t f hf
  have eq : v t = f := Regroup.mk_inj ((hv t).symm.trans hf)
  exact (c t).trans (by unfold u; rw [eq])

/-- The first arrow is the constant family on the chosen map to the reindexed product. -/
def unit (T : SSet.{u}) : T ⟶ Arr (nerve J) :=
  SSet.const (Named (SSet.yonedaEquiv.symm (nerve.edgeMk S.η).edge))

lemma unitData (T : SSet.{u}) : S.unit T ≫ src _ = SSet.const (point B) ∧
    S.unit T ≫ tgt _ = SSet.const (point (R.obj A)) ∧
    ∀ t : Vertex T, component (S.unit T) t = (nerve.edgeMk S.η).edge := by
  let z := Named (SSet.yonedaEquiv.symm (nerve.edgeMk S.η).edge)
  have read : readSimplex (SSet.const (X := pt) z) = (nerve.edgeMk S.η).edge := by
    unfold z readSimplex
    rw [constName,show toUnit pt = 𝟙 pt from rfl,Category.id_comp,name,uncurry_curry,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]
  have ends (i : Fin 2) : (evalAt _ 1 i).app _ z = (nerve J).δ i.rev (nerve.edgeMk S.η).edge := by
    rw [← read]
    exact (readEnd (SSet.const z) _ i (const_comp _ _)).symm
  refine ⟨?_,?_,?_⟩
  · change SSet.const z ≫ evalAt _ 1 0 = _
    erw [const_comp,ends,(nerve.edgeMk S.η).src_eq]
  · change SSet.const z ≫ evalAt _ 1 1 = _
    erw [const_comp,ends,(nerve.edgeMk S.η).tgt_eq]
  · intro t
    unfold component unit
    rw [constVertex]; exact read

lemma unitPre (a : U ⟶ T) : a ≫ S.unit T = S.unit U := comp_const _ _

lemma cancelled {d : T ⟶ nerve I} {p : T ⟶ Arr (nerve J)} {q : T ⟶ Arr (nerve I)}
    (l : p ≫ src _ = SSet.const (point B)) (r : p ≫ tgt _ = d ≫ nerveMap R)
    (h : S.Lifts d p q)
    (w : T ⟶ Tri (nerve J)) (wl : w ≫ edgeRestriction _ 2 = S.unit T)
    (wr : w ≫ edgeRestriction _ 0 = q ≫ act (nerveMap R)) :
    w ≫ edgeRestriction _ 1 = p := by
  apply FixSource.unique B
  · rw [(faceEnds w).1,wl,(S.unitData T).1]
  · exact l
  · rw [(faceEnds w).2.1,wr,r,tgt,ev,show q ≫ evalAt _ 1 1 = _ from h.right]
  intro t
  obtain ⟨v,hv,_⟩ := readIncoming B _ p l r
  have a := observedCompose w wl wr rfl t ((S.unitData T).2.2 t)
    (observedMap R t (h.value t (v t) (hv t)))
  erw [S.section_eq] at a
  exact a.trans (hv t).symm

/-- The same chosen lifts commute with composition by any outgoing operation. -/
lemma naturalTriangle {d e : T ⟶ nerve I}
    {p p' : T ⟶ Arr (nerve J)} {q q' : T ⟶ Arr (nerve I)}
    (l : p ≫ src _ = SSet.const (point B)) (r : p ≫ tgt _ = d ≫ nerveMap R)
    (h : S.Lifts d p q) (h' : S.Lifts e p' q')
    (k : T ⟶ Arr (nerve I)) (a : k ≫ src _ = d) (b : k ≫ tgt _ = e)
    (z : T ⟶ Tri (nerve J)) (zl : z ≫ edgeRestriction _ 2 = p)
    (zr : z ≫ edgeRestriction _ 0 = k ≫ act (nerveMap R))
    (zm : z ≫ edgeRestriction _ 1 = p') :
    ∃ w : T ⟶ Tri (nerve I), w ≫ edgeRestriction _ 2 = q ∧
      w ≫ edgeRestriction _ 0 = k ∧ w ≫ edgeRestriction _ 1 = q' := by
  obtain ⟨w,wl,wr⟩ := compose q k (h.right.trans a.symm)
  refine ⟨w,wl,wr,FixSource.unique A _ _ ?_ h'.left ?_ ?_⟩
  · rw [(faceEnds w).1,wl,h.left]
  · rw [(faceEnds w).2.1,wr,b,h'.right]
  obtain ⟨v,hv,_⟩ := readIncoming B _ p l r
  intro t
  obtain ⟨g,hg⟩ := observed k a b t
  have hv' := observedCompose z zl zr zm t (hv t) (observedMap R t hg)
  have hq' := h'.value t _ hv'
  have hh := observedCompose w wl wr rfl t (h.value t (v t) (hv t)) hg
  erw [S.natural] at hh
  exact hh.trans hq'.symm

variable {D : SSet.{u}} {i : D ⟶ nerve I} {x : Vertex (nerve I)}
abbrev along (i : D ⟶ nerve I) (x : Vertex (nerve I)) (R : I ⥤ J) :=
  (objects i x ≫ i) ≫ nerveMap R

/-- Normalizing a factorization leaves a triangle in the outer slice
and a triangle in the inner comma category. Together they give a deformation. -/
lemma deform [Mono i] (hi : FullOnVertices i)
    (a b : T ⟶ Evaluated (point B) (along i x R))
    (ha : a ≫ leg _ _ = S.unit T)
    (hA : ((a ≫ MappingUniversal.base _ _) ≫ objects i x) ≫ i = SSet.const (point A))
    (p : T ⟶ Arr (nerve J))
    (lifted : S.Lifts (SSet.const x) p ((a ≫ MappingUniversal.base _ _) ≫ arrows i x))
    (z : T ⟶ Tri (nerve J)) (zl : z ≫ edgeRestriction _ 2 = b ≫ leg _ _)
    (zr : z ≫ edgeRestriction _ 0 =
      ((b ≫ MappingUniversal.base _ _) ≫ arrows i x) ≫ act (nerveMap R))
    (zm : z ≫ edgeRestriction _ 1 = p) :
    ∃ H : T ⟶ Arr (Evaluated (point B) (along i x R)), H ≫ src _ = a ∧ H ≫ tgt _ = b := by
  let u := a ≫ MappingUniversal.base _ _
  let v := b ≫ MappingUniversal.base _ _
  let d := (v ≫ objects i x) ≫ i
  let h := b ≫ leg _ _
  have hl : h ≫ src _ = SSet.const (point B) := (endsOf b).1.trans (comp_const _ _)
  have hr : h ≫ tgt _ = d ≫ nerveMap R := by
    rw [(show h ≫ tgt _ = v ≫ along i x R from (endsOf b).2)]
    unfold along d
    rw [← Category.assoc,← Category.assoc]
  obtain ⟨w,hw⟩ := S.liftFamily d h hl hr
  obtain ⟨t,tl,tr,tm⟩ := S.naturalTriangle hl hr hw lifted (v ≫ arrows i x)
    (endsOf v).1 ((endsOf v).2.trans (comp_const _ _)) z zl zr zm
  obtain ⟨w',sl,sr,se⟩ := liftInside i hi (u ≫ objects i x) (v ≫ objects i x) w
    (hw.left.trans hA.symm) hw.right
  obtain ⟨L,hL,s,t'⟩ := moveSource u v w' sl sr t (tl.trans se.symm) tr tm
  have hL' : L ≫ act (along i x R) = w ≫ act (nerveMap R) := by
    rw [along,← actComp,← actComp,hL,se]
  obtain ⟨j,jl,jr⟩ := compose (S.unit T) (w ≫ act (nerveMap R)) (by
    rw [(S.unitData T).2.1,src,ev,show w ≫ evalAt _ 1 0 = _ from hw.left,const_comp]
    exact congrArg SSet.const (nerveMap_app_mk₀ R A).symm)
  exact moveTarget a b L s t' j (jl.trans ha.symm) (jr.trans hL'.symm)
    (S.cancelled hl hr hw j jl jr)

/-- The section sends a map into the target to its chosen factorization through A. -/
lemma normalForm (a : Vertex D) (ha : i.app _ a = point A)
    (p : T ⟶ Arr (nerve J)) (l : p ≫ src _ = SSet.const (point B))
    (r : p ≫ tgt _ = SSet.const ((nerveMap R).app _ x)) :
    ∃ u : T ⟶ Evaluated (point B) (along i x R), u ≫ leg _ _ = S.unit T ∧
      ((u ≫ MappingUniversal.base _ _) ≫ objects i x) ≫ i = SSet.const (point A) ∧
      S.Lifts (SSet.const x) p ((u ≫ MappingUniversal.base _ _) ≫ arrows i x) := by
  obtain ⟨q,hq⟩ := S.liftFamily (SSet.const x) p l (by rw [const_comp,r])
  let v : T ⟶ elements i x := pack (SSet.const a) q
    (by rw [const_comp,ha,hq.left]) (by rw [comp_const,hq.right])
  have h : (v ≫ objects i x) ≫ i = SSet.const (point A) := by
    change SSet.const a ≫ i = _
    rw [const_comp,ha]
  have e : v ≫ along i x R = SSet.const (point (R.obj A)) := by
    rw [along,← Category.assoc,← Category.assoc,h,const_comp]
    exact congrArg SSet.const (nerveMap_app_mk₀ R A)
  exact ⟨pack v (S.unit T) (by rw [comp_const,(S.unitData T).1])
    ((S.unitData T).2.1.trans e.symm),rfl,h,hq⟩

/- The comparison obtained from any coherent choice of composites is a weak
equivalence. Its section uses the lifted operation at the fixed target. -/
include S in
theorem comparisonAt [Mono i] (hi : FullOnVertices i) (a : Vertex D)
    (ha : i.app _ a = point A) (x : Vertex (nerve I)) :
    ComparisonAt (point B) (along i x R) ((nerveMap R).app _ x)
      (arrows i x ≫ act (nerveMap R)) := by
  intro q z zl zr zm
  let f := along i x R
  let V := Evaluated (point B) f
  let W := mappingSpace (point B) ((nerveMap R).app _ x)
  let p : W ⟶ Arr (nerve J) := forgetEndpoints _ _
  have l : p ≫ src _ = SSet.const (point B) := (mem (𝟙 W)).1
  have r : p ≫ tgt _ = SSet.const ((nerveMap R).app _ x) := (mem (𝟙 W)).2
  obtain ⟨u,hu,hA,hl⟩ := S.normalForm a ha p l r
  have eq : u ≫ q = 𝟙 W := by
    have h := S.cancelled l (by rw [const_comp,r]) hl (u ≫ z)
      (by rw [Category.assoc,zl,hu]) (by rw [Category.assoc,zr,Category.assoc,Category.assoc])
    rw [Category.assoc,zm,← Category.assoc] at h
    exact mapExt h
  have first : (q ≫ u) ≫ leg _ _ = S.unit V := by
    rw [Category.assoc,hu,S.unitPre]
  have full : (((q ≫ u) ≫ MappingUniversal.base _ _) ≫ objects i x) ≫ i =
      SSet.const (point A) := by
    rw [Category.assoc q,Category.assoc q,Category.assoc q,hA,comp_const]
  have lift : S.Lifts (SSet.const x) (q ≫ p) (((q ≫ u) ≫ MappingUniversal.base _ _) ≫ arrows i x) := by
    have x' := hl.pre q
    rw [comp_const] at x'
    rw [Category.assoc q,Category.assoc q]
    exact x'
  obtain ⟨H,hs,ht⟩ := S.deform hi (q ≫ u) (𝟙 V) first full (q ≫ p) lift z zl
    (by rw [Category.id_comp,Category.assoc]; exact zr) zm
  exact weakViaSection q u eq H hs ht

end Factorization

/-- Regrouping preserves the pointwise left extension, independently of any product
test on the diagram. -/
theorem regroupLeft {n m : ℕ} {C : SSet.{u+1}} [C.Quasicategory]
    (a : (⟨n⟩ : PointedArity.{u+2}) ⟶ ⟨m⟩) (p : K n ⟶ C)
    (hp : PointwiseExtension (Basic n).ι p) :
    PointwiseExtension (Basic m).ι (shape.map a.op ≫ p) := by
  have : (K.{u} n).Quasicategory := inferInstanceAs (nerve (L.{u} n)).Quasicategory
  apply changeIndex (Basic n).ι (Basic m).ι (nerveMap (reindex a)) p hp
  intro x b
  let A := atoms (⟨m⟩ : PointedArity.{u+2})
  have hb : elementary n ((Basic n).ι.app _ b) := onPart b
  obtain ⟨B,hB⟩ := (nerveEquiv (C := L.{u} n)).symm.surjective ((Basic n).ι.app _ b)
  rw [← hB] at hb ⊢
  obtain ⟨η,s,hs,hn⟩ := factor a B hb
  let S : Factorization (reindex a) A B := ⟨η,s,hs,hn⟩
  exact @Factorization.comparisonAt _ _ _ _ _ _ _ S _ (Basic m).ι
    (show Mono (Basic.{u} m).ι by infer_instance) (partFull (elementary m))
    (Regroup.allInputs m) rfl x

end GeoVolumeTwo.Mot.Based.Blocks.Repartition

namespace GeoVolumeTwo.Mot.Based.Blocks
open Motivic

/-- Both pointwise extensions are preserved under arbitrary pointed regrouping. -/
theorem regrouping : Expected.regrouping.{u} := by
  intro k _ M t ht image y hy L R sectionEq forgetEq adj fully F free sm smash separate n m a p hp h
  have : (H M).Quasicategory := MotLocal.quasi M.line.generated.1
  have h₀ : Terminal (p.app _ (root n)) := hp.symm ▸ hy
  have h₁ : Terminal ((shape.map a.op ≫ p).app _ (root m)) := by
    rw [NatTrans.comp_app,ConcreteCategory.comp_apply,Calculation.reindexRoot]
    exact h₀
  have test := (productCriterion n p h₀).mp h.2
  have test' := productCalculation M t ht image hy L R sectionEq forgetEq adj fully F free
    sm smash separate n m a p hp h.1 test
  exact ⟨Repartition.regroupLeft a p h.1, (productCriterion m _ h₁).mpr test'⟩

end GeoVolumeTwo.Mot.Based.Blocks
