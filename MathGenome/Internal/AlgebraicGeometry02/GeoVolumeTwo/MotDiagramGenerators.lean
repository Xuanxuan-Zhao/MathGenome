import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeFamilies
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDiagramGenerators
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompactReflection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotFilteredCompactClosure

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategories
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelations
/-!
# Compact generators for diagrams of small categories

For paper.tex 7654–7659 and 7676–7684. We use the free diagrams on the
simplex categories and a filtered slice construction. Compare HTT 5.4.4.3.

* Free.extendParam uses Coherence.Patch.simplex with universality required
  only at the starting vertices. This allows the other end of the prism
  to be an arbitrary object. Free.evalInitial obtains the free diagram
  from this relative extension property.
* Free.compactFree and Free.detectFree transfer compactness and the
  conservative tests along evaluation.
* Hull.saturate chooses representatives of small colimits by recursion on
  the initial ordinal of the rank. Hull.filteredOver uses a commuting
  triangle to construct a cocone over the target.
* Density.compositeWeak contracts the space of factorizations through
  the slice by inserting the source itself. Density.dense applies this
  to the compact tests and transports the colimit to the specified apex.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDiagramGenerators
open Mot Mot.MappingUniversal MotMappingCore Pointwise Comparison SSet
open MotMappingPointwise MotCompact.Sections MotYonedaFree
variable {C K : SSet.{u}}

lemma atConstant {A B : SSet.{u}} (p : Vertex A) (q : Vertex B) (f : A ⟶ B)
    (h : SSet.const (X := pt) p ≫ f = SSet.const q) : f.app _ p = q := by
  rw [const_comp] at h
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit
  rwa [constVertex,constVertex] at e

set_option maxHeartbeats 450000 in
lemma factorTriangle [C.Quasicategory] (f : K ⟶ C) (c : Vertex (cocones f))
    (hc : IsColimit f c) (y : Vertex C) (a : K ⟶ Arr C)
    (s : a ≫ src C = f) (t : a ≫ tgt C = SSet.const y) :
    ∃ (b : K ⟶ Tri C) (p : Vertex (Arr C)),
      b ≫ edgeRestriction C 1 = a ∧ b ≫ edgeRestriction C 0 = SSet.const p ∧
      (src C).app _ p = apex f c ∧ (tgt C).app _ p = y ∧
      b ≫ edgeRestriction C 2 = legs f c := by
  have : (Mapping K C).Quasicategory := MotMapping.exponentials.2 _ _
  obtain ⟨e,he⟩ := Border.swapSurj (fst K pt ≫ a)
  have es : e ≫ src _ = SSet.const (Named f) := by
    apply uncurry_injective
    rw [src,← Border.swapEnd,he,Category.assoc,s,namedEq]
  have et : e ≫ tgt _ = SSet.const ((diagonal K C).app _ y) := by
    apply uncurry_injective
    rw [tgt,← Border.swapEnd,he,Category.assoc,t,comp_const]
    exact (Border.frozenEq K pt y).symm
  let z := restrictTo (x := (SSet.const (X := C) (Named f)).app _ y) e
    (by rw [constVertex,es]) et
  have h : ∃ d : Vertex (paths (SSet.const (Named f)) (diagonal K C)),
      Universal 0 d ∧ foot d = apex f c ∧ bar d = c.val.2 := by
    rw [constName]; exact ⟨c,hc,rfl,rfl⟩
  obtain ⟨d,hd,hd',db⟩ := h
  obtain ⟨r,b,_,_,b₂,b₀,b₁⟩ := triangleCol (Limits.initial.to pt.{u}) (Named f) (diagonal K C)
    d hd y (Limits.initial.to _) (Limits.initial.to _) (by subsingleton) (by subsingleton) z (by subsingleton)
  let q := r ≫ forgetEndpoints _ _
  let p := q.app (op ⦋0⦌) PUnit.unit
  have qp : q = SSet.const p := MotCompact.Reflect.constPt q
  have bp : Border.swap (b ≫ edgeRestriction _ 0) = SSet.const p := by
    rw [b₀]
    change Border.swap (q ≫ act _) = _
    rw [← show snd K pt ≫ q = SSet.const p by rw [qp,comp_const]]
    apply uncurry_injective
    rw [uncurry_natural_left,Border.swap,uncurry_curry,act,uncurry_natural_right,diagonal,uncurry_natural_left,
      uncurry_curry]
    rfl
  refine ⟨(ρ_ K).inv ≫ swapTri b,p,?_,?_,?_⟩
  · rw [Category.assoc,← swapFace,b₁]
    change (ρ_ K).inv ≫ Border.swap e = a
    rw [he]; rfl
  · rw [Category.assoc,← swapFace,bp,comp_const]
  · have ps : SSet.const (X := pt) p ≫ src C = SSet.const (apex f c) := by
      rw [← qp,← hd']; exact (Mot.MappingUniversal.mem r).1
    have pt' : SSet.const (X := pt) p ≫ tgt C = SSet.const y := by
      rw [← qp]; exact (Mot.MappingUniversal.mem r).2
    refine ⟨atConstant p _ _ ps, atConstant p _ _ pt',?_⟩
    rw [Category.assoc,← swapFace,b₂,db]
    apply uncurry_injective
    rw [uncurry_natural_left,Border.swap,uncurry_curry,legs,uncurry_curry,uncurry_natural_left]
    rfl

abbrev Slice (y : Vertex C) := Out y (𝟙 C)
abbrev dom (y : Vertex C) := over y (𝟙 C)
abbrev arrowTo (y : Vertex C) := arrow y (𝟙 C)

/-- A diagram over y admits a cone over y whose tip has the prescribed
underlying colimit. The commuting triangle is converted to a square with
the y-side constant before forming the arrow in the slice. -/
lemma sliceCone [C.Quasicategory] (y : Vertex C) (u : K ⟶ Slice y)
    (c : Vertex (cocones (u ≫ dom y))) (hc : IsColimit _ c) :
    ∃ (v : Vertex (Slice y)) (e : K ⟶ Arr (Slice y)),
      (dom y).app _ v = apex _ c ∧ e ≫ src _ = u ∧ e ≫ tgt _ = SSet.const v := by
  let a := u ≫ arrowTo y
  have ha : a ≫ tgt C = SSet.const y := (endsOf u).2.trans (comp_const _ _)
  obtain ⟨b,p,h₁,h₀,ps,pt',_⟩ := factorTriangle _ c hc y a (endsOf u).1 ha
  let d := b ≫ edgeRestriction C 2
  obtain ⟨w,l,r⟩ := Square.glue (deg 1 a) b ((degId 1 a 1 (.inl rfl)).trans h₁.symm)
  obtain ⟨e,f,g⟩ := bundle (f := 𝟙 C) (g := SSet.const y) d w
    (by rw [← Square.left,r,act,CategoryTheory.Functor.map_id,Category.comp_id])
    (by rw [← Square.right,l]; exact degConst 1 a d y 0 ha (.inr ⟨rfl,rfl⟩))
  have es : e ≫ src _ = u := by
    apply over_ext
    · change (e ≫ src _) ≫ base (𝟙 C) (SSet.const y) = u ≫ dom y
      rw [src,← ev,f]
      exact ((faceEnds b).1.symm.trans (by rw [h₁]; exact (endsOf u).1))
    · change (e ≫ src _) ≫ leg (𝟙 C) (SSet.const y) = a
      rw [src,← ev,g,← Square.bottom,l,degId 1 a 2 (.inr rfl)]
  have et : (e ≫ tgt _) ≫ dom y = SSet.const (apex _ c) := by
    unfold dom over
    rw [tgt,← ev,f]; unfold d; rw [(faceEnds b).2.2,h₀,const_comp,ps]
  have ep : (e ≫ tgt _) ≫ arrowTo y = SSet.const p := by
    unfold arrowTo MotCompact.Sections.arrow
    rw [tgt,← ev,g,← Square.top,r,h₀]
  let v := (pack (f := 𝟙 C) (g := SSet.const y) (SSet.const (X := pt) (apex _ c))
    (SSet.const p) (by rw [const_comp,ps,Category.comp_id])
      (by rw [const_comp,pt',comp_const])).app (op ⦋0⦌) PUnit.unit
  have vs : (dom y).app _ v = apex _ c := constVertex (A := pt.{u}) _ PUnit.unit
  have vt : (arrowTo y).app _ v = p := constVertex (A := pt.{u}) (C := Arr C) p PUnit.unit
  refine ⟨v,e,vs,es,over_ext ?_ ?_⟩
  · change (e ≫ tgt _) ≫ dom y = SSet.const v ≫ dom y
    rw [const_comp,vs,et]
  · change (e ≫ tgt _) ≫ arrowTo y = SSet.const v ≫ arrowTo y
    rw [const_comp,vt,ep]

lemma liftArrow {T : SSet.{u}} (P : Vertex C → Prop) (a b : T ⟶ (fullPart C P : SSet))
    (e : T ⟶ Arr C) (s : e ≫ src C = a ≫ (fullPart C P).ι)
    (t : e ≫ tgt C = b ≫ (fullPart C P).ι) :
    ∃ w : T ⟶ Arr (fullPart C P : SSet), w ≫ src _ = a ∧ w ≫ tgt _ = b ∧
      w ≫ act (fullPart C P).ι = e := by
  let i := (fullPart C P).ι
  have he (z : Vertex (Δ[1] ⊗ T)) : P ((uncurry e).app _ z) := by
    obtain ⟨d,k⟩ := z
    obtain ⟨j,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective d
    rw [src,← end_uncurry] at s
    rw [tgt,← end_uncurry] at t
    fin_cases j
    · exact (show P (((Mot.MappingCore.atEnd 0 T) ≫ uncurry e).app _ k) by
        rw [s]; exact onPart (a.app _ k))
    · exact (show P (((Mot.MappingCore.atEnd 1 T) ≫ uncurry e).app _ k) by
        rw [t]; exact onPart (b.app _ k))
  let w := curry (intoPart (P := P) (uncurry e) he)
  have eq : w ≫ act i = e := by
    apply uncurry_injective
    unfold w
    rw [act,uncurry_natural_right,uncurry_curry]; rfl
  refine ⟨w,?_,?_,eq⟩
  · apply (cancel_mono i).mp
    rw [src,← ev,eq]; exact s
  · apply (cancel_mono i).mp
    rw [tgt,← ev,eq]; exact t

lemma liftCocone (P : Vertex C → Prop) (u : K ⟶ (fullPart C P : SSet))
    (v : Vertex C) (hv : P v) (e : K ⟶ Arr C)
    (s : e ≫ src C = u ≫ (fullPart C P).ι) (t : e ≫ tgt C = SSet.const v) :
    Nonempty (Vertex (cocones u)) := by
  let i := (fullPart C P).ι
  let z : Vertex (fullPart C P : SSet) :=
    (intoPart (P := P) (SSet.const (X := pt) v) (fun _ => by rw [constVertex]; exact hv)).app (op ⦋0⦌) PUnit.unit
  have iz : i.app _ z = v := constVertex (A := pt.{u}) _ PUnit.unit
  obtain ⟨w,ws,wt,_⟩ := liftArrow P u (SSet.const z) e s (by rw [const_comp]; exact t.trans (congrArg SSet.const iz.symm))
  exact MotFilteredCompactClosure.coneFromLegs z u w ws wt

abbrev overSet (G : Set (Vertex C)) (y : Vertex C) :=
  fullPart (Slice y) (fun v => (dom y).app _ v ∈ G)

lemma aritySmall : Small.{u} (nerve PointedArity.{u+1}).N := by
  have s : Small.{u} PointedArity.{u+1} :=
    small_of_injective (f := PointedArity.size) (by rintro ⟨i⟩ ⟨j⟩ rfl; rfl)
  have sm (m : ℕ) : Small.{u} ((nerve PointedArity.{u+1}) _⦋m⦌) := by
    let D := Fin (m+1)
    let T := Σ p : D → PointedArity.{u+1}, ∀ i j : D, (i ⟶ j) → (p i ⟶ p j)
    let enc : (D ⥤ PointedArity.{u+1}) → T := fun F => ⟨F.obj,@F.map⟩
    change Small.{u} (D ⥤ PointedArity.{u+1})
    have : Small.{u} T := by unfold T; infer_instance
    apply small_of_injective (f := enc)
    rintro ⟨x,f,h,g⟩ ⟨y,p,k,l⟩ e
    change (Sigma.mk (β := fun p : D → PointedArity.{u+1} =>
      ∀ i j : D, (i ⟶ j) → (p i ⟶ p j)) x (@f)) = ⟨y,@p⟩ at e
    cases e
    rfl
  let X := nerve PointedArity.{u+1}
  let enc : X.N → Σ m, X _⦋m⦌ := fun z => ⟨z.dim,z.simplex⟩
  have : Small.{u} (Σ m, X _⦋m⦌) := by unfold X; infer_instance
  apply small_of_injective (f := enc)
  rintro ⟨@⟨m,x⟩,h⟩ ⟨@⟨n,y⟩,g⟩ e
  change (Sigma.mk (β := fun m => X _⦋m⦌) m x) = ⟨n,y⟩ at e
  cases e
  rfl

def corner {X : SSet.{u}} {a : SimplexCategoryᵒᵖ} (x : X.obj a) (i : Index a.unop) : Vertex X :=
  X.map (SimplexCategory.const ⦋0⦌ a.unop i).op x

namespace Size
open GeoVolumeTwo.MotYonedaFree.Transport SSet

/-- A set of categories is enough to bound all coherence data in every
dimension, since all the actions between a fixed pair are small. -/
def Bounded (G : Set (Vertex Categories.{u})) (m : SimplexCategoryᵒᵖ) :=
  {x : Categories.{u}.obj m // ∀ i : Index m.unop, corner (X := Categories) x i ∈ G}

abbrev Codes {m : SimplexCategory} (o : Index m → InfinityCategory.{u}) :=
  ∀ (i j : Index m) (l : SimplexCategory) (s : Mot.Flag m l),
    Admissible i j s → Family l (o i).val (o j).val

lemma bounded_small (G : Set (Vertex Categories.{u})) (hG : Small.{u} G)
    (m : SimplexCategoryᵒᵖ) : Small.{u} (Bounded G m) := by
  let obj (o : Index m.unop → G) (i : Index m.unop) := (o i).val.ob 0
  let tags (x : Bounded G m) (i : Index m.unop) : G :=
    ⟨corner (X := Categories) x.val i,x.property i⟩
  let code : Bounded G m → Σ o : Index m.unop → G, Codes (m := m.unop) (obj o) :=
    fun x => ⟨tags x,x.val.act⟩
  apply small_of_injective (f := code)
  intro x y e
  apply Subtype.ext
  apply CoherentSimplex.ext_act
  · exact congrArg obj (congrArg Sigma.fst e)
  exact (Sigma.mk.inj e).2

lemma diagrams_small {J : SSet.{u+1}} (h : FunctorToTypes.Small.{u} J)
    (G : Set (Vertex Categories.{u})) (hG : Small.{u} G) :
    Small.{u} {f : J ⟶ Categories.{u} // ∀ j : Vertex J, f.app _ j ∈ G} := by
  have sm := bounded_small G hG
  let code : {f : J ⟶ Categories.{u} // ∀ j : Vertex J, f.app _ j ∈ G} →
      ∀ m, J.obj m → Bounded G m := fun f m x => ⟨f.val.app _ x,by
        intro i
        unfold corner
        rw [← NatTrans.naturality_apply]
        exact f.property _⟩
  apply small_of_injective (f := code)
  intro f g e
  apply Subtype.ext
  ext m x
  exact congrArg Subtype.val (congrFun (congrFun e m) x)

lemma tensor_small {A B : SSet.{u+1}} (ha : FunctorToTypes.Small.{u} A)
    (hb : FunctorToTypes.Small.{u} B) : FunctorToTypes.Small.{u} (A ⊗ B) := by
  intro m
  change Small.{u} (A.obj m × B.obj m)
  have := ha m
  have := hb m
  infer_instance

lemma simplex_small (l : SimplexCategory) :
    FunctorToTypes.Small.{u} (stdSimplex.{u+1}.obj l) :=
  fun _ => small_of_injective stdSimplex.objEquiv.injective

open DiagramGenerators

abbrev Shape := nerve PointedArity.{u+1}

lemma ambientDiagrams {J : SSet.{u+1}} (h : FunctorToTypes.Small.{u} J)
    (G : Set (Vertex Ambient.{u})) (hG : Small.{u} G) :
    Small.{u} {f : J ⟶ Ambient.{u} // ∀ j : Vertex J, f.app _ j ∈ G} := by
  have sk := MotMappingExistence.smallLevels aritySmall.{u}
  have : Small.{u} (Vertex Shape.{u}) := sk _
  let U := Set.range (fun z : G × Vertex Shape.{u} => (unname z.1.val).app _ z.2)
  have su : Small.{u} U := by unfold U; infer_instance
  have sm := diagrams_small (tensor_small sk h) U su
  let code : {f : J ⟶ Ambient.{u} // ∀ j : Vertex J, f.app _ j ∈ G} →
      {f : Shape.{u} ⊗ J ⟶ Categories.{u} // ∀ j : Vertex (Shape ⊗ J), f.app _ j ∈ U} :=
    fun f => ⟨uncurry f.val,by
      rintro ⟨k,j⟩
      refine ⟨(⟨_,f.property j⟩,k),?_⟩
      change ((ρ_ Shape).inv ≫ uncurry (SSet.const (X := pt) (f.val.app _ j))).app _ k = _
      rw [← const_comp,uncurry_natural_left]
      change (uncurry f.val).app _ (k,(SSet.const (X := pt) j).app _ PUnit.unit) = _
      rw [constVertex]⟩
  apply small_of_injective (f := code)
  intro x y e
  exact Subtype.ext (uncurry_injective (congrArg Subtype.val e))

lemma smallSliceMaps {J : SSet.{u+1}} (h : FunctorToTypes.Small.{u} J)
    {G : Set (Vertex Ambient.{u})} (hG : Small.{u} G) (y : Vertex Ambient.{u}) :
    Small.{u} (J ⟶ (overSet G y : SSet)) := by
  let i := (overSet G y).ι
  let a (f : J ⟶ (overSet G y : SSet)) := (f ≫ i) ≫ arrowTo y
  have s (f : J ⟶ (overSet G y : SSet)) : a f ≫ src _ = (f ≫ i) ≫ dom y :=
    (endsOf (f ≫ i)).1
  have t (f : J ⟶ (overSet G y : SSet)) : a f ≫ tgt _ = SSet.const y :=
    (endsOf (f ≫ i)).2.trans (comp_const _ _)
  have sm := ambientDiagrams (tensor_small (simplex_small ⦋1⦌) h) (insert y G)
    (by infer_instance)
  let code : (J ⟶ (overSet G y : SSet)) →
      {f : Δ[1] ⊗ J ⟶ Ambient.{u} // ∀ j : Vertex (Δ[1] ⊗ J), f.app _ j ∈ insert y G} :=
    fun f => ⟨uncurry (a f),by
      rintro ⟨b,k⟩
      obtain ⟨j,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
      have hs := s f
      have ht := t f
      rw [src,← end_uncurry] at hs
      rw [tgt,← end_uncurry] at ht
      fin_cases j
      · right
        change ((Mot.MappingCore.atEnd 0 J) ≫ uncurry (a f)).app _ k ∈ G
        rw [hs]; exact onPart (f.app _ k)
      · left
        change ((Mot.MappingCore.atEnd 1 J) ≫ uncurry (a f)).app _ k = y
        rw [ht,constVertex]⟩
  apply small_of_injective (f := code)
  intro f g w
  have eq : a f = a g := uncurry_injective (congrArg Subtype.val w)
  apply (cancel_mono i).mp
  exact over_ext ((s f).symm.trans (by rw [eq,s]; rfl)) eq

lemma smallSlice {G : Set (Vertex Ambient.{u})} (hG : Small.{u} G) (y : Vertex Ambient.{u}) :
    Small.{u} (overSet G y : SSet).N := by
  let X := (overSet G y : SSet)
  have sm (m : ℕ) : Small.{u} (X _⦋m⦌) := by
    have := smallSliceMaps (simplex_small ⦋m⦌) hG y
    exact small_of_injective (SSet.yonedaEquiv (X := X) (n := ⦋m⦌)).symm.injective
  let enc : X.N → Σ m, X _⦋m⦌ := fun z => ⟨z.dim,z.simplex⟩
  have : Small.{u} (Σ m, X _⦋m⦌) := by infer_instance
  apply small_of_injective (f := enc)
  rintro ⟨@⟨m,x⟩,h⟩ ⟨@⟨n,z⟩,g⟩ e
  change (Sigma.mk (β := fun m => X _⦋m⦌) m x) = ⟨n,z⟩ at e
  cases e
  rfl
end Size

open DiagramGenerators
namespace Ranks

variable {κ : Cardinal.{u}} [Fact κ.IsRegular]

lemma levelBound {J : SSet.{u+1}} (h : HasCardinalLT J.N κ)
    (m : SimplexCategoryᵒᵖ) : HasCardinalLT (J.obj m) κ := by
  let get : (Σ z : J.N, m.unop ⟶ ⦋z.dim⦌) → J.obj m :=
    fun z => J.map z.2.op z.1.simplex
  have b := hasCardinalLT_sigma (fun z : J.N => m.unop ⟶ ⦋z.dim⦌) κ h
    (fun _ => hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out))
  apply b.of_surjective get
  intro x
  obtain ⟨n,a,_,y,e⟩ := J.exists_nonDegenerate (n := m.unop.len) x
  exact ⟨⟨SSet.N.mk _ y.property,a⟩,e.symm⟩

def codes (κ : Cardinal.{u}) : SSet.{u+1} where
  obj n := ∀ m : SimplexCategoryᵒᵖ, (n ⟶ m) → ULift.{u+1} κ.out
  map {_ _} f := ↾fun x m g => x m (f ≫ g)
  map_id := by intros; ext x m g; simp
  map_comp := by intros; ext x m g; simp

abbrev Shapes (κ : Cardinal.{u}) :=
  { A : (codes κ).Subcomplex // HasCardinalLT A.toSSet.N κ }

lemma smallShapes (κ : Cardinal.{u}) : Small.{u} (Shapes κ) := by
  have : ∀ n, Small.{u} (Set ((codes κ).obj n)) := by
    intro n
    change Small.{u} (Set (∀ m : SimplexCategoryᵒᵖ, (n ⟶ m) → ULift.{u+1} κ.out))
    infer_instance
  apply small_of_injective (f := fun A : Shapes κ => A.val.obj)
  intro A B e
  exact Subtype.ext (Subfunctor.ext e)

omit [Fact κ.IsRegular] in
lemma boundIso {J L : SSet.{u+1}} (e : L ≅ J) (h : HasCardinalLT J.N κ) :
    HasCardinalLT L.N κ := by
  let mapN : L.N → J.N := fun z => N.mk (e.hom.app _ z.simplex)
    ((nonDegenerate_iff_of_mono e.hom _).mpr z.nonDegenerate)
  let back : J.N → L.N := fun z => N.mk (e.inv.app _ z.simplex)
    ((nonDegenerate_iff_of_mono e.inv _).mpr z.nonDegenerate)
  have eq : Function.LeftInverse back mapN := by
    intro z
    obtain ⟨n,x,rfl⟩ := z.mk_surjective
    rw [N.ext_iff]
    change S.mk (e.inv.app _ (e.hom.app _ x.val)) = S.mk x.val
    rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,e.hom_inv_id]
    rfl
  exact h.of_injective mapN eq.injective

lemma represent (J : SSet.{u+1}) (h : HasCardinalLT J.N κ) :
    ∃ A : Shapes κ, Nonempty (A.val.toSSet ≅ J) := by
  have incl (m : SimplexCategoryᵒᵖ) : Nonempty (J.obj m ↪ κ.out) := by
    rw [← Cardinal.lift_mk_le',Cardinal.mk_out]
    exact (levelBound h m).le
  let code m := (incl m).some
  let p : J ⟶ codes κ := {
    app := fun n => ↾fun x m f => ULift.up (code m (J.map f x))
    naturality := by
      intro n m f
      ext x
      funext r g
      apply ULift.ext
      change code r (J.map g (J.map f x)) = code r (J.map (f ≫ g) x)
      rw [J.map_comp]; rfl }
  have : Mono p := by
    constructor
    intro T a b e
    ext n x
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app e n) x
    have q := congrArg (fun v : (codes κ).obj n => (v n (𝟙 n)).down) he
    change code n (J.map (𝟙 n) (a.app _ x)) = code n (J.map (𝟙 n) (b.app _ x)) at q
    rw [J.map_id] at q
    exact (code n).injective q
  let e := (asIso (Subcomplex.toRange p)).symm
  exact ⟨⟨Subcomplex.range p,boundIso e h⟩,⟨e⟩⟩

end Ranks

namespace Hull
open Ranks
variable {κ : Cardinal.{u}} [Fact κ.IsRegular]

structure Pool (κ : Cardinal.{u}) where
  carrier : Set (Vertex Ambient.{u})
  small : Small.{u} carrier
  compact : ∀ x ∈ carrier, CompactAt κ x

def merge {I : Type u} (F : I → Pool κ) : Pool κ where
  carrier := ⋃ i, (F i).carrier
  small := by
    have : ∀ i, Small.{u} (F i).carrier := fun i => (F i).small
    infer_instance
  compact := by
    intro x h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact (F i).compact x hi

def join (P Q : Pool κ) : Pool κ where
  carrier := P.carrier ∪ Q.carrier
  small := by
    have := P.small
    have := Q.small
    infer_instance
  compact x h := h.elim (P.compact x) (Q.compact x)

def Step (P Q : Pool κ) : Prop :=
  ∀ A : Shapes κ, ∀ f : A.val.toSSet ⟶ Ambient.{u},
    (∀ j : Vertex A.val.toSSet, f.app _ j ∈ P.carrier) →
      ∃ c, IsColimit f c ∧ apex f c ∈ Q.carrier

lemma grow (pres : SmallCategories.Expected.presentable.{u}) (P : Pool κ) :
    ∃ Q : Pool κ, Step P Q := by
  have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
  have : Ambient.{u}.Quasicategory := MotMapping.exponentials.2 _ _
  have col : HasSmallColimits.{u+1,u} Ambient.{u} := by
    intro J sm f
    obtain ⟨c,hc,_⟩ := MotMappingPointwise.Family.jointOfFamily 0 f (pres.2 J sm)
    exact ⟨c,hc⟩
  let D (A : Shapes κ) := {f : A.val.toSSet ⟶ Ambient.{u} //
    ∀ j : Vertex A.val.toSSet, f.app _ j ∈ P.carrier}
  have := smallShapes κ
  have : ∀ A, Small.{u} (D A) := fun A =>
    Size.ambientDiagrams (MotMappingExistence.smallLevels A.property.small) _ P.small
  let I := Σ A, D A
  have si : Small.{u} I := by unfold I; infer_instance
  choose c hc using (fun i : I => col _ i.1.property.small i.2.val)
  let a (i : I) := apex i.2.val (c i)
  have ac (i : I) : CompactAt κ (a i) :=
    MotFilteredCompactClosure.compactClosure κ Fact.out _ col _ i.1.property i.2.val
      (fun j => P.compact _ (i.2.property j)) (c i) (hc i)
  refine ⟨⟨Set.range a,by infer_instance,?_⟩,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ac i
  · intro A f h
    let i : I := ⟨A,f,h⟩
    exact ⟨c i,hc i,i,rfl⟩

def prior (P : Pool κ) (i : κ.ord.ToType)
    (F : ∀ j : κ.ord.ToType, j < i → Pool κ) : Pool κ :=
  join P (merge (fun j : Set.Iio i => F j.val j.property))

def stages (P : Pool κ) (add : Pool κ → Pool κ) (i : κ.ord.ToType) : Pool κ :=
  WellFounded.fix (wellFounded_lt (α := κ.ord.ToType))
    (fun j F => join (prior P j F) (add (prior P j F))) i

omit [Fact κ.IsRegular] in
lemma stages_eq (P : Pool κ) (add : Pool κ → Pool κ) (i : κ.ord.ToType) :
    stages P add i =
      join (prior P i (fun j _ => stages P add j)) (add (prior P i (fun j _ => stages P add j))) := by
  unfold stages
  rw [WellFounded.fix_eq]

lemma saturate (pres : SmallCategories.Expected.presentable.{u}) (P : Pool κ) :
    ∃ Q : Pool κ, P.carrier ⊆ Q.carrier ∧ Step Q Q := by
  choose add ha using (grow (κ := κ) pres)
  let F := stages P add
  let Q := merge F
  have : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType (Cardinal.IsRegular.ne_zero Fact.out)
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder (Cardinal.IsRegular.aleph0_le Fact.out)
  refine ⟨Q,?_,?_⟩
  · intro x hx
    let i : κ.ord.ToType := Classical.arbitrary _
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    change x ∈ (stages P add i).carrier
    rw [stages_eq]
    exact Or.inl (Or.inl hx)
  intro A f h
  have h' (j : Vertex A.val.toSSet) : ∃ i, f.app _ j ∈ (F i).carrier :=
    Set.mem_iUnion.mp (h j)
  choose b hb using h'
  have size := levelBound A.property (op ⦋0⦌)
  obtain ⟨i,hi⟩ := exists_gt (IsCardinalFiltered.max b size)
  let R := prior P i (fun j _ => F j)
  have hr (j : Vertex A.val.toSSet) : f.app _ j ∈ R.carrier := by
    have lt := lt_of_le_of_lt (leOfHom (IsCardinalFiltered.toMax b size j)) hi
    exact Or.inr (Set.mem_iUnion.mpr ⟨⟨b j,lt⟩,hb j⟩)
  obtain ⟨c,hc,m⟩ := ha R A f hr
  refine ⟨c,hc,Set.mem_iUnion.mpr ⟨i,?_⟩⟩
  change apex f c ∈ (stages P add i).carrier
  rw [stages_eq]
  exact Or.inr m

lemma filteredOver (pres : SmallCategories.Expected.presentable.{u})
    {P : Pool κ} (h : Step P P) (y : Vertex Ambient.{u}) :
    FilteredAt κ (overSet P.carrier y : SSet) := by
  have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
  have : Ambient.{u}.Quasicategory := MotMapping.exponentials.2 _ _
  have : (Slice y).Quasicategory := pathsQuasi _ _
  refine ⟨fullQuasi _,fun K hk u => ?_⟩
  obtain ⟨A,⟨e⟩⟩ := represent K (κ := κ) hk
  let i := (overSet P.carrier y).ι
  obtain ⟨c,hc,m⟩ := h A ((e.hom ≫ u ≫ i) ≫ dom y)
    (fun k => onPart (u.app _ (e.hom.app _ k)))
  obtain ⟨v,a,w,s,t⟩ := sliceCone y (e.hom ≫ u ≫ i) c hc
  apply liftCocone _ u v (by rwa [w]) (e.inv ≫ a)
  · rw [Category.assoc,s,e.inv_hom_id_assoc]
  · rw [Category.assoc,t,comp_const]

end Hull

abbrev indexOf (G : Set (Vertex C)) (y : Vertex C) := (overSet G y : SSet)
abbrev diagram (G : Set (Vertex C)) (y : Vertex C) :=
  (overSet G y).ι ≫ dom y
abbrev augmentation (G : Set (Vertex C)) (y : Vertex C) :=
  (overSet G y).ι ≫ arrowTo y

lemma augmentationSource (G : Set (Vertex C)) (y : Vertex C) :
    augmentation G y ≫ src C = diagram G y := (endsOf (overSet G y).ι).1
lemma augmentationTarget (G : Set (Vertex C)) (y : Vertex C) :
    augmentation G y ≫ tgt C = SSet.const y :=
  (endsOf (overSet G y).ι).2.trans (comp_const _ _)

namespace Density
open MotFilteredCompactClosure MotCompact.Tests
variable {G : Set (Vertex C)} {x y : Vertex C}

abbrev Total (x y : Vertex C) (G : Set (Vertex C)) := total x (diagram G y)
abbrev stageAt (x y : Vertex C) (G : Set (Vertex C)) :=
  base (SSet.const x) (diagram G y)
abbrev incomingAt (x y : Vertex C) (G : Set (Vertex C)) :=
  leg (SSet.const x) (diagram G y)

lemma incomingEnds (x y : Vertex C) (G : Set (Vertex C)) :
    incomingAt x y G ≫ src C = SSet.const x ∧
    incomingAt x y G ≫ tgt C = stageAt x y G ≫ diagram G y := by
  have h := endsOf (𝟙 (Total x y G))
  rw [Category.id_comp,Category.id_comp,comp_const] at h
  exact h

def atObject (hx : x ∈ G) (y : Vertex C) : mappingSpace x y ⟶ indexOf G y :=
  intoPart (P := fun v => (dom y).app _ v ∈ G)
    (pack (f := 𝟙 C) (g := SSet.const y) (SSet.const x) (forgetEndpoints x y)
      (by rw [Category.comp_id]; exact (Mot.MappingUniversal.mem (𝟙 _)).1)
      (by rw [comp_const]; exact (Mot.MappingUniversal.mem (𝟙 _)).2))
    (by intro k; change (SSet.const x).app _ k ∈ G; rwa [constVertex])

lemma atObjectDom (hx : x ∈ G) (y : Vertex C) :
    atObject hx y ≫ diagram G y = SSet.const x := rfl

def sectionAt (hx : x ∈ G) (y : Vertex C) : mappingSpace x y ⟶ Total x y G :=
  pack (atObject hx y) (curry (SSet.const x))
    (by rw [src,← end_uncurry,uncurry_curry,comp_const,comp_const])
    (by rw [tgt,← end_uncurry,uncurry_curry,comp_const,atObjectDom])

lemma degSource {T : SSet.{u}} (a : T ⟶ Arr C) (s : a ≫ src C = SSet.const x) :
    deg 0 a ≫ edgeRestriction C 2 = curry (SSet.const x) := by
  rw [degConst 0 a a x 2 s (.inl ⟨rfl,rfl⟩)]
  apply uncurry_injective
  rw [act,uncurry_natural_right,comp_const,uncurry_curry]

lemma sectionHomotopy (hx : x ∈ G) (p : Total x y G ⟶ mappingSpace x y)
    (t : Total x y G ⟶ Tri C)
    (h₂ : t ≫ edgeRestriction C 2 = incomingAt x y G)
    (h₀ : t ≫ edgeRestriction C 0 = stageAt x y G ≫ augmentation G y)
    (h₁ : t ≫ edgeRestriction C 1 = p ≫ forgetEndpoints _ _) :
    MotMappingCopowers.Rel (p ≫ sectionAt hx y) (𝟙 _) := by
  let i := (overSet G y).ι
  let j := stageAt x y G
  let a := incomingAt x y G
  let b := p ≫ forgetEndpoints _ _
  have s : a ≫ src C = SSet.const x := (incomingEnds x y G).1
  have z : a ≫ tgt C = j ≫ diagram G y := (incomingEnds x y G).2
  obtain ⟨w,l,r⟩ := Square.glue (deg 1 b) t ((degId 1 b 1 (.inl rfl)).trans h₁.symm)
  obtain ⟨e,f,g⟩ := bundle (f := 𝟙 C) (g := SSet.const y) a w
    (by rw [← Square.left,r,h₂,act,CategoryTheory.Functor.map_id,Category.comp_id])
    (by rw [← Square.right,l]
        exact degConst 1 b a y 0 (Mot.MappingUniversal.mem p).2 (.inr ⟨rfl,rfl⟩))
  have es : e ≫ src _ = (p ≫ atObject hx y) ≫ i := by
    apply over_ext
    · change (e ≫ src _) ≫ base (𝟙 C) (SSet.const y) = p ≫ SSet.const x
      rw [src,← ev,f,s,comp_const]
    · change (e ≫ src _) ≫ leg (𝟙 C) (SSet.const y) = b
      rw [src,← ev,g,← Square.bottom,l,degId 1 b 2 (.inr rfl)]
  have et : e ≫ tgt _ = j ≫ i := by
    apply over_ext
    · change (e ≫ tgt _) ≫ base (𝟙 C) (SSet.const y) = j ≫ diagram G y
      rw [tgt,← ev,f,z]
    · change (e ≫ tgt _) ≫ leg (𝟙 C) (SSet.const y) = j ≫ augmentation G y
      rw [tgt,← ev,g,← Square.top,r,h₀]
  obtain ⟨q,qs,qt,qi⟩ := liftArrow _ _ _ e es et
  have qa : q ≫ act (diagram G y) = a := by
    rw [← Border.actComp q i (dom y),qi]; exact f
  obtain ⟨d,u,v⟩ := Square.glue (deg 0 a) (deg 0 a) rfl
  obtain ⟨h,hj,ha⟩ := bundle (f := SSet.const x) (g := diagram G y) q d
    (by rw [← Square.left,v]; exact degConst 0 a q x 2 s (.inl ⟨rfl,rfl⟩))
    (by rw [← Square.right,u,degId 0 a 0 (.inl rfl),qa])
  have hs : h ≫ src _ = p ≫ sectionAt hx y := by
    apply over_ext
    · change (h ≫ src _) ≫ stageAt x y G = p ≫ atObject hx y
      unfold stageAt
      rw [src,← ev,hj,qs]
    · change (h ≫ src _) ≫ incomingAt x y G = p ≫ curry (SSet.const x)
      unfold incomingAt
      rw [src,← ev,ha,← Square.bottom,u,degSource a s]
      apply uncurry_injective
      rw [uncurry_natural_left,uncurry_curry,uncurry_curry,comp_const]
  have ht : h ≫ tgt _ = 𝟙 _ := by
    apply over_ext
    · change (h ≫ tgt _) ≫ stageAt x y G = j
      unfold stageAt
      rw [tgt,← ev,hj,qt]
    · change (h ≫ tgt _) ≫ incomingAt x y G = a
      unfold incomingAt
      rw [tgt,← ev,ha,← Square.top,v,degId 0 a 0 (.inl rfl)]
  exact .rel _ _ ⟨(β_ _ _).hom ≫ uncurry h,
    by rw [src,← end_uncurry] at hs; exact hs,
    by rw [tgt,← end_uncurry] at ht; exact ht⟩

lemma compositeWeak [C.Quasicategory] (hx : x ∈ G) (p : Total x y G ⟶ mappingSpace x y)
    (t : Total x y G ⟶ Tri C)
    (h₂ : t ≫ edgeRestriction C 2 = incomingAt x y G)
    (h₀ : t ≫ edgeRestriction C 0 = stageAt x y G ≫ augmentation G y)
    (h₁ : t ≫ edgeRestriction C 1 = p ≫ forgetEndpoints _ _) :
    Mot.WeakEquivalence p := by
  apply (MotCompact.Tests.weak _).mp
  apply ofInverse p (sectionAt hx y) (sectionHomotopy hx p t h₂ h₀ h₁)
  let a := forgetEndpoints x y
  apply MotCompact.Reflect.same (sectionAt hx y ≫ t) (deg 0 a)
  · rw [Category.assoc,h₁,Category.assoc]
  · rw [degId 0 a 1 (.inr rfl),Category.id_comp]
  · rw [Category.assoc,h₀,degId 0 a 0 (.inl rfl)]
    rfl
  · rw [Category.assoc,h₂,degSource a (Mot.MappingUniversal.mem (𝟙 _)).1]
    rfl

/-- A jointly conservative collection of corepresentable functors.
Only the existence of an isomorphism of the endpoints will be needed. -/
def Detects (P : Set (Vertex C)) : Prop :=
  ∀ (z y : Vertex C) (p : Vertex (Arr C)), (src C).app _ p = z → (tgt C).app _ p = y →
    (∀ x ∈ P, ∃ (m : mappingSpace x z ⟶ mappingSpace x y) (b : mappingSpace x z ⟶ Tri C),
      Mot.WeakEquivalence m ∧ b ≫ edgeRestriction C 2 = forgetEndpoints _ _ ∧
      b ≫ edgeRestriction C 0 = SSet.const p ∧ b ≫ edgeRestriction C 1 = m ≫ forgetEndpoints _ _) →
    Nonempty (SSet.HomotopyCategory.mk z ≅ SSet.HomotopyCategory.mk y)

lemma testAt [C.Quasicategory] (hx : x ∈ G) (c : Vertex (cocones (diagram G y)))
    (hc : PreservesAt x _ c) (p : Vertex (Arr C)) (s : (src C).app _ p = apex _ c)
    (t : (tgt C).app _ p = y) (a : indexOf G y ⟶ Tri C)
    (a₁ : a ≫ edgeRestriction C 1 = augmentation G y)
    (a₀ : a ≫ edgeRestriction C 0 = SSet.const p)
    (a₂ : a ≫ edgeRestriction C 2 = legs _ c) :
    ∃ (m : mappingSpace x (apex _ c) ⟶ mappingSpace x y)
      (b : mappingSpace x (apex _ c) ⟶ Tri C),
      Mot.WeakEquivalence m ∧ b ≫ edgeRestriction C 2 = forgetEndpoints _ _ ∧
      b ≫ edgeRestriction C 0 = SSet.const p ∧ b ≫ edgeRestriction C 1 = m ≫ forgetEndpoints _ _ := by
  let j := stageAt x y G
  let d := incomingAt x y G
  obtain ⟨u,u₂,u₀⟩ := Comparison.compose d (j ≫ legs _ c)
    (by rw [Category.assoc,(legEnds _ c).1]; exact (incomingEnds _ _ _).2)
  let q := restrictTo (x := x) (y := apex _ c) (u ≫ edgeRestriction C 1)
    (by rw [(faceEnds u).1,u₂]; exact (incomingEnds _ _ _).1)
    (by rw [(faceEnds u).2.1,u₀,Category.assoc,(legEnds _ c).2,comp_const])
  have hq : Mot.WeakEquivalence q := (testTriangle x _ c u u₂ u₀ q rfl).mp hc
  obtain ⟨v,v₂,v₀⟩ := Comparison.compose d (j ≫ augmentation G y)
    (by rw [Category.assoc,augmentationSource]; exact (incomingEnds _ _ _).2)
  let w := restrictTo (x := x) (y := y) (v ≫ edgeRestriction C 1)
    (by rw [(faceEnds v).1,v₂]; exact (incomingEnds _ _ _).1)
    (by rw [(faceEnds v).2.1,v₀,Category.assoc,augmentationTarget,comp_const])
  have hw := compositeWeak hx w v v₂ v₀ rfl
  obtain ⟨l,l₀,l₁,l₂⟩ := MotCompact.Reflect.paste (j ≫ a) v u
    (by rw [Category.assoc,a₁,v₀]) (by rw [Category.assoc,a₂,u₀]) (by rw [v₂,u₂])
  obtain ⟨b,b₂,b₀⟩ := Comparison.compose (forgetEndpoints x (apex _ c)) (SSet.const p)
    (by rw [const_comp,s]; exact (Mot.MappingUniversal.mem (𝟙 _)).2)
  let m := restrictTo (x := x) (y := y) (b ≫ edgeRestriction C 1)
    (by rw [(faceEnds b).1,b₂]; exact (Mot.MappingUniversal.mem (𝟙 _)).1)
    (by rw [(faceEnds b).2.1,b₀,const_comp,t])
  refine ⟨m,b,?_,b₂,b₀,rfl⟩
  apply (MotCompact.Tests.weak _).mp
  apply (cancelLeft q m ((MotCompact.Tests.weak _).mpr hq)).mp
  apply (MotCompact.Tests.weak _).mpr
  apply MotCompact.Reflect.weakRelated _ hw
  apply MotCompact.Reflect.same (q ≫ b) l
  · rw [Category.assoc]; rfl
  · exact l₁
  · rw [Category.assoc,b₀,comp_const,l₀,Category.assoc,a₀,comp_const]
  · rw [Category.assoc,b₂,l₂]; rfl

lemma dense [C.Quasicategory] {P : Set (Vertex C)} (det : Detects P)
    (inc : P ⊆ G) (κ : Cardinal.{v}) (hp : ∀ x ∈ P, CompactAt κ x)
    (sm : Small.{v} (indexOf G y).N) (fil : FilteredAt κ (indexOf G y))
    (col : HasSmallColimits.{u,v} C) :
    ∃ c, IsColimit (diagram G y) c ∧ apex _ c = y := by
  obtain ⟨c,hc⟩ := col _ sm (diagram G y)
  obtain ⟨a,p,a₁,a₀,s,t,a₂⟩ := factorTriangle _ c hc y (augmentation G y)
    (augmentationSource G y) (augmentationTarget G y)
  obtain ⟨e⟩ := det _ y p s t (fun x hx =>
    testAt (inc hx) c (hp x hx _ sm fil _ _ hc) p s t a a₁ a₀ a₂)
  exact MotCompact.Reflect.moveColimit _ c hc y e

end Density

lemma generatorsOfTests (pres : SmallCategories.Expected.presentable.{u})
    (κ : Cardinal.{u}) (reg : κ.IsRegular) (P : Hull.Pool κ)
    (det : Density.Detects P.carrier) :
    DiagramGenerators.Expected.generators.{u} := by
  have : Fact κ.IsRegular := ⟨reg⟩
  have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
  have : Ambient.{u}.Quasicategory := MotMapping.exponentials.2 _ _
  have col : HasSmallColimits.{u+1,u} Ambient.{u} := by
    intro J sm f
    obtain ⟨c,hc,_⟩ := MotMappingPointwise.Family.jointOfFamily 0 f (pres.2 J sm)
    exact ⟨c,hc⟩
  obtain ⟨Q,h,step⟩ := Hull.saturate pres P
  refine ⟨κ,reg,Q.carrier,Q.small,Q.compact,fun y => ?_⟩
  have sm := Size.smallSlice Q.small y
  have fil := Hull.filteredOver pres step y
  exact ⟨_,sm,fil,diagram Q.carrier y,fun j => onPart j,
    Density.dense det h κ P.compact sm fil col⟩

namespace Free
open MotYonedaFree.Coherence MotYonedaFree.Coherence.Patch MotYonedaFree.Transport
variable {A B E K Y : SSet.{u}} {i : A ⟶ B} {σ : Y ⟶ B} {b : A ⊗ Y ⟶ E}

/-- Partial cocones with no universality required outside the specified
starting vertices. -/
structure Part (i : A ⟶ B) (σ : Y ⟶ B) (b : A ⊗ Y ⟶ E) where
  dom : Y.Subcomplex
  val : Patch i σ b dom

instance : Preorder (Part i σ b) where
  le p q := p.val.Extends q.val
  le_refl _ := ⟨le_rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  le_trans _ _ _ h k := ⟨h.le.trans k.le,fun y m => (k.obj y _).trans (h.obj y m),
    fun y m z e => (k.line y _ z e).trans (h.line y m z e)⟩

lemma upper (c : Set (Part i σ b)) (hc : IsChain (· ≤ ·) c) :
    ∃ p, ∀ d ∈ c, d ≤ p := by
  let D : Y.Subcomplex := {
    obj n := {x | ∃ p ∈ c, x ∈ p.dom.obj n}
    map := by
      rintro n m g x ⟨p,hp,h⟩
      exact ⟨p,hp,p.dom.map g h⟩ }
  have pick {n} (x : Y.obj n) (h : x ∈ D.obj n) : ∃ p : c, x ∈ p.val.dom.obj n := by
    obtain ⟨p,hp,k⟩ := h
    exact ⟨⟨p,hp⟩,k⟩
  let a {n} (x : Y.obj n) (h : x ∈ D.obj n) :=
    (pick x h).choose.val.val.apex x (pick x h).choose_spec
  let l {n} (x : Y.obj n) (h : x ∈ D.obj n) z e :=
    (pick x h).choose.val.val.leg x (pick x h).choose_spec z e
  have matchAt {n} (x : Y.obj n) (h : x ∈ D.obj n) (p : c) (m : x ∈ p.val.dom.obj n) :
      a x h = p.val.val.apex x m ∧ ∀ z e, l x h z e = p.val.val.leg x m z e := by
    rcases hc.total p.property (pick x h).choose.property with u|u
    · exact ⟨u.obj _ _,u.line _ _⟩
    · exact ⟨(u.obj _ _).symm,fun z e => (u.line _ _ z e).symm⟩
  let q : Patch i σ b D := {
    apex := a
    leg := l
    an := by
      intro n m g x h
      let p := (pick x h).choose
      exact (p.val.val.an g x (pick x h).choose_spec).trans
        (matchAt _ (D.map g h) p (p.val.dom.map g (pick x h).choose_spec)).1.symm
    ln := by
      intro n m g x h z e
      let p := (pick x h).choose
      exact (p.val.val.ln g x (pick x h).choose_spec z e).trans
        ((matchAt _ (D.map g h) p (p.val.dom.map g (pick x h).choose_spec)).2 _ _).symm
    left := fun x h z e => (pick x h).choose.val.val.left _ _ z e
    right := fun x h z e => (pick x h).choose.val.val.right _ _ z e }
  exact ⟨⟨D,q⟩,fun d hd => ⟨fun _ _ m => ⟨d,hd,m⟩,
    fun x m => (matchAt x ⟨d,hd,m⟩ ⟨d,hd⟩ m).1,fun x m => (matchAt x ⟨d,hd,m⟩ ⟨d,hd⟩ m).2⟩⟩

variable {S : K.Subcomplex} {b₀ : A ⊗ K ⟶ E}

lemma promote {X : SSet.{u}} {U V : X.Subcomplex} {m n : ℕ}
    (a : X _⦋m⦌) (ha : a ∈ U.obj _) (na : a ∉ V.obj _) (h : m ≤ n) :
    ∃ b : X _⦋n⦌, b ∈ U.obj _ ∧ b ∉ V.obj _ := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨a,ha,na⟩
  | succ n _ ih =>
    obtain ⟨b,hb,nb⟩ := ih
    refine ⟨X.σ 0 b,U.map _ hb,fun u => nb ?_⟩
    have w : X.δ 0 (X.σ 0 b) ∈ V.obj _ := V.map _ u
    exact (show X.δ (Fin.castSucc (0 : Fin (n+1))) (X.σ 0 b) = b from δ_comp_σ_self_apply 0 b) ▸ w

set_option maxHeartbeats 600000 in
lemma extendParam [B.Quasicategory] [E.Quasicategory]
    (hs : ∀ x : Vertex B, Small.{v} (elements i x).N)
    (he : HasSmallColimits.{u,v} E)
    (p : Patch i (fst B K) (input B b₀) (param B S))
    (P : Vertex K → Prop) (st : Start S P)
    (hp : ∀ t : Vertex K, P t → t ∈ S.obj _)
    (init : ∀ (y : Vertex (B ⊗ K)) h, P y.2 → p.UniversalAt y h) :
    p.Solves := by
  let R (U : B.Subcomplex) := U.unionProd S
  let stages := {q : Part i (fst B K) (input B b₀) | ∃ U, q.dom = R U}
  let start : Part i (fst B K) (input B b₀) := ⟨_,p⟩
  have hstart : start ∈ stages := by
    refine ⟨⊥,?_⟩
    ext n y
    exact ⟨fun h => Or.inl ⟨trivial,h⟩,fun h => h.elim (fun k => k.2) (fun k => k.1.elim)⟩
  have bound (c : Set (Part i (fst B K) (input B b₀))) (sub : c ⊆ stages)
      (chain : IsChain (· ≤ ·) c) (d) (hd : d ∈ c) : ∃ ub ∈ stages, ∀ q ∈ c, q ≤ ub := by
    obtain ⟨w,hw⟩ := upper c chain
    choose U hU using fun q : c => (show ∃ V, q.val.dom = R V from sub q.property)
    let V := ⨆ q, U q
    have l (q : c) : q.val.dom ≤ R V := by
      rw [hU]
      intro n y hy
      exact (Subcomplex.mem_unionProd_iff _ _ _).mpr
        (((Subcomplex.mem_unionProd_iff _ _ _).mp hy).imp_right (fun k => (le_iSup U q) _ k))
    have le : R V ≤ w.dom := by
      intro n y hy
      rcases (Subcomplex.mem_unionProd_iff _ _ _).mp hy with h|h
      · apply (hw d hd).le n
        rw [hU ⟨d,hd⟩]
        exact (Subcomplex.mem_unionProd_iff _ _ _).mpr (.inl h)
      · obtain ⟨q,hq⟩ := (show ∃ q, y.1 ∈ (U q).obj n by simpa [V] using h)
        apply (hw q.val q.property).le n
        rw [hU]
        exact (Subcomplex.mem_unionProd_iff _ _ _).mpr (.inr hq)
    let a : Patch i (fst B K) (input B b₀) (R V) :=
      { apex := fun y h => w.val.apex y (le _ h)
        leg := fun y h => w.val.leg y (le _ h)
        an := fun g y h => w.val.an g y (le _ h)
        ln := fun g y h => w.val.ln g y (le _ h)
        left := fun y h => w.val.left y (le _ h)
        right := fun y h => w.val.right y (le _ h) }
    exact ⟨⟨R V,a⟩,⟨V,rfl⟩,fun q hq =>
      ⟨l ⟨q,hq⟩,(hw q hq).obj,(hw q hq).line⟩⟩
  obtain ⟨⟨D,a⟩,pa,⟨⟨V,e⟩,mx⟩⟩ := zorn_le_nonempty₀ stages bound start hstart
  change D = R V at e
  subst D
  change p.Extends a at pa
  suffices R V = ⊤ by
    exact (show ∀ (L : (B ⊗ K : SSet).Subcomplex) (q : Patch i _ _ L),
        p.Extends q → L = ⊤ → p.Solves from by
          rintro _ q u rfl; exact ⟨q,u⟩) _ a pa this
  by_contra ne
  obtain ⟨m,y,hy⟩ : ∃ m, ∃ y : (B ⊗ K : SSet).obj m, y ∉ (R V).obj m := by
    by_contra! h; exact ne (top_unique (fun m y _ => h m y))
  have nov : ¬ ⊤ ≤ V := fun h => hy ((Subcomplex.mem_unionProd_iff _ _ _).mpr
    (.inr (h _ (Set.mem_univ _))))
  obtain ⟨n,x,hx⟩ := Stage.missing V nov
  let α := SSet.yonedaEquiv.symm x.val
  let r := α ▷ K
  let W := V ⊔ Subcomplex.range α
  have lens {l} (z : (domain K n).obj l) :
      r.app l z ∈ (R V).obj l ↔ z ∈ (rim n S).obj l := by
    erw [Subcomplex.mem_unionProd_iff,rim,Subcomplex.mem_unionProd_iff,← hx]; rfl
  have l : rim n S ≤ (R V).preimage r := fun _ z => (lens z).mpr
  have inj {m} (z w : (domain K n).obj m) (h : z ∉ (rim n S).obj m)
      (e : r.app m z = r.app m w) : z = w := by
    have miss : z.1 ∉ (∂Δ[n]).obj _ :=
      fun k => h ((Subcomplex.mem_unionProd_iff _ _ _).mpr (.inr k))
    have eq : α.app _ z.1 = α.app _ w.1 := congrArg (fun v => v.1) e
    refine Prod.ext ?_ (congrArg (fun v => v.2) e)
    obtain ⟨f,hf⟩ := stdSimplex.objEquiv.symm.surjective z.1
    obtain ⟨g,hg⟩ := stdSimplex.objEquiv.symm.surjective w.1
    rw [← hf] at miss eq ⊢
    rw [← hg] at eq ⊢
    have : Epi f := SimplexCategory.epi_iff_surjective.mpr (not_not.mp miss)
    exact congrArg stdSimplex.objEquiv.symm (B.unique_nonDegenerate_map _ f x rfl g x eq)
  have old : R V ≤ R W := fun _ _ h => (Subcomplex.mem_unionProd_iff _ _ _).mpr
    (((Subcomplex.mem_unionProd_iff _ _ _).mp h).imp_right Or.inl)
  have inside {m} (z : (domain K n).obj m) : r.app m z ∈ (R W).obj m :=
    (Subcomplex.mem_unionProd_iff _ _ _).mpr (.inr (.inr ⟨z.1,rfl⟩))
  have cover {m} (z : (B ⊗ K : SSet).obj m) (h : z ∈ (R W).obj m)
      (u : z ∉ (R V).obj m) : ∃ w, r.app m w = z := by
    rcases (Subcomplex.mem_unionProd_iff _ _ z).mp h with h|h|⟨w,h⟩
    · exact (u ((Subcomplex.mem_unionProd_iff _ _ _).mpr (.inl h))).elim
    · exact (u ((Subcomplex.mem_unionProd_iff _ _ _).mpr (.inr h))).elim
    · exact ⟨(w,z.2),Prod.ext h rfl⟩
  obtain ⟨q,eq⟩ := Patch.simplex hs he n α b₀ S P st (a.pull r l)
    (fun k h pk => pullUniv a r l _ h (pa.univ (init (r.app _ (zeroV n,k)) (hp k pk) pk)))
  obtain ⟨d,ad,_⟩ := a.attach r l (fun _ z => (lens z).mp) inj old inside cover q eq
  have back : d.Extends a := mx (y := ⟨_,d⟩) ⟨W,rfl⟩ ad
  have noS : y.2 ∉ S.obj m := fun h => hy ((Subcomplex.mem_unionProd_iff _ _ _).mpr (.inl h))
  have new : x.val ∈ W.obj _ := Or.inr (by
    unfold α; rw [Subcomplex.range_eq_ofSimplex,Equiv.apply_symm_apply]
    exact (Subcomplex.ofSimplex_le_iff _ _).mp le_rfl)
  have nx : x.val ∉ V.obj _ := by
    intro h
    have r : SSet.yonedaEquiv (𝟙 Δ[n]) ∈ (V.preimage (SSet.yonedaEquiv.symm x.val)).obj (op ⦋n⦌) := by
      change α.app _ (SSet.yonedaEquiv (𝟙 Δ[n])) ∈ V.obj _
      rw [← SSet.yonedaEquiv_comp,Category.id_comp]
      unfold α; rw [Equiv.apply_symm_apply]; exact h
    rw [hx] at r
    exact r Function.surjective_id
  obtain ⟨z,hz,nz⟩ := promote x.val new nx (le_max_left n m.unop.len)
  obtain ⟨k,_,nk⟩ := promote (X := K) (U := ⊤) (m := m.unop.len) y.2 trivial noS
    (le_max_right n m.unop.len)
  have t := back.le _ (show (z,k) ∈ (R W).obj (op ⦋max n m.unop.len⦌) from
    (Subcomplex.mem_unionProd_iff _ _ _).mpr (.inr hz))
  exact nz (((Subcomplex.mem_unionProd_iff _ _ _).mp t).resolve_left nk)

open MotMappingPointwise.Border
abbrev restriction (i : A ⟶ B) (E : SSet.{u}) := (pre (Coherence.over i)).app E
abbrev Left (i : A ⟶ B) (x : Vertex E) :=
  paths (SSet.const (Named (SSet.const (X := Coherence.Comma i) x))) (restriction i E)
variable {x : Vertex E}

def val (a : K ⟶ Left i x) := uncurry (a ≫ base _ _)
def linesOf (a : K ⟶ Left i x) := Border.swap (a ≫ leg _ _)

lemma make (v : B ⊗ K ⟶ E) (w : Coherence.Comma i ⊗ K ⟶ Arr E)
    (s : w ≫ src _ = SSet.const x) (t : w ≫ tgt _ = (Coherence.over i ▷ K) ≫ v) :
    ∃ a : K ⟶ Left i x, val a = v ∧ linesOf a = w := by
  obtain ⟨e,rfl⟩ := Border.swapSurj w
  let y := Named (SSet.const (X := Coherence.Comma i) x)
  have l : e ≫ src _ = curry v ≫ SSet.const y := by
    apply uncurry_injective
    rw [src,← Border.swapEnd,s,comp_const]
    unfold y
    rw [namedEq,comp_const]
  have r : e ≫ tgt _ = curry v ≫ restriction i E := by
    apply uncurry_injective
    rw [tgt,← Border.swapEnd,restriction,uncurry_pre_app,uncurry_curry,t]
  exact ⟨pack (curry v) e l r,uncurry_curry _,rfl⟩

lemma valPre {T : SSet.{u}} (a : K ⟶ Left i x) (f : T ⟶ K) :
    val (f ≫ a) = (B ◁ f) ≫ val a := by rw [val,Category.assoc,uncurry_natural_left]; rfl

lemma linesPre {T : SSet.{u}} (a : K ⟶ Left i x) (f : T ⟶ K) :
    linesOf (f ≫ a) = (Coherence.Comma i ◁ f) ≫ linesOf a := by
  rw [linesOf,Category.assoc,Border.swapLeft]; rfl

lemma lineSrc (a : K ⟶ Left i x) : linesOf a ≫ src _ = SSet.const x := by
  rw [linesOf,src,Border.swapEnd,(endsOf a).1,comp_const,namedEq,comp_const]

lemma lineTgt (a : K ⟶ Left i x) :
    linesOf a ≫ tgt _ = (Coherence.over i ▷ K) ≫ val a := by
  rw [linesOf,tgt,Border.swapEnd,(endsOf a).2,uncurry_pre_app]; rfl

def Best (d : Vertex (Left i x)) : Prop :=
  ∀ (z : Vertex B) (k : elements i z ⟶ Coherence.Comma i),
    k ≫ Frame.proj = SSet.const z → k ≫ Frame.tip = objects i z → k ≫ Frame.line = arrows i z →
    ConeAt (SSet.const x) ((val (SSet.const (X := pt) d)).app _ (z,PUnit.unit))
      (k ≫ atParam (Coherence.Comma i) (K := pt.{u}) PUnit.unit ≫ linesOf (SSet.const d))

lemma bestExists [B.Quasicategory] [E.Quasicategory]
    (hs : ∀ z : Vertex B, Small.{v} (elements i z).N)
    (he : HasSmallColimits.{u,v} E) (x : Vertex E) : ∃ d : Vertex (Left i x), Best d := by
  let b := SSet.const (X := A ⊗ pt) x
  let S : pt.{u}.Subcomplex := ⊥
  let R : B.Subcomplex := ⊥
  have empty {n} {z : (B ⊗ pt : SSet).obj n} (h : z ∈ (R.unionProd S).obj n) : False :=
    h.elim (fun a => a.2) (fun a => a.1)
  let p : Stage i b S := {
    region := R
    data := {
      apex := fun _ h => (empty h).elim
      leg := fun _ h => (empty h).elim
      an := fun _ _ h => (empty h).elim
      ln := fun _ _ h => (empty h).elim
      left := fun _ h => (empty h).elim
      right := fun _ h => (empty h).elim }
    valid := fun _ h => (empty h).elim }
  obtain ⟨q,_,hq⟩ := Stage.complete hs he p
  have H := resultCones q hq
  obtain ⟨a,l,r⟩ := make (x := x) q.result q.lines (H.left.trans (comp_const _ _)) H.right
  refine ⟨a.app _ PUnit.unit,?_⟩
  intro z k s t u
  have w := H.fibers PUnit.unit z k s t u
  unfold b at w
  rw [comp_const,comp_const,paramZero] at w
  rw [← MotCompact.Reflect.constPt a,l,r]
  exact w

def patchFrom (v : B ⊗ (S : SSet) ⟶ E) (w : Coherence.Comma i ⊗ (S : SSet) ⟶ Arr E)
    (l : w ≫ src E = SSet.const x) (r : w ≫ tgt E = (Coherence.over i ▷ (S : SSet)) ≫ v) :
    Patch i (fst B K) (input B (SSet.const (X := A ⊗ K) x)) (param B S) where
  apex y h := v.app _ (y.1,⟨y.2,h⟩)
  leg y h z _ := w.app _ (z,⟨y.2,h⟩)
  an := by
    intro n m g y h
    exact (NatTrans.naturality_apply v g (show (B ⊗ (S : SSet) : SSet).obj n from
      (y.1,⟨y.2,h⟩))).symm
  ln := by
    intro n m g y h z e
    exact (NatTrans.naturality_apply w g
      (show (Coherence.Comma i ⊗ (S : SSet) : SSet).obj n from (z,⟨y.2,h⟩))).symm
  left := by intro n y h z e; exact evalEq l (z,⟨y.2,h⟩)
  right := by
    intro n y h z e
    exact (evalEq r (z,⟨y.2,h⟩)).trans
      (congrArg (fun u => v.app n (u,⟨y.2,h⟩)) e)

abbrev onBoundary (a : (S : SSet) ⟶ Left i x) :=
  patchFrom (val a) (linesOf a) (lineSrc a) (lineTgt a)

set_option maxHeartbeats 500000 in
lemma bestAt (a : (S : SSet) ⟶ Left i x) (y : Vertex (B ⊗ K)) (h : y ∈ (param B S).obj _)
    (best : Best (a.app _ ⟨y.2,h⟩)) : (onBoundary a).UniversalAt y h := by
  obtain ⟨z,t⟩ := y
  intro u k l r d e
  change z = u at e
  subst u
  have w := best z k l r d
  rw [← const_comp,linesPre,valPre] at w
  change ConeAt _ ((val a).app _ (z,(SSet.const (X := pt) (⟨t,h⟩ : Vertex (S : SSet))).app _ PUnit.unit))
    (k ≫ atParam _ (⟨t,h⟩ : Vertex (S : SSet)) ≫ linesOf a) at w
  rw [constVertex] at w
  refine ⟨k ≫ atParam _ (⟨t,h⟩ : Vertex (S : SSet)) ≫ linesOf a,?_,?_⟩
  · have eq : objects i z ≫ atParam A (K := B ⊗ K) (z,t) ≫ input B (SSet.const (X := A ⊗ K) x) = SSet.const x := by
      unfold input; rw [comp_const,comp_const,comp_const]
    rw [eq]; exact w
  · intro n v w' hw ha g
    subst w'
    rfl

lemma extendLeft [B.Quasicategory] [E.Quasicategory]
    (hs : ∀ z : Vertex B, Small.{v} (elements i z).N)
    (he : HasSmallColimits.{u,v} E)
    (a : (S : SSet) ⟶ Left i x)
    (P : Vertex K → Prop) (st : Start S P)
    (hp : ∀ t : Vertex K, P t → t ∈ S.obj _)
    (init : ∀ (t : Vertex K) (h : t ∈ S.obj _), P t → Best (a.app _ ⟨t,h⟩)) :
    ∃ d : K ⟶ Left i x, S.ι ≫ d = a := by
  obtain ⟨q,hq⟩ := extendParam hs he (onBoundary a) P st hp
    (fun y h hy => bestAt a y h (init _ _ hy))
  have s : q.lines ≫ src E = SSet.const x := by
    ext n z
    exact q.left ((Coherence.over i).app n z.1,z.2) trivial z.1 rfl
  have t : q.lines ≫ tgt E = (Coherence.over i ▷ K) ≫ q.result := by
    ext n z
    exact q.right ((Coherence.over i).app n z.1,z.2) trivial z.1 rfl
  obtain ⟨d,l,r⟩ := make q.result q.lines s t
  refine ⟨d,over_ext (uncurry_injective ?_) (Border.swapInj ?_)⟩
  · change val (S.ι ≫ d) = val a
    rw [valPre,l]
    ext n y
    exact hq.obj (y.1,y.2.val) y.2.property
  · change linesOf (S.ι ≫ d) = linesOf a
    rw [linesPre,r]
    ext n y
    exact hq.line ((Coherence.over i).app n y.1,y.2.val) y.2.property y.1 rfl

lemma initial [B.Quasicategory] [E.Quasicategory]
    (hs : ∀ z : Vertex B, Small.{v} (elements i z).N)
    (he : HasSmallColimits.{u,v} E) (a : Vertex (Left i x)) (ha : Best a) :
    Universal 0 a := by
  intro y n f
  let D := ∂Δ[n]
  let U := rim 1 D
  let L := SSet.const (X := Δ[n]) a
  let R := SSet.const (X := Δ[n]) y
  let e := f ≫ forgetEndpoints _ _
  have square : (∂Δ[1].ι ▷ (D : SSet)) ≫ uncurry e =
      (bd ◁ D.ι) ≫ uncurry (pairEnds L R) := by
    rw [← uncurry_pre_app,← uncurry_natural_left,pairPre]
    apply congrArg uncurry
    apply (pairIff _ _ _).mpr
    unfold L R
    rw [comp_const,comp_const]
    exact Mot.MappingUniversal.mem f
  let Q := Subcomplex.unionProd.isPushout ∂Δ[1] D
  let d := Q.desc _ _ square
  have l := Q.inl_desc _ _ square
  have r : Subcomplex.unionProd.ι₂ ∂Δ[1] D ≫ d = uncurry (pairEnds L R) := Q.inr_desc _ _ square
  have h : Start D (fun _ => True) := fun _ _ _ => trivial
  obtain ⟨g,hg⟩ := extendLeft (S := U) hs he d _ (nextStart h)
    (fun t _ => (Subcomplex.mem_unionProd_iff _ _ _).mpr
      (.inr (by rw [boundary_obj_eq_univ 0 1]; trivial))) (by
      rintro ⟨t,z⟩ hz ⟨ht,_⟩
      change t = _ at ht
      subst t
      rw [pairEnds,uncurry_curry] at r
      have u := ConcreteCategory.congr_hom (NatTrans.congr_app r (op ⦋0⦌))
        (show Vertex (bd ⊗ Δ[n]) from (((MotKan.ins Δ[n] 0).app _ z).2,z))
      have eq : d.app _ ⟨(time 0 _,z),hz⟩ = a := u.trans (constVertex a z)
      rw [eq]; exact ha)
  have h₀ : (Δ[1] ◁ D.ι) ≫ g = uncurry e := by
    rw [← Subcomplex.unionProd.ι₁_ι,Category.assoc,hg]; exact l
  have h₁ : (∂Δ[1].ι ▷ Δ[n]) ≫ g = uncurry (pairEnds L R) := by
    rw [← Subcomplex.unionProd.ι₂_ι,Category.assoc,hg]; exact r
  have ends := (pairIff L R (curry g)).mp
    (uncurry_injective (by rw [uncurry_pre_app,uncurry_curry,h₁]))
  refine ⟨restrictTo (curry g) ends.1 ends.2,mapExt ?_⟩
  change D.ι ≫ curry g = e
  apply uncurry_injective
  rw [uncurry_natural_left,uncurry_curry,h₀]
end Free
namespace AtInitial
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore SSet
open GeoVolumeTwo.MotYonedaFree Transport Contraction
open GeoVolumeTwo.MotMappingPointwise Family MappingUniversal Pointwise Pointwise.Comparison
open GeoVolumeTwo.MotMappingCopowers hiding turn
open MonoidalClosed Diagram
open GeoVolumeTwo.MotMappingPointwise.Border
set_option maxHeartbeats 250000

variable {A C J : SSet.{u}}

/-- A contraction starting at the section gives an equivalence on maps
out of fixed objects. Its inverse extends an arrow by the section and
then composes with the component of the contraction at the target. -/
lemma restrict_weak [A.Quasicategory] [C.Quasicategory] {r : C ⟶ A} {g : A ⟶ C}
    (H : C ⟶ Arr C) (s : H ≫ src C = r ≫ g) (t : H ≫ tgt C = 𝟙 _)
    (rg : g ≫ r = 𝟙 A)
    (x y : Vertex C) (hx : g.app (op ⦋0⦌) (r.app (op ⦋0⦌) x) = x)
    (v : H.app (op ⦋0⦌) x = frozen Δ[1] x)
    (u : (act r).app (op ⦋0⦌) (H.app (op ⦋0⦌) y) = frozen Δ[1] (r.app (op ⦋0⦌) y)) :
    Mot.WeakEquivalence (onMaps r x y) := by
  have := mappingKan (r.app (op ⦋0⦌) x) (r.app (op ⦋0⦌) y)
  have := mappingKan x y
  let p := forgetEndpoints x y
  let d := forgetEndpoints (r.app (op ⦋0⦌) x) (r.app (op ⦋0⦌) y)
  have ps : p ≫ src C = SSet.const x := (mem (𝟙 _)).1
  have pt : p ≫ tgt C = SSet.const y := (mem (𝟙 _)).2
  have ds : d ≫ src A = SSet.const (r.app (op ⦋0⦌) x) := (mem (𝟙 _)).1
  have dt : d ≫ tgt A = SSet.const (r.app (op ⦋0⦌) y) := (mem (𝟙 _)).2
  have sy := ConcreteCategory.congr_hom (NatTrans.congr_app s (op ⦋0⦌)) y
  have ty := ConcreteCategory.congr_hom (NatTrans.congr_app t (op ⦋0⦌)) y
  simp only [NatTrans.comp_app,ConcreteCategory.comp_apply,NatTrans.id_app,ConcreteCategory.id_apply] at sy ty
  obtain ⟨j,l,m⟩ := Pointwise.Comparison.compose (d ≫ act g) (SSet.const (H.app (op ⦋0⦌) y))
    (by rw [const_comp,sy,tgt,ev,dt,const_comp])
  let a := restrictTo (j ≫ edgeRestriction C 1) (x := x) (y := y)
    (by rw [(faceEnds j).1,l,src,ev,ds,const_comp,hx])
    (by rw [(faceEnds j).2.1,m,const_comp,ty])
  apply isoOfInverse (onMaps r x y) a
  · let W := p ≫ act H
    have b : Square.tri W 0 ≫ edgeRestriction C 2 = SSet.const (frozen Δ[1] x) := by
      unfold W; rw [Square.bottom,src,ev,ps,const_comp,v]
    have e : Square.tri W 0 ≫ edgeRestriction C 0 = p := by
      unfold W; rw [Square.right,actComp,t,act,CategoryTheory.Functor.map_id,Category.comp_id]
    have k : Square.tri W 1 ≫ edgeRestriction C 2 = p ≫ act (r ≫ g) := by
      unfold W; rw [Square.left,actComp,s]
    have w : Square.tri W 1 ≫ edgeRestriction C 0 = SSet.const (H.app (op ⦋0⦌) y) := by
      unfold W; rw [Square.top,tgt,ev,pt,const_comp]
    let h := restrictTo (Square.tri W 0 ≫ edgeRestriction C 1) (x := x) (y := y)
      (by rw [(faceEnds _).1,b,← deg0 p _ ps,← (faceEnds _).1,degId 0 p 1 (.inr rfl),ps])
      (by rw [(faceEnds _).2.1,e,pt])
    refine .trans _ h _ (sameComposite (onMaps r x y ≫ j) (Square.tri W 1) ?_
      (Square.seam W).symm ?_ ?_) (sameComposite (Square.tri W 0) (deg 0 p) rfl
        (degId 0 p 1 (.inr rfl)) ?_ ?_)
    · rfl
    · rw [Category.assoc,l,k,← actComp,← Category.assoc]; rfl
    · rw [Category.assoc,m,comp_const,w]
    · rw [b,deg0 p _ ps]
    · rw [e,degId 0 p 0 (.inl rfl)]
  · apply sameComposite (j ≫ (ihom Δ[2]).map r) (deg 1 d)
    · rw [postFace,Category.assoc a,onMaps_eq]; rfl
    · exact degId 1 d 1 (.inl rfl)
    · rw [postFace,l,actComp,rg,act,CategoryTheory.Functor.map_id,Category.comp_id,
        degId 1 d 2 (.inr rfl)]
    · rw [postFace,m,const_comp,u,deg1 d _ dt]

lemma evaluation [C.Quasicategory] (j : Vertex J) (η : J ⟶ Arr J)
    (hs : η ≫ src J = SSet.const j) (ht : η ≫ tgt J = 𝟙 J)
    (hj : η.app (op ⦋0⦌) j = frozen Δ[1] j) (x : Vertex C) (f : J ⟶ C) :
    Mot.WeakEquivalence (onMaps (Diagram.evaluate C j) ((diagonal J C).app (op ⦋0⦌) x) (Named f)) := by
  refine restrict_weak (induced C η) ?_ ?_ (diagEval C j) _ _ ?_
    (inducedConstant η x) (evalComponent η j f ?_)
  · rw [src,inducedEnd,show η ≫ evalAt J 1 0 = _ from hs,preConst]
  · rw [tgt,inducedEnd,show η ≫ evalAt J 1 1 = _ from ht,pre_id]; rfl
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app (diagEval C j) (op ⦋0⦌)) x
    simp only [NatTrans.comp_app,ConcreteCategory.comp_apply,NatTrans.id_app,ConcreteCategory.id_apply] at h
    rw [h]
  · rw [NatTrans.comp_app,ConcreteCategory.comp_apply,hj,frozenAct]

end AtInitial

namespace Free
open Border Coherence Transport Contraction
variable {B E : SSet.{u}}

lemma constantSquare {T : SSet.{u}} (a : T ⟶ B) (k : Fin 2) :
    Square.tri (still (still a)) k = deg 0 (still a) := by
  apply uncurry_injective
  rw [Square.tri,Square.raw,deg,uncurry_curry,uncurry_curry,still,uncurry_curry,
    uncurry_natural_left,still,uncurry_curry]
  rfl

lemma startContraction (i : pt ⟶ B) :
    ∃ (j : Vertex (Coherence.Comma i)) (η : Coherence.Comma i ⟶ Arr (Coherence.Comma i)),
      (Coherence.over i).app _ j = i.app _ PUnit.unit ∧
      η ≫ src _ = SSet.const j ∧ η ≫ tgt _ = 𝟙 _ ∧
      η.app _ j = frozen Δ[1] j := by
  obtain ⟨o,hp,ht,hl⟩ := origin i
  let a : Coherence.Comma i ⟶ Arr B := Frame.line
  have s : a ≫ src B = Frame.tip ≫ i := (Frame.sides (𝟙 (Coherence.Comma i))).2
  have t : a ≫ tgt B = Frame.proj := (Frame.sides (𝟙 (Coherence.Comma i))).1
  let d : Coherence.Comma i ⟶ pt := Frame.tip
  obtain ⟨w,l,r⟩ := Square.glue (deg 0 a) (deg 0 a) rfl
  obtain ⟨η,p,q,h⟩ := Frame.arrowMake 1 i a (still d) w
    (by change w ≫ act (tgt B) = _; rw [← Square.right,l,degId 0 a 0 (.inl rfl)])
    (by change w ≫ act (src B) = _; rw [← Square.left,r,degStart,s,stillPost])
  let j := o.app (op ⦋0⦌) PUnit.unit
  have oj : o = SSet.const j := MotCompact.Reflect.constPt _
  refine ⟨j,η,ConcreteCategory.congr_hom (NatTrans.congr_app hp (op ⦋0⦌)) PUnit.unit,?_,?_,?_⟩
  · rw [← show d ≫ o = SSet.const j from by rw [oj,comp_const]]
    apply Frame.ext
    · rw [src,← ev,p,Category.assoc,hp]; exact s
    · rw [src,← ev,q,stillEnd,Category.assoc,ht,Category.comp_id]
    · rw [src,← ev,h,← Square.bottom,l,degStart,s,Category.assoc d,hl,stillPre]
  · apply Frame.ext
    · rw [tgt,← ev,p,t,Category.id_comp]
    · rw [tgt,← ev,q,stillEnd,Category.id_comp]
    · rw [tgt,← ev,h,← Square.top,r,degId 0 a 0 (.inl rfl),Category.id_comp]
  · have u : o ≫ η = still o := by
      apply Frame.arrowExt
      · rw [Category.assoc,p,stillPost,hp]; exact hl
      · rw [Category.assoc,q,stillPre,stillPost]
      · rw [Category.assoc,h,stillPost,hl]
        have eq : o ≫ deg 0 a = deg 0 (still i) := by
          rw [← hl]
          apply uncurry_injective
          rw [uncurry_natural_left,deg,deg,uncurry_curry,uncurry_curry,uncurry_natural_left]
          rfl
        apply Square.ext <;> rw [Square.triPre,constantSquare] <;> first | rw [l,eq] | rw [r,eq]
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app u (op ⦋0⦌)) PUnit.unit
    exact k.trans (stillVertex o _)

lemma pointWeak [E.Quasicategory] (i : pt ⟶ B) (j : Vertex (Coherence.Comma i))
    (η : Coherence.Comma i ⟶ Arr (Coherence.Comma i))
    (s : η ≫ src _ = SSet.const j) (t : η ≫ tgt _ = 𝟙 _) (u : η.app _ j = frozen Δ[1] j)
    (x : Vertex E) (y : Vertex (Mapping B E)) :
    Mot.WeakEquivalence (onMaps (Diagram.evaluate E j)
      (Named (SSet.const x)) ((restriction i E).app _ y)) := by
  obtain ⟨f,rfl⟩ := (show ∃ f, Named f = y from ⟨_,namedUnname y⟩)
  have h := AtInitial.evaluation j η s t u x (Coherence.over i ≫ f)
  rw [diagonalNamed] at h
  have k : name f ≫ restriction i E = name (Coherence.over i ≫ f) := by
    apply uncurry_injective
    rw [restriction,uncurry_pre_app,name,name,uncurry_curry,uncurry_curry]; rfl
  change Mot.WeakEquivalence (onMaps _ _ ((name f ≫ restriction i E).app (op ⦋0⦌) PUnit.unit))
  rw [k]; exact h

open MotCompact.Tests
lemma transfer {A D : SSet.{u}} [A.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (F : A ⟶ D) (R : D ⟶ E) (x : Vertex D)
    (c : Vertex (paths (SSet.const x) F)) (hc : Universal 0 c)
    (h : ∀ a : Vertex A, Mot.WeakEquivalence (onMaps R x (F.app _ a))) :
    ∃ d : Vertex (paths (SSet.const (R.app _ x)) (F ≫ R)), Universal 0 d := by
  let g := mapPaths (f := SSet.const x) (g := F)
    (h := SSet.const (R.app _ x)) (k := F ≫ R) (𝟙 A) R
    (by rw [Category.id_comp,const_comp]) (Category.id_comp _)
  refine ⟨g.app _ c,MotMappingExistence.initialOfComparison _ _ _ ?_⟩
  intro a
  have data := col x F a c hc
  unfold Mot.MappingUniversal.inc fiberAt at data ⊢
  rw [constVertex] at data ⊢
  obtain ⟨e,t,w,l,m,n⟩ := data
  refine ⟨e ≫ onMaps R _ _,t ≫ (ihom Δ[2]).map R,?_,?_,?_,?_⟩
  · exact (MotCompact.Tests.weak _).mp ((cancelLeft _ _ ((MotCompact.Tests.weak _).mpr w)).mpr
      ((MotCompact.Tests.weak _).mpr (h a)))
  · exact (MotCompact.Reflect.facePost t R 2).trans ((congrArg (· ≫ act R) l).trans (const_comp _ _))
  · exact (MotCompact.Reflect.facePost t R 0).trans ((congrArg (· ≫ act R) m).trans (actComp _ _ _))
  · exact (MotCompact.Reflect.facePost t R 1).trans (congrArg (· ≫ act R) n)

lemma evalInitial [B.Quasicategory] [E.Quasicategory] (y : Vertex B)
    (hs : ∀ z : Vertex B, Small.{v} (elements (SSet.const (X := pt) y) z).N)
    (he : HasSmallColimits.{u,v} E) (x : Vertex E) :
    ∃ d : Vertex (paths (SSet.const x) (Diagram.evaluate E y)), Universal 0 d := by
  let i := SSet.const (X := pt) y
  obtain ⟨j,η,hj,s,t,u⟩ := startContraction i
  obtain ⟨a,ha⟩ := bestExists hs he x
  have w := transfer (restriction i E) (Diagram.evaluate E j) _ a
    (initial hs he a ha) (pointWeak i j η s t u x)
  rw [evalNamed,constVertex,restriction,eval_pre,hj] at w
  unfold i at w
  rw [constVertex] at w
  exact w

lemma smallElementsAt {J : SSet.{u+1}} (h : FunctorToTypes.Small.{u} J) (x y : Vertex J) :
    Small.{u} (elements (SSet.const (X := pt) x) y).N := by
  let X := elements (SSet.const (X := pt) x) y
  have sm (m : ℕ) : Small.{u} (X _⦋m⦌) := by
    let D : SSet.{u+1} := Δ[1] ⊗ Δ[m]
    have hd : FunctorToTypes.Small.{u} D :=
      Size.tensor_small (Size.simplex_small _) (Size.simplex_small _)
    have sj : Small.{u} (D ⟶ J) := by
      have : ∀ n, Small.{u} (D.obj n → J.obj n) := by
        intro n
        have := hd n
        have := h n
        infer_instance
      exact small_of_injective (f := fun f : D ⟶ J => fun n (z : D.obj n) => f.app n z)
        (by intro f g e; ext n z; exact congrFun (congrFun e n) z)
    let code (a : X _⦋m⦌) : D ⟶ J := uncurry (SSet.yonedaEquiv.symm
      (show (Arr J) _⦋m⦌ from a.val.2))
    apply small_of_injective (f := code)
    intro a b e
    exact Subtype.ext (Prod.ext (show a.val.1 = b.val.1 from @Subsingleton.elim PUnit _ _ _)
      (SSet.yonedaEquiv.symm.injective (uncurry_injective e)))
  let enc : X.N → Σ m, X _⦋m⦌ := fun z => ⟨z.dim,z.simplex⟩
  have : Small.{u} (Σ m, X _⦋m⦌) := by infer_instance
  apply small_of_injective (f := enc)
  rintro ⟨@⟨m,x⟩,h⟩ ⟨@⟨n,z⟩,g⟩ e
  change (Sigma.mk (β := fun m => X _⦋m⦌) m x) = ⟨n,z⟩ at e
  cases e
  rfl

open MotFilteredCompactClosure
lemma compactFree {A : SSet.{u}} [A.Quasicategory] [E.Quasicategory]
    {κ : Cardinal.{v}} (F : A ⟶ E) (x : Vertex E) (d : Vertex (paths (SSet.const x) F))
    (hd : Universal 0 d) (hp : Relations.PreservesFiltered κ F) (hx : CompactAt κ x) :
    CompactAt κ (foot d) := by
  intro J sm fil f c hc
  have H := (imageCocone_iff f F c).mp (hp _ sm fil f c hc)
  exact transportInitial f c x F d hd (mapsOutTransport f c x F
    ((mapsOutImage f c x F).mpr (hx J sm fil _ _ H)))

lemma evaluationPreserves [E.Quasicategory] (he : HasSmallColimits.{u,v} E)
    (k : Vertex B) (κ : Cardinal.{v}) : Relations.PreservesFiltered κ (Diagram.evaluate E k) := by
  intro J sm _ f c hc
  obtain ⟨d,hd,w⟩ := MotMappingPointwise.Family.jointOfFamily 0 f (he J sm)
  apply (colimitDetection f d hd _ c).mp hc k
  intro j
  obtain ⟨e,l,r,h⟩ := w j
  exact (imageCocone_iff f _ d).mp ⟨e,⟨l,r⟩,h⟩

def PostTest (x z y : Vertex E) (p : Vertex (Arr E)) : Prop :=
  ∃ (m : mappingSpace x z ⟶ mappingSpace x y) (b : mappingSpace x z ⟶ Tri E),
    Mot.WeakEquivalence m ∧ b ≫ edgeRestriction E 2 = forgetEndpoints _ _ ∧
      b ≫ edgeRestriction E 0 = SSet.const p ∧ b ≫ edgeRestriction E 1 = m ≫ forgetEndpoints _ _

lemma testTransfer {A : SSet.{u}} [A.Quasicategory] [E.Quasicategory]
    (F : A ⟶ E) (x : Vertex E) (d : Vertex (paths (SSet.const x) F)) (hd : Universal 0 d)
    (z y : Vertex A) (p : Vertex (Arr A)) (s : (src A).app _ p = z) (t : (tgt A).app _ p = y)
    (hp : PostTest (foot d) z y p) :
    PostTest x (F.app _ z) (F.app _ y) ((act F).app _ p) := by
  obtain ⟨m,a,hm,a₂,a₀,a₁⟩ := hp
  have H := col x F z d hd
  have K := col x F y d hd
  unfold Mot.MappingUniversal.inc fiberAt at H K
  rw [constVertex] at H K
  obtain ⟨e,b,he,b₂,b₀,b₁⟩ := H
  obtain ⟨f,c,hf,c₂,c₀,c₁⟩ := K
  let v := (act F).app (op ⦋0⦌) p
  have ends (i : Fin 2) : (evalAt E 1 i).app _ v = F.app _ ((evalAt A 1 i).app _ p) := by
    have w := ev (SSet.const (X := pt) p) F i
    rw [const_comp,const_comp,const_comp,const_comp] at w
    have l := ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) PUnit.unit
    rwa [constVertex,constVertex] at l
  obtain ⟨q,q₂,q₀⟩ := Comparison.compose (forgetEndpoints x (F.app _ z)) (SSet.const v)
    (by rw [const_comp,src,ends,s]; exact (Mot.MappingUniversal.mem (𝟙 _)).2)
  let r := restrictTo (x := x) (y := F.app _ y) (q ≫ edgeRestriction _ 1)
    (by rw [(faceEnds q).1,q₂]; exact (Mot.MappingUniversal.mem (𝟙 _)).1)
    (by rw [(faceEnds q).2.1,q₀,const_comp,tgt,ends,t])
  refine ⟨r,q,?_,q₂,q₀,rfl⟩
  let a' := a ≫ (ihom Δ[2]).map F
  have l (i : Fin 3) : a' ≫ edgeRestriction E i = (a ≫ edgeRestriction A i) ≫ act F :=
    MotCompact.Reflect.facePost a F i
  obtain ⟨w,w₀,w₁,w₂⟩ := MotCompact.Reflect.paste a' (m ≫ c) b
    (by rw [l,a₁,Category.assoc m c,c₀,Category.assoc]) (by rw [l,a₂,b₀])
    (by rw [Category.assoc,c₂,comp_const,b₂])
  have rel : MotMappingCopowers.Rel (e ≫ r) (m ≫ f) := by
    apply MotCompact.Reflect.same (e ≫ q) w
    · rw [Category.assoc]; rfl
    · rw [w₁,Category.assoc,c₁,Category.assoc]
    · rw [w₀,l,a₀,const_comp,Category.assoc,q₀,comp_const]
    · rw [w₂,b₁,Category.assoc,q₂]
  apply (MotCompact.Tests.weak _).mp
  apply (cancelLeft _ _ ((MotCompact.Tests.weak _).mpr he)).mp
  apply (MotCompact.Tests.weak _).mpr
  apply MotCompact.Reflect.weakRelated rel
  exact (MotCompact.Tests.weak _).mp ((cancelLeft _ _ ((MotCompact.Tests.weak _).mpr hm)).mpr
    ((MotCompact.Tests.weak _).mpr hf))

lemma postDetection (d : ℕ → Vertex Categories.{u})
    (hd : ∀ m, underlying (d m) = Δ[m])
    (det : SmallCategories.Expected.detection.{u})
    (p : Vertex (Arr Categories.{u})) (z y : Vertex Categories.{u})
    (s : (src _).app _ p = z) (t : (tgt _).app _ p = y)
    (h : ∀ m, PostTest (d m) z y p) :
    Good (readSimplex (SSet.const (X := pt) p)) := by
  apply ((det d hd _).1).mp
  intro m
  have ps : SSet.const (X := pt) p ≫ src _ = SSet.const z := by rw [const_comp,s]
  have pt' : SSet.const (X := pt) p ≫ tgt _ = SSet.const y := by rw [const_comp,t]
  have eq : Named (SSet.yonedaEquiv.symm (readSimplex (SSet.const (X := pt) p))) = p := by
    rw [readSimplex,Equiv.symm_apply_apply]; exact namedUnname p
  rw [eq,show Categories.δ 1 (readSimplex (SSet.const (X := pt) p)) = z from readEnd _ _ 0 ps,
    show Categories.δ 0 (readSimplex (SSet.const (X := pt) p)) = y from readEnd _ _ 1 pt']
  exact h m

open SSet.HomotopyCategory

lemma detectFree (pres : SmallCategories.Expected.presentable.{u})
    (d : ℕ → Vertex Categories.{u}) (hd : ∀ m, underlying (d m) = Δ[m])
    (det : SmallCategories.Expected.detection.{u})
    (a : ∀ (j : Vertex Size.Shape.{u}) (m : ℕ),
      Vertex (paths (SSet.const (d m)) (Diagram.evaluate Categories j)))
    (ha : ∀ j m, Universal 0 (a j m)) :
    Density.Detects (Set.range (fun r : Vertex Size.Shape.{u} × ℕ => foot (a r.1 r.2))) := by
  have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
  have : Ambient.{u}.Quasicategory := MotMapping.exponentials.2 _ _
  intro z y p s t h
  have ps : SSet.const (X := pt) p ≫ src _ = SSet.const z := by rw [const_comp,s]
  have pt' : SSet.const (X := pt) p ≫ tgt _ = SSet.const y := by rw [const_comp,t]
  let e := edgeOf _ ps pt'
  have good : Good e.edge := by
    apply Pointwise.detect
    intro j
    let F := Diagram.evaluate Categories.{u} j
    change Good (F.app _ (readSimplex (SSet.const (X := pt) p)))
    rw [← readAct,const_comp]
    refine postDetection d hd det _ (F.app _ z) (F.app _ y) ?_ ?_
      (fun m => testTransfer F (d m) (a j m) (ha j m) z y p s t (h _ ⟨(j,m),rfl⟩))
    · apply atConstant
      rw [← const_comp,src,ev,ps,const_comp]
    · apply atConstant
      rw [← const_comp,tgt,ev,pt',const_comp]
  have := (good_iff e).mp good
  exact ⟨asIso (homMk e)⟩

end Free

/-- Apply the common rank to the identities of the simplex categories.
Their free diagrams at all arities form a small conservative family.
Closing this family under colimits of size below the rank gives the
filtered presentations. -/
theorem generators_conditional
    (pres : SmallCategories.Expected.presentable.{u})
    (levels : SmallCategories.Expected.levels.{u})
    (det : SmallCategories.Expected.detection.{u})
    (rank : Relations.Expected.commonRank.{u+1,u}) :
    DiagramGenerators.Expected.generators.{u} := by
  obtain ⟨d,hd,_⟩ := levels
  let ids : ℕ → Relations.Arrow Categories.{u} := fun m => Categories.σ 0 (d m)
  obtain ⟨κ,reg,_,_,hc⟩ := rank Categories pres (Set.range ids) (by infer_instance)
  have smallTests (m : ℕ) : CompactAt κ (d m) := by
    have h := (hc _ ⟨m,rfl⟩).2
    exact (show Categories.δ 0 (ids m) = d m from δ_comp_σ_self_apply 0 _) ▸ h
  have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
  have : Ambient.{u}.Quasicategory := MotMapping.exponentials.2 _ _
  have small := MotMappingExistence.smallLevels aritySmall.{u}
  have : Small.{u} (Vertex Size.Shape.{u}) := small _
  choose a ha using fun (j : Vertex Size.Shape.{u}) (m : ℕ) =>
    Free.evalInitial j (Free.smallElementsAt small j) pres.2 (d m)
  let G := Set.range (fun r : Vertex Size.Shape.{u} × ℕ => foot (a r.1 r.2))
  have compact : ∀ x ∈ G, CompactAt κ x := by
    rintro _ ⟨⟨j,m⟩,rfl⟩
    exact Free.compactFree _ _ (a j m) (ha j m) (Free.evaluationPreserves pres.2 j κ)
      (smallTests m)
  exact generatorsOfTests pres κ reg ⟨G,by unfold G; infer_instance,compact⟩
    (Free.detectFree pres d hd det a ha)

end GeoVolumeTwo.MotDiagramGenerators

universe v8_closure_7bfcd3db47b1818f_u0
theorem _root_.«GeoVolumeTwo».«MotDiagramGenerators».«generators» : _root_.«GeoVolumeTwo».«Mot».«DiagramGenerators».«Expected».«generators».{v8_closure_7bfcd3db47b1818f_u0} :=
  @_root_.«GeoVolumeTwo».«MotDiagramGenerators».«generators_conditional».{v8_closure_7bfcd3db47b1818f_u0} (@_root_.«GeoVolumeTwo».«MotCategories».«presentable».{v8_closure_7bfcd3db47b1818f_u0}) (@_root_.«GeoVolumeTwo».«MotCategories».«levels».{v8_closure_7bfcd3db47b1818f_u0}) (@_root_.«GeoVolumeTwo».«MotCategories».«detection».{v8_closure_7bfcd3db47b1818f_u0}) (@_root_.«GeoVolumeTwo».«MotRelations».«commonRank».{(v8_closure_7bfcd3db47b1818f_u0 + 1), v8_closure_7bfcd3db47b1818f_u0})
