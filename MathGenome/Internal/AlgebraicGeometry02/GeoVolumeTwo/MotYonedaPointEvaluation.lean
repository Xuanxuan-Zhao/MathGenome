import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaPointEvaluation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaInterchange
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaDescent

open CategoryTheory MonoidalCategory Opposite MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v w
namespace GeoVolumeTwo.MotYonedaFree.Restriction.Point
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.ReductionCompletion
open GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingExistence SSet
open GeoVolumeTwo.MotKan GeoVolumeTwo.MotMappingPointwise
open MappingUniversal Pointwise Pointwise.Comparison Transport Family Interchange
open Change

section
open MorphismProperty Limits
lemma raiseAnodyne : anodyneExtensions.{u} ≤ anodyneExtensions.inverseImage raise.{u,v} := by
  let G := raise.{u,v}
  have : PreservesColimitsOfSize.{u,u} G := by
    unfold G raise SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  have : PreservesColimitsOfSize.{0,0} G := by
    unfold G raise SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  have : PreservesWellOrderContinuousOfShape ℕ G := ⟨fun _ _ => inferInstance⟩
  let P := anodyneExtensions.inverseImage G
  have hj : modelCategoryQuillen.J.{u} ≤ P := by
    intro _ _ _ h
    simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h
    obtain ⟨n,⟨i⟩⟩ := h
    change anodyneExtensions (raise.{u,v}.map Λ[n+1,i].ι)
    apply (anodyneExtensions.arrow_mk_iso_iff
      (Arrow.isoMk (g := Arrow.mk (horn.{max u v} (n+1) i).ι) (Change.iso.{u,v} (hornChange.{u,max u v} _ i))
        (Change.iso.{u,v} (delta.{u,max u v} ⦋n+1⦌)) (by rfl))).mpr
    exact anodyneExtensions.horn_ι i
  have hc : coproducts.{u} modelCategoryQuillen.J.{u} ≤ P := by
    intro X Y p hp
    rw [coproducts_iff] at hp
    obtain ⟨J,F,H,c,d,h,k,f,hf⟩ := hp
    apply coproducts_le.{u} anodyneExtensions
    rw [coproducts_iff]
    refine ⟨J,colimitsOfShape.mk' _ _ (G.mapCocone c) (G.mapCocone d)
      (isColimitOfPreserves G h) (isColimitOfPreserves G k)
      (Functor.whiskerRight f G) (fun j => hj _ (hf j)) _ ?_⟩
    intro j
    simp only [Functor.mapCocone_ι_app,Functor.whiskerRight_app,← G.map_comp,h.fac]
    rfl
  have hp : (coproducts.{u} modelCategoryQuillen.J.{u}).pushouts ≤ P := by
    rintro _ _ _ ⟨A,B,p,f,g,h,s⟩
    exact anodyneExtensions.of_isPushout (s.map G) (hc p h)
  rw [anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape]
  refine le_trans (retracts_monotone ?_) (retracts_le P)
  refine le_trans (transfiniteCompositionsOfShape_monotone ℕ hp) ?_
  intro X Y f hf
  exact transfiniteCompositionsOfShape_le anodyneExtensions ℕ _
    (transfiniteCompositionsOfShape_map_of_preserves ℕ G f hf)
end

lemma anodyneMatched {A B : SSet.{u}} {A' B' : SSet.{max u v}}
    {a : Change A A'} {b : Change B B'} {f : A ⟶ B} {g : A' ⟶ B'}
    (m : Matched a b f g) (h : anodyneExtensions f) : anodyneExtensions g := by
  have w : raise.{u,v}.map f ≫ (Change.iso.{u,v} b).hom = (Change.iso.{u,v} a).hom ≫ g := by
    ext n z
    exact m n z.down
  exact (anodyneExtensions.arrow_mk_iso_iff
    (Arrow.isoMk (Change.iso.{u,v} a) (Change.iso.{u,v} b) w.symm)).mp (raiseAnodyne f h)

open HomotopicalAlgebra in
lemma changeKan {X : SSet.{u}} {Y : SSet.{v}} (a : Change X Y) [X.KanComplex] :
    Y.KanComplex := by
  apply (isFibrant_iff _).2
  constructor
  rw [modelCategoryQuillen.fibrations_eq]
  intro _ _ _ hf
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n,⟨i⟩⟩ := hf
  refine ⟨fun {t _} _ => ?_⟩
  let d := hornChange.{u,v} _ i
  obtain ⟨s,k⟩ := extendKan _ (anodyneExtensions.horn_ι i) (move d.symm a.symm t)
  have h : Matched d a (Λ[n+1,i].ι ≫ s) (Λ[n+1,i].ι ≫ move (delta _) a s) :=
    Matched.comp (fun _ _ => rfl) (matchMove _ _ s)
  rw [k] at h
  exact ⟨⟨_,h.unique (matchMove d.symm a.symm t).symm,by subsingleton⟩⟩

/-- Transport arbitrary weak equivalences, without a Kan assumption on the total space. -/
lemma raiseWeak {A B : SSet.{u}} {A' B' : SSet.{max u v}}
    {a : Change A A'} {b : Change B B'} {f : A ⟶ B} {g : A' ⟶ B'}
    (m : Matched a b f g) (h : WeakEquivalence f) : WeakEquivalence g := by
  obtain ⟨X,Y,i,j,p,hi,hj,e,s,t⟩ := h
  have := X.property
  have := Y.property
  let r := up.{u,v} X.val
  let q := up.{u,v} Y.val
  have hx := changeKan r
  have hy := changeKan q
  have mi := matchMove a r i
  have mj := matchMove b q j
  have mp := matUp.{u,v} p
  have w := (weakIso _).mp (weakMatched mp ((weakIso _).mpr ⟨s,t⟩))
  refine ⟨⟨_,hx⟩,⟨_,hy⟩,_,_,_,anodyneMatched mi hi,anodyneMatched mj hj,?_,w.1,w.2⟩
  have u := mi.comp mp
  rw [e] at u
  exact u.unique (m.comp mj)

lemma matchedCorner {C : SSet.{u}} {D : SSet.{v}} (b : Change C D) :
    Matched ((delta ⦋2⦌).exp b) b (evalAt C 2 0) (evalAt D 2 0) := by
  have h := (matId ((delta ⦋2⦌).exp b)).uncurry
  unfold evalAt
  rw [← Category.assoc,← Category.assoc]
  exact Matched.comp (fun _ _ => rfl) h

section
variable {J C : SSet.{u}} {K D : SSet.{max u v}} {a : Change J K} {b : Change C D}
    {f : J ⟶ C} {g : K ⟶ D} (m : Matched a b f g)
    (x : Vertex C) (c : Vertex (Mot.cocones f))

def changeTriangles : Change (triangles x f c)
    (triangles (b.atLevel _ x) g ((coco m).atLevel _ c)) :=
  Change.fiber (c := b.prod ((delta ⦋1⦌).exp b)) (a := a) (b := (delta ⦋2⦌).exp b)
    (fun n z => Prod.ext (matConst a b x n z) (m.legs c n z))
    (fun n z => Prod.ext (matchedCorner b n z) (matchedFace b 0 n z))

theorem raisePreserves (h : PreservesAt x f c) :
    PreservesAt (b.atLevel _ x) g ((coco m).atLevel _ c) := by
  obtain ⟨p,e,w⟩ := h
  let t := changeTriangles m x c
  let s := b.maps x c.val.1
  have mp := matchMove t s p
  refine ⟨_,?_,raiseWeak mp w⟩
  have r : Matched s ((delta ⦋1⦌).exp b) (forgetEndpoints x c.val.1)
      (forgetEndpoints (b.atLevel _ x) (b.atLevel _ c.val.1)) := fun _ _ => rfl
  have k := mp.comp r
  unfold apex at e
  rw [e] at k
  exact k.unique (fun n z => matchedFace b 1 n z.val.2)
end
section
variable {C J T : SSet.{u}}
variable (x : Vertex C) (f : J ⟶ C) (c : Vertex (Mot.cocones f))

theorem diagonalFactors :
    diagonalMap x f c ≫ forgetEndpoints _ _ = compositeEdge x f c := rfl
end

/-- It suffices to test the specified diagonal in the original universe of Spaces,
with an index obtained by lifting an ordinary small simplicial set. -/
theorem ofSmallIndex
    (core : ∀ (pt : Vertex Spaces.{u}), Diagram.objectSpace pt = 𝟙_ SSet →
      ∀ (K : SSet.{u}) (f : raise.{u,u+1}.obj K ⟶ Spaces.{u})
        (c : Vertex (Mot.cocones f)), IsColimit f c → WeakEquivalence (diagonalMap pt f c)) :
    PointEvaluationSpec.pointPreservation.{u,v} := by
  intro pt hpt J hJ g d hd
  have hs := levels hJ
  let K := FunctorToTypes.shrink.{u} J
  let a := lower.{u} J
  let r : Change J (raise.{u,u+1}.obj K) :=
    { atLevel := fun n => (a.atLevel n).trans Equiv.ulift.symm
      natural := fun i z => congrArg ULift.up (a.natural i z) }
  let b := Change.up.{u+1,v} Spaces.{u}
  let f := move r b.symm g
  have m : Matched r.symm b f g := (matchMove r b.symm g).symm
  obtain ⟨c,rfl⟩ := ((coco m).atLevel _).surjective d
  have hc : IsColimit f c := by
    intro e
    exact ((coco m).maps c e).symm.contract (hd ((coco m).atLevel _ e))
  exact raisePreserves m pt c ⟨_,diagonalFactors _ _ _,core pt hpt K f c hc⟩

end GeoVolumeTwo.MotYonedaFree.Restriction.Point

namespace GeoVolumeTwo.MotYonedaFree.Restriction.Point
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.ReductionCompletion
open GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingExistence SSet
open GeoVolumeTwo.MotKan GeoVolumeTwo.MotMappingPointwise
open MappingUniversal Pointwise Pointwise.Comparison Transport Family Interchange
open Change
open GeoVolumeTwo.MotMappingCopowers hiding turn

section
variable {J : SSet.{u+1}} (pt : Vertex Spaces.{u}) (f : J ⟶ Spaces.{u})
    (c : Vertex (Mot.cocones f))

lemma lastCorners {C T : SSet.{u}} (z : T ⟶ Tri C) (i : Fin 2) :
    (z ≫ edgeRestriction C 0) ≫ evalAt C 1 i = z ≫ evalAt C 2 i.succ := by
  rw [← end_uncurry,edgeRestriction,uncurry_pre_app,← Category.assoc]
  have h : z ≫ evalAt C 2 i.succ = (λ_ _).inv ≫ (atVertex 2 i.succ ▷ T) ≫ uncurry z := by
    have w := uncurry_natural_left z (𝟙 (Tri C))
    rw [Category.comp_id] at w
    rw [w,evalAt]
    rfl
  rw [h]
  fin_cases i <;> rfl

lemma triangleLevels (hs : FunctorToTypes.Small.{u} J) :
    FunctorToTypes.Small.{u} (triangles pt f c) := by
  intro m
  let D := stdSimplex.{u+1}.obj m.unop
  let T := Δ[2] ⊗ D
  have hd : FunctorToTypes.Small.{u} T := by
    intro n
    have h (i : SimplexCategory) : Small.{u} ((stdSimplex.{u+1}.obj i).obj n) :=
      small_of_injective stdSimplex.objEquiv.injective
    change Small.{u} ((Δ[2] : SSet.{u+1}).obj n × D.obj n)
    unfold D
    infer_instance
  have hj : Small.{u} (D ⟶ J) := by
    have := hs m
    exact small_of_injective (β := J.obj m) SSet.yonedaEquiv.injective
  let value (j : D ⟶ J) (x : Vertex T) : Vertex Spaces.{u} :=
    Fin.cases pt (fun i => ((j ≫ Mot.legs _ c) ≫ evalAt _ 1 i).app _ x.2)
      (stdSimplex.obj₀Equiv x.1)
  let M (j : D ⟶ J) := {p : T ⟶ Spaces.{u} //
    ∀ x : Vertex T, (p.app _ x).ob 0 = (value j x).ob 0}
  have hm (j : D ⟶ J) : Small.{u} (M j) := smallMaps hd _
  have hv (a : D ⟶ triangles pt f c) (x : Vertex T) :
      (uncurry (a ≫ triMap pt f c)).app _ x = value (a ≫ idx pt f c) x := by
    let z := a ≫ triMap pt f c
    let i := stdSimplex.obj₀Equiv x.1
    have ax : ((λ_ D).inv ≫ (atVertex 2 i ▷ D)).app _ x.2 = x := by
      refine Prod.ext ?_ rfl
      change (SSet.const (X := D) (stdSimplex.const 2 i _)).app _ x.2 = x.1
      rw [constVertex]
      apply stdSimplex.obj₀Equiv.injective
      rfl
    have e : z ≫ evalAt _ 2 i = (λ_ D).inv ≫ (atVertex 2 i ▷ D) ≫ uncurry z := by
      have w := uncurry_natural_left z (𝟙 (Tri _))
      rw [Category.comp_id] at w
      rw [w,evalAt]
      rfl
    rw [← Category.assoc] at e
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) x.2
    change (z ≫ evalAt _ 2 i).app _ x.2 = (uncurry z).app _ (((λ_ D).inv ≫ (atVertex 2 i ▷ D)).app _ x.2) at k
    rw [ax] at k
    unfold value
    generalize hi : stdSimplex.obj₀Equiv x.1 = l
    change i = l at hi
    rw [← hi]
    rw [← k]
    induction i using Fin.cases with
    | zero =>
      rw [show z ≫ evalAt _ 2 0 = _ from (triConditions pt f c a).1,constVertex]
      rfl
    | succ i =>
      rw [← lastCorners,show z ≫ edgeRestriction _ 0 = _ from (triConditions pt f c a).2]
      rfl
  let enc : (D ⟶ triangles pt f c) → Σ j : D ⟶ J, M j :=
    fun a => ⟨_,uncurry (a ≫ triMap pt f c),fun x => congrArg (fun t => t.ob 0) (hv a x)⟩
  have he : Function.Injective enc := by
    intro a b e
    exact over_ext (congrArg Sigma.fst e)
      (uncurry_injective (congrArg (fun z : Σ j : D ⟶ J, M j => z.2.val) e))
  have := small_of_injective he
  exact small_of_injective (β := D ⟶ triangles pt f c) SSet.yonedaEquiv.symm.injective
end

lemma detectAnodyne {A B K : SSet.{u}} [K.KanComplex] (i : A ⟶ B)
    (hi : anodyneExtensions i) {a b : B ⟶ K} (h : Rel (i ≫ a) (i ≫ b)) : Rel a b := by
  choose extn he using fun p : A ⟶ K => extendKan i hi p
  have liftStep (p q : B ⟶ K) (w : Step (i ≫ p) (i ≫ q)) : Step p q := by
    obtain ⟨H,l,r⟩ := w
    obtain ⟨z,_,u,v⟩ := pathExtension i hi p q (curry ((β_ _ _).hom ≫ H))
      (by rw [uncurry_curry]; exact l) (by rw [uncurry_curry]; exact r)
    exact ⟨(β_ _ _).hom ≫ uncurry z,u,v⟩
  have e (p : B ⟶ K) : Rel (extn (i ≫ p)) p := by
    apply Relation.EqvGen.rel
    apply liftStep
    rw [he]
    exact ⟨fst _ _ ≫ i ≫ p,by rw [ι₀_fst_assoc],by rw [ι₁_fst_assoc]⟩
  have k := relMap extn (fun p q w => liftStep _ _ (by rwa [he,he])) h
  exact .trans _ _ _ (.symm _ _ (e a)) (.trans _ _ _ k (e b))

/-- Tests of precomposition on homotopy classes with small Kan targets. -/
def SmallTests {A B : SSet.{u+1}} (p : A ⟶ B) : Prop :=
  ∀ (K : SSet.{u}) [K.KanComplex],
    (∀ a : A ⟶ raise.{u,u+1}.obj K, ∃ b : B ⟶ raise.{u,u+1}.obj K, Rel (p ≫ b) a) ∧
    (∀ a b : B ⟶ raise.{u,u+1}.obj K, Rel (p ≫ a) (p ≫ b) → Rel a b)

theorem smallTestsWeak {A B : SSet.{u+1}} [B.KanComplex] (hs : FunctorToTypes.Small.{u} A)
    (p : A ⟶ B) (tests : SmallTests p)
    {L : SSet.{u}} [L.KanComplex] (e : B ⟶ raise.{u,u+1}.obj L) (he : WeakEquivalence e) :
    WeakEquivalence p := by
  let a := (lower.{u} A).symm
  obtain ⟨R,η,hR⟩ := MotKan.replacement.{u}
  let K := R.obj (FunctorToTypes.shrink.{u} A)
  have hk : K.KanComplex := (hR _).2.1
  let b := up.{u,u+1} K
  have := changeKan b
  have := changeKan (up.{u,u+1} L)
  let i := move a b (η.app _)
  have hi : anodyneExtensions i := anodyneMatched.{u,u+1} (matchMove a b _) (hR _).1
  obtain ⟨q,hq⟩ := extendKan i hi p
  obtain ⟨r,hr⟩ := (tests K).1 i
  have l : Rel (q ≫ r) (𝟙 _) := by
    apply detectAnodyne i hi
    rw [← Category.assoc,hq,Category.comp_id]
    exact hr
  have k : Rel (r ≫ q) (𝟙 _) := by
    apply detect e he
    apply (tests L).2
    have w := post hr q
    rw [hq] at w
    simpa only [Category.assoc,Category.id_comp] using
      (post w e)
  have w := (weakIso _).mp (isoOfInverse q r l k)
  exact ⟨⟨_,inferInstance⟩,⟨B,inferInstance⟩,i,𝟙 B,q,hi,
    anodyneExtensions.of_isIso _,by rw [hq,Category.comp_id],w.1,w.2⟩

theorem ofSmallTests
    (core : ∀ (pt : Vertex Spaces.{u}), Diagram.objectSpace pt = 𝟙_ SSet →
      ∀ (K : SSet.{u}) (f : raise.{u,u+1}.obj K ⟶ Spaces.{u})
        (c : Vertex (Mot.cocones f)), IsColimit f c → SmallTests (diagonalMap pt f c)) :
    PointEvaluationSpec.pointPreservation.{u,v} := by
  apply ofSmallIndex
  intro pt hp K f c hc
  have hs : FunctorToTypes.Small.{u} (raise.{u,u+1}.obj K) := by
    intro n
    exact small_of_injective (f := fun x : ULift.{u+1} (K.obj n) => x.down) ULift.down_injective
  obtain ⟨hb,e,he⟩ := MotMapping.homSpaces pt c.val.1
  have hy : (Diagram.objectSpace c.val.1).KanComplex := (c.val.1.ob 0).property
  have := MotMapping.exponentials.1 (Diagram.objectSpace pt) (Diagram.objectSpace c.val.1)
  exact smallTestsWeak (triangleLevels pt f c hs) _ (core pt hp K f c hc) e he


section Tests
variable {A B C D T : SSet.{u}}

/-- The map induces a bijection on homotopy classes of families. -/
structure OnClasses (F : (A ⟶ B) → (C ⟶ D)) : Prop where
  onto : ∀ b, ∃ a, Rel (F a) b
  detects : ∀ a a', Rel (F a) (F a') ↔ Rel a a'

lemma OnClasses.weakPost [B.KanComplex] [D.KanComplex] (p : B ⟶ D) (hp : WeakEquivalence p) :
    OnClasses (fun a : A ⟶ B => a ≫ p) where
  onto b := by
    obtain ⟨a,h⟩ := MotMappingCopowers.onto p hp b
    exact ⟨a,.symm _ _ (.rel _ _ h)⟩
  detects _ _ := ⟨detect p hp,fun h => post h _⟩

lemma OnClasses.comp {E F : SSet.{u}} {g : (C ⟶ D) → (E ⟶ F)} {f : (A ⟶ B) → (C ⟶ D)}
    (hg : OnClasses g) (hf : OnClasses f) : OnClasses (g ∘ f) where
  onto z := by
    obtain ⟨y,h⟩ := hg.onto z
    obtain ⟨x,k⟩ := hf.onto y
    exact ⟨x,.trans _ _ _ ((hg.detects _ _).mpr k) h⟩
  detects _ _ := (hg.detects _ _).trans (hf.detects _ _)

lemma OnClasses.square {E F : SSet.{u}} (p : T ⟶ C)
    {g : (E ⟶ F) → (T ⟶ D)} {f : (A ⟶ B) → (C ⟶ D)}
    {q : (A ⟶ B) → (E ⟶ F)} (hf : OnClasses f) (hg : OnClasses g) (hq : OnClasses q)
    (comm : ∀ a, Rel (p ≫ f a) (g (q a))) : OnClasses (fun a : C ⟶ D => p ≫ a) := by
  have e := hg.comp hq
  constructor
  · intro b
    obtain ⟨a,h⟩ := e.onto b
    exact ⟨f a,.trans _ _ _ (comm a) h⟩
  · intro a b
    obtain ⟨x,hx⟩ := hf.onto a
    obtain ⟨y,hy⟩ := hf.onto b
    constructor
    · intro h
      have k : Rel (p ≫ f x) (p ≫ f y) :=
        .trans _ _ _ (preRel p hx) (.trans _ _ _ h (.symm _ _ (preRel p hy)))
      have l : Rel x y := (e.detects x y).mp
        (.trans _ _ _ (.symm _ _ (comm x)) (.trans _ _ _ k (comm y)))
      exact .trans _ _ _ (.symm _ _ hx) (.trans _ _ _ ((hf.detects x y).mpr l) hy)
    · exact preRel p

lemma OnClasses.changeTarget [B.KanComplex] [D.KanComplex] (p : A ⟶ C) (e : B ⟶ D)
    (he : WeakEquivalence e) (h : OnClasses (fun a : C ⟶ B => p ≫ a)) :
    OnClasses (fun a : C ⟶ D => p ≫ a) := by
  apply OnClasses.square p (OnClasses.weakPost e he) (OnClasses.weakPost e he) h
  intro a
  rw [Category.assoc]
  exact .refl _

end Tests

lemma ofPointTests
    (core : ∀ (pt : Vertex Spaces.{u}), Diagram.objectSpace pt = 𝟙_ SSet →
      ∀ (K : SSet.{u}) (f : raise.{u,u+1}.obj K ⟶ Spaces.{u})
        (c : Vertex (Mot.cocones f)), IsColimit f c → ∀ y : Vertex Spaces.{u},
          OnClasses (fun a : mappingSpace pt c.val.1 ⟶ mappingSpace pt y =>
            diagonalMap pt f c ≫ a)) :
    PointEvaluationSpec.pointPreservation.{u,v} := by
  apply ofSmallTests
  intro pt hp K f c hc L hL
  obtain ⟨y,hy⟩ := MotMapping.spaces.2 (⟨L,hL⟩ : Space.{u})
  obtain ⟨hb,e,he⟩ := MotMapping.homSpaces pt y
  have h : Diagram.objectSpace y = L := congrArg Subtype.val hy
  have i : Mapping (Diagram.objectSpace pt) (Diagram.objectSpace y) ≅ L := by
    rw [hp,h]
    exact (MonoidalClosed.unitNatIso.app L).symm
  have := changeKan (up.{u,u+1} L)
  have t := OnClasses.changeTarget (diagonalMap pt f c) _
    (weakPostIso he (raise.{u,u+1}.mapIso i)) (core pt hp K f c hc y)
  exact ⟨t.onto,fun a b => (t.detects a b).mp⟩

section
variable {T J C : SSet.{u}} {x y z : Vertex C}

abbrev Points (A : SSet.{u}) := (𝟙_ SSet) ⟶ A

def edgeAt (a : Points (mappingSpace x y)) : Vertex (Arr C) :=
  (a ≫ forgetEndpoints _ _).app _ PUnit.unit

def readFamily {n : ℕ} (t : Vertex (Mapping Δ[n] (Mapping J C))) :
    J ⟶ Mapping Δ[n] C := turn (unname t)

lemma readFace (t : Vertex (Tri (Mapping J C))) (k : Fin 3) :
    readFamily t ≫ edgeRestriction C k =
      readFamily ((edgeRestriction (Mapping J C) k).app _ t) := by
  have e : Named (turn (readFamily t)) = t := by rw [readFamily,turnTwice,namedUnname]
  have h := transposeFace (readFamily t) k
  rw [e] at h
  rw [h,readFamily,readFamily,unnameNamed,turnTwice]

lemma readDiag (J : SSet.{u}) (t : Vertex (Arr C)) :
    readFamily ((act (diagonal J C)).app _ t) = SSet.const t := by
  have h : turn (SSet.const (X := J) t) = unname t ≫ diagonal J C := by
    apply uncurry_injective
    rw [turn,uncurry_curry,diagonal,uncurry_natural_left,uncurry_curry,unname]
    rw [show SSet.const (X := J) t = toUnit J ≫ SSet.const t from (comp_const _ _).symm,
      uncurry_natural_left]
    rfl
  have k : (act (diagonal J C)).app _ t = Named (turn (SSet.const (X := J) t)) := by
    rw [h,← namedPost,namedUnname]
  rw [k,readFamily,unnameNamed,turnTwice]

def Composes (l r : T ⟶ Arr C) (b : T ⟶ mappingSpace x y) : Prop :=
  ∃ t : T ⟶ Tri C, t ≫ edgeRestriction _ 2 = l ∧ t ≫ edgeRestriction _ 0 = r ∧
    t ≫ edgeRestriction _ 1 = b ≫ forgetEndpoints _ _

lemma sameComposite [C.Quasicategory] {l r : T ⟶ Arr C} {a b : T ⟶ mappingSpace x y}
    (ha : Composes l r a) (hb : Composes l r b) : Rel a b := by
  obtain ⟨u,ul,ur,ud⟩ := ha
  obtain ⟨v,vl,vr,vd⟩ := hb
  apply compareTriangles u v ud vd (ur.trans vr.symm) (fst _ _ ≫ u ≫ edgeRestriction C 2)
  · rw [ι₀_fst_assoc]
  · rw [ι₁_fst_assoc,ul,vl]
  · rw [Category.assoc,← (faceEnds u).1,ud,(MappingUniversal.mem a).1,comp_const]
  · rw [Category.assoc,← Category.assoc u,(faceEnds u).2.2,Category.assoc]

abbrev ToConst (f : J ⟶ C) (y : Vertex C) :=
  mappingSpace (Named f) ((diagonal J C).app _ y)

def ObjectAction (x z y : Vertex C) : Prop :=
  ∃ F : Points (mappingSpace z y) → (mappingSpace x z ⟶ mappingSpace x y),
    OnClasses F ∧ ∀ a, Composes (forgetEndpoints _ _) (SSet.const (edgeAt a)) (F a)

def FamilyAction (x : Vertex C) (f : J ⟶ C) (y : Vertex C) : Prop :=
  ∀ {T : SSet.{u}} (p : T ⟶ paths (SSet.const x) f), Mot.Kan.Trivial p →
    ∃ F : Points (ToConst f y) → (T ⟶ mappingSpace x y), OnClasses F ∧
      ∀ a, Composes (p ≫ leg _ _) ((p ≫ base _ _) ≫ readFamily (edgeAt a)) (F a)

theorem actionSquare [C.Quasicategory] (x : Vertex C) (f : J ⟶ C)
    (c : Vertex (Mot.cocones f)) (hc : IsColimit f c) (y : Vertex C)
    (obj : ObjectAction x c.val.1 y) (fam : FamilyAction x f y) :
    OnClasses (fun a : mappingSpace x c.val.1 ⟶ mappingSpace x y => diagonalMap x f c ≫ a) := by
  obtain ⟨F,hF,u⟩ := obj
  obtain ⟨G,hG,v⟩ := fam _ (incomingTrivial x f c (legEnds f c).1)
  obtain ⟨e,t,he,l,r,d⟩ := (MotMapping.universalMaps f y).1 c hc
  have := MotMapping.exponentials.2 J C
  have := mappingKan (apex f c) y
  have := mappingKan (Named f) ((diagonal J C).app _ y)
  apply OnClasses.square _ hF hG (OnClasses.weakPost e he)
  intro a
  obtain ⟨b,bl,br,bd⟩ := v (a ≫ e)
  let w := (a ≫ t).app (op ⦋0⦌) PUnit.unit
  have wl : readFamily w ≫ edgeRestriction C 2 = Mot.legs f c := by
    rw [readFace,show (edgeRestriction _ 2).app _ w = c.val.2 from
      congrArg (fun p => (a ≫ p).app (op ⦋0⦌) PUnit.unit) l |>.trans (constVertex _ _)]
    rfl
  have wr : readFamily w ≫ edgeRestriction C 0 = SSet.const (edgeAt a) := by
    rw [readFace,show (edgeRestriction _ 0).app _ w =
      (act (diagonal J C)).app _ (edgeAt a) from congrArg (fun p => (a ≫ p).app (op ⦋0⦌) PUnit.unit) r,
      readDiag]
  have wd : readFamily w ≫ edgeRestriction C 1 = readFamily (edgeAt (a ≫ e)) := by
    rw [readFace,show (edgeRestriction _ 1).app _ w = edgeAt (a ≫ e) from
      congrArg (fun p => (a ≫ p).app (op ⦋0⦌) PUnit.unit) d]
  obtain ⟨s,sl,sr,sd⟩ := paste (idx x f c ≫ readFamily w) b (triMap x f c)
    (by rw [Category.assoc,wd,br]; rfl)
    (by rw [Category.assoc,wl]; exact (triConditions x f c (𝟙 _)).2.symm)
    bl
  apply sameComposite (l := compositeEdge x f c) (r := SSet.const (edgeAt a))
  · obtain ⟨q,ql,qr,qd⟩ := u a
    exact ⟨diagonalMap x f c ≫ q,by rw [Category.assoc,ql]; rfl,
      by rw [Category.assoc,qr,comp_const],by rw [Category.assoc,qd,Category.assoc]⟩
  · exact ⟨s,sl,by rw [sr,Category.assoc,wr,comp_const],sd.trans bd⟩
end

section
variable {A B C J : SSet.{u}}

lemma OnClasses.trivial (p : A ⟶ B) (hp : Mot.Kan.Trivial p) :
    OnClasses (fun a : B ⟶ C => p ≫ a) := by
  have : HasLiftingProperty (Limits.initial.to B) p :=
    hp _ (MorphismProperty.monomorphisms.infer_property _)
  let s : CommSq (Limits.initial.to _) (Limits.initial.to B) p (𝟙 B) := ⟨by simp⟩
  have := rimMono A
  have : HasLiftingProperty (A ◁ ∂Δ[1].ι) p :=
    hp _ (MorphismProperty.monomorphisms.infer_property _)
  let w : CommSq (both (p ≫ s.lift) (𝟙 A)) (A ◁ ∂Δ[1].ι) p (fst _ _ ≫ p) :=
    ⟨by
      apply both_ext
      · change (p ≫ s.lift) ≫ p = p
        rw [Category.assoc,s.fac_right,Category.comp_id]
      · rfl⟩
  have h : Rel (p ≫ s.lift) (𝟙 A) :=
    .rel _ _ ⟨w.lift,congrArg (ins A 0 ≫ ·) w.fac_left,congrArg (ins A 1 ≫ ·) w.fac_left⟩
  constructor
  · intro a
    exact ⟨s.lift ≫ a,by simpa only [Category.assoc,Category.id_comp] using post h a⟩
  · intro a b
    refine ⟨fun e => ?_,preRel p⟩
    simpa only [← Category.assoc,s.fac_right,Category.id_comp] using preRel s.lift e

/-- Comparison at the tautological incoming arrow. -/
def Tautological (x : Vertex C) (f : J ⟶ C) (y : Vertex C) : Prop :=
  ∃ F : Points (ToConst f y) → (paths (SSet.const x) f ⟶ mappingSpace x y), OnClasses F ∧
    ∀ a, Composes (leg _ _) (base _ _ ≫ readFamily (edgeAt a)) (F a)

lemma familyOfTautological {x y : Vertex C} {f : J ⟶ C} (h : Tautological x f y) :
    FamilyAction x f y := by
  obtain ⟨F,hF,t⟩ := h
  intro T p hp
  refine ⟨_,(OnClasses.trivial p hp).comp hF,?_⟩
  intro a
  obtain ⟨z,l,r,d⟩ := t a
  exact ⟨p ≫ z,by rw [Category.assoc,l],by rw [Category.assoc,r,Category.assoc],
    by rw [Category.assoc,d]; exact (Category.assoc ..).symm⟩

def unitDiagonal (C : SSet.{u}) : C ≅ Mapping (𝟙_ SSet) C where
  hom := diagonal _ _
  inv := (λ_ _).inv ≫ uncurry (𝟙 _)
  hom_inv_id := by
    rw [leftUnitor_inv_naturality_assoc,← uncurry_natural_left,Category.comp_id,
      diagonal,uncurry_curry]
    rfl
  inv_hom_id := by
    apply uncurry_injective
    rw [uncurry_natural_left,diagonal,uncurry_curry]
    rw [whiskerLeft_snd]
    exact Iso.hom_inv_id_assoc (λ_ _) _

lemma objectOfTautological [C.Quasicategory] (x z y : Vertex C)
    (h : Tautological x (SSet.const (X := 𝟙_ SSet) z) y) : ObjectAction x z y := by
  obtain ⟨F,hF,t⟩ := h
  unfold ToConst at F
  have := MotMapping.exponentials.2 (𝟙_ SSet) C
  let d := diagonal (𝟙_ SSet) C
  have hw : WeakEquivalence (onMaps d z y) := faithful (Change.isoCategorical (unitDiagonal C)) z y
  have := mappingKan z y
  have := mappingKan (d.app _ z) (d.app _ y)
  have k := OnClasses.weakPost (A := 𝟙_ SSet) _ hw
  have r (a : Points (mappingSpace z y)) :
      readFamily (edgeAt (a ≫ onMaps d z y)) = SSet.const (edgeAt a) :=
    readDiag _ (edgeAt a)
  generalize eq : onMaps d z y = q at k r
  clear eq hw
  change mappingSpace z y ⟶ mappingSpace ((diagonal (𝟙_ SSet) C).app _ z) (d.app _ y) at q
  revert k r
  revert q
  rw [diagonalNamed]
  intro q k r
  refine ⟨_,hF.comp k,?_⟩
  intro a
  obtain ⟨b,l,s,m⟩ := t (a ≫ q)
  rw [r,comp_const] at s
  exact ⟨b,l,s,m⟩
end

theorem ofTautological
    (h : ∀ (pt : Vertex Spaces.{u}), Diagram.objectSpace pt = 𝟙_ SSet →
      ∀ (J : SSet.{u+1}), Small.{u} J.N → ∀ (f : J ⟶ Spaces.{u}) (y : Vertex Spaces.{u}),
      Tautological pt f y) : PointEvaluationSpec.pointPreservation.{u,v} := by
  have : Spaces.{u}.Quasicategory := MotMapping.spaces.1
  apply ofPointTests
  intro pt hp K f c hc y
  have hu : Small.{u} (𝟙_ SSet.{u+1}).N := by
    let idUnit : Change (𝟙_ SSet.{u}) (𝟙_ SSet.{u+1}) := unitChange
    exact idUnit.smallN (fun _ => inferInstance)
  exact actionSquare pt f c hc y
    (objectOfTautological _ _ _ (h pt hp _ hu _ _))
    (familyOfTautological (h pt hp _ (smallIndex K) f y))


section
variable {C J T : SSet.{u}} (x : Vertex C) (f : J ⟶ C) (y : Vertex C)

abbrev Incoming := paths (SSet.const x) f
abbrev leftFamily : Incoming x f ⊗ ToConst f y ⟶ Arr C := fst _ _ ≫ leg _ _
abbrev rightFamily : Incoming x f ⊗ ToConst f y ⟶ Arr C :=
  (base (SSet.const x) f ▷ ToConst f y) ≫ Border.swap (forgetEndpoints _ _)

lemma familySides :
    leftFamily x f y ≫ src C = SSet.const x ∧
    leftFamily x f y ≫ tgt C = rightFamily x f y ≫ src C ∧
    rightFamily x f y ≫ tgt C = SSet.const y := by
  have a := endsOf (𝟙 (Incoming x f))
  have b := MappingUniversal.mem (𝟙 (ToConst f y))
  simp only [Category.id_comp] at a b
  refine ⟨by rw [leftFamily,Category.assoc,a.1,comp_const,comp_const],?_,?_⟩
  · rw [leftFamily,Category.assoc,a.2,rightFamily,Category.assoc,src,Border.swapEnd,
        show forgetEndpoints _ _ ≫ evalAt _ 1 0 = _ from b.1,constName,uncurry_natural_left,
        name,uncurry_curry]
    rfl
  · rw [rightFamily,Category.assoc,tgt,Border.swapEnd,
        show forgetEndpoints _ _ ≫ evalAt _ 1 1 = _ from b.2,diagonalNamed,constName,
        uncurry_natural_left,name,uncurry_curry,comp_const,comp_const,comp_const]

abbrev Filler := {t : Incoming x f ⊗ ToConst f y ⟶ Tri C //
  t ≫ edgeRestriction C 2 = leftFamily x f y ∧ t ≫ edgeRestriction C 0 = rightFamily x f y}

lemma hasFiller [C.Quasicategory] : Nonempty (Filler x f y) := by
  obtain ⟨t,l,r⟩ := Comparison.compose _ _ (familySides x f y).2.1
  exact ⟨⟨t,l,r⟩⟩

def comparison (t : Filler x f y) : ToConst f y ⟶ Mapping (Incoming x f) (mappingSpace x y) :=
  curry (restrictTo (t.val ≫ edgeRestriction C 1)
    (by rw [(faceEnds _).1,t.property.1,(familySides _ _ _).1])
    (by rw [(faceEnds _).2.1,t.property.2,(familySides _ _ _).2.2]))

def unpack {X Y : SSet.{u}} (p : Points (Mapping X Y)) : X ⟶ Y :=
  (ρ_ X).inv ≫ uncurry p

lemma unpackStep {X Y : SSet.{u}} {a b : Points (Mapping X Y)} (h : Step a b) :
    Step (unpack a) (unpack b) := by
  obtain ⟨H,rfl,rfl⟩ := h
  refine ⟨(X ◁ (λ_ _).inv) ≫ uncurry H,?_,?_⟩ <;>
    rw [unpack,uncurry_natural_left,← Category.assoc,← Category.assoc] <;> rfl

lemma nameStep {X Y : SSet.{u}} {a b : X ⟶ Y} (h : Step a b) :
    Step (name a) (name b) := by
  obtain ⟨H,rfl,rfl⟩ := h
  refine ⟨curry ((X ◁ (λ_ _).hom) ≫ H),?_,?_⟩ <;> apply uncurry_injective <;>
    rw [uncurry_natural_left,uncurry_curry,name,uncurry_curry,← Category.assoc,← Category.assoc] <;> rfl

lemma unpackClasses {X Y : SSet.{u}} : OnClasses (unpack (X := X) (Y := Y)) := by
  constructor
  · intro b
    refine ⟨name b,?_⟩
    rw [unpack,name,uncurry_curry,Iso.inv_hom_id_assoc]
    exact .refl _
  · intro a b
    refine ⟨fun h => ?_,relMap unpack (fun _ _ => unpackStep)⟩
    have k := relMap name (fun _ _ => nameStep) h
    simpa only [name,unpack,Iso.hom_inv_id_assoc,curry_uncurry] using k

lemma pointConst {X : SSet.{u}} (a : Points X) :
    SSet.const (X := 𝟙_ SSet) (a.app (op ⦋0⦌) PUnit.unit) = a := by
  rw [← const_comp]
  have h : SSet.const (X := 𝟙_ SSet) (Y := 𝟙_ SSet) PUnit.unit = 𝟙 _ :=
    SemiCartesianMonoidalCategory.toUnit_unique _ _
  rw [h,Category.id_comp]

lemma readPoint (a : Points (ToConst f y)) :
    readFamily (edgeAt a) = (ρ_ J).inv ≫ Border.swap (a ≫ forgetEndpoints _ _) := by
  rw [readFamily,edgeAt,unname,pointConst,turn,Border.swap,← curry_natural_left,
    uncurry_natural_left]
  rfl

lemma comparisonAt (t : Filler x f y) (a : Points (ToConst f y)) :
    Composes (leg _ _) (base _ _ ≫ readFamily (edgeAt a))
      (unpack (a ≫ comparison x f y t)) := by
  let i := (ρ_ (Incoming x f)).inv ≫ (Incoming x f ◁ a)
  refine ⟨i ≫ t.val,?_,?_,?_⟩
  · rw [Category.assoc,t.property.1,leftFamily,← Category.assoc]
    change (𝟙 _) ≫ _ = _
    rw [Category.id_comp]
  · rw [Category.assoc,t.property.2,rightFamily,readPoint,Border.swapLeft]
    simp only [← Category.assoc]
    rfl
  · rw [Category.assoc,unpack,comparison,uncurry_natural_left,uncurry_curry]
    rfl

lemma tautologicalOfWeak [C.Quasicategory] (t : Filler x f y)
    (h : WeakEquivalence (comparison x f y t)) : Tautological x f y := by
  have := MotMapping.exponentials.2 J C
  have := mappingKan (Named f) ((diagonal J C).app _ y)
  have := mappingKan x y
  have := MotMapping.exponentials.1 (Incoming x f) (mappingSpace x y)
  exact ⟨_,unpackClasses.comp (OnClasses.weakPost _ h),comparisonAt x f y t⟩
end

theorem ofComparison
    (h : ∀ (pt : Vertex Spaces.{u}), Diagram.objectSpace pt = 𝟙_ SSet →
      ∀ (J : SSet.{u+1}), Small.{u} J.N → ∀ (f : J ⟶ Spaces.{u}) (y : Vertex Spaces.{u})
        (t : Filler pt f y), WeakEquivalence (comparison pt f y t)) :
    PointEvaluationSpec.pointPreservation.{u,v} := by
  have : Spaces.{u}.Quasicategory := MotMapping.spaces.1
  apply ofTautological
  intro pt hp J hJ f y
  obtain ⟨t⟩ := hasFiller pt f y
  exact tautologicalOfWeak pt f y t (h pt hp J hJ f y t)


section Natural
variable {J K C : SSet.{u}}

/-- A single choice on pairs of composable arrows gives strict compatibility
with every change of indexing shape. -/
abbrev Pairs (C : SSet.{u}) := fiberProduct (tgt C) (src C)

def composition (C : SSet.{u}) [C.Quasicategory] :
    {t : Pairs C ⟶ Tri C // t ≫ edgeRestriction _ 2 = first _ _ ∧
      t ≫ edgeRestriction _ 0 = second _ _} := by
  have h : first (tgt C) (src C) ≫ tgt C = second _ _ ≫ src C := by
    ext n z
    exact z.property
  exact ⟨_,(Comparison.compose _ _ h).choose_spec⟩

variable (x : Vertex C) (f : J ⟶ C) (y : Vertex C) (r : K ⟶ J)

def pairsMap : Incoming x f ⊗ ToConst f y ⟶ Pairs C :=
  pairOver (leftFamily x f y) (rightFamily x f y) (familySides _ _ _).2.1

def naturalFiller [C.Quasicategory] : Filler x f y :=
  ⟨pairsMap x f y ≫ (composition C).val,
    by rw [Category.assoc,(composition C).property.1]; rfl,
    by rw [Category.assoc,(composition C).property.2]; rfl⟩

def restrictToConst : ToConst f y ⟶ ToConst (r ≫ f) y :=
  Transformations.restrict r rfl y

lemma pairsNatural :
    (Incoming x (r ≫ f) ◁ restrictToConst f y r) ≫ pairsMap x (r ≫ f) y =
      (reindex x f r ▷ ToConst f y) ≫ pairsMap x f y := by
  apply over_ext
  · rfl
  · change (_ ◁ restrictToConst f y r) ≫ rightFamily x (r ≫ f) y =
      (reindex x f r ▷ _) ≫ rightFamily x f y
    have h := Border.swapLeft (forgetEndpoints (Named (r ≫ f)) ((diagonal K C).app _ y))
      (restrictToConst f y r)
    change Border.swap (forgetEndpoints (Named f) ((diagonal J C).app _ y) ≫
      act ((MonoidalClosed.pre r).app C)) = _ at h
    rw [Border.swapPre] at h
    unfold rightFamily
    rw [← Category.assoc,whisker_exchange,Category.assoc,← h]
    simp only [← Category.assoc]
    rfl

abbrev testMap [C.Quasicategory] := comparison x f y (naturalFiller x f y)

lemma testNatural [C.Quasicategory] :
    restrictToConst f y r ≫ testMap x (r ≫ f) y =
      testMap x f y ≫ (MonoidalClosed.pre (reindex x f r)).app (mappingSpace x y) := by
  apply uncurry_injective
  rw [uncurry_natural_left,uncurry_pre_app,testMap,testMap,comparison,comparison,
    uncurry_curry,uncurry_curry]
  apply mapExt
  change (_ ◁ restrictToConst f y r) ≫ (pairsMap x (r ≫ f) y ≫ (composition C).val) ≫
    edgeRestriction C 1 = (_ ▷ _) ≫ (pairsMap x f y ≫ (composition C).val) ≫ edgeRestriction C 1
  simp only [← Category.assoc,pairsNatural]
end Natural

theorem ofNaturalComparison
    (h : letI : Spaces.{u}.Quasicategory := MotMapping.spaces.1
         ∀ (pt : Vertex Spaces.{u}), Diagram.objectSpace pt = 𝟙_ SSet →
         ∀ (J : SSet.{u+1}), Small.{u} J.N → ∀ (f : J ⟶ Spaces.{u}) (y : Vertex Spaces.{u}),
           WeakEquivalence (testMap pt f y)) :
    PointEvaluationSpec.pointPreservation.{u,v} := by
  have : Spaces.{u}.Quasicategory := MotMapping.spaces.1
  apply ofTautological
  intro pt hp J hJ f y
  exact tautologicalOfWeak pt f y _ (h pt hp J hJ f y)


section Glue
open Descent
variable {C J : SSet.{u}}

def plain (J : SSet.{u}) : Bundle J where
  val {K} _ := K
  proj _ := 𝟙 _
  inc _ i := i
  id _ := rfl
  comp _ _ _ := rfl
  over _ _ := rfl
  pb _ _ b _ h := ⟨b,⟨rfl,h.symm⟩,fun _ e => e.1⟩

def plainDiagram (f : J ⟶ C) : Transformations.Diagram (plain J) C where
  val a := a ≫ f
  nat _ _ := rfl

variable [C.Quasicategory] (x : Vertex C) (f : J ⟶ C) (y : Vertex C)

def tests : Descent.Comparison (Transformations.system (plainDiagram f) y)
    ((evaluated x f).maps (mappingSpace x y)) where
  map a := testMap x (a ≫ f) y
  sq a i := (testNatural x (a ≫ f) y i).symm

lemma glueTests (w : ∀ n (a : Δ[n] ⟶ J), WeakEquivalence (testMap x (a ≫ f) y)) :
    WeakEquivalence (testMap x f y) := by
  have := mappingKan x y
  exact Descent.descent (tests x f y) (Transformations.sheaf _ _) (Bundle.sheaf _ _)
    (Transformations.regular _ _) (Bundle.regular _ _) w (𝟙 J)
end Glue

section
variable {C J A B D : SSet.{u}}

lemma weakAfter {a : A ⟶ B} {b : B ⟶ D} (h : WeakEquivalence a)
    (k : WeakEquivalence (a ≫ b)) : WeakEquivalence b := by
  apply (testsWeak _).mp
  intro K _
  rw [← Function.Bijective.of_comp_iff' ((testsWeak _).mpr h K),← pullComp]
  exact (testsWeak _).mpr k K

lemma weakBoth {a : A ⟶ B} {b : B ⟶ D} (h : WeakEquivalence a)
    (k : WeakEquivalence b) : WeakEquivalence (a ≫ b) :=
  (testsWeak _).mp (((testsWeak _).mpr h).comp ((testsWeak _).mpr k))

open Border hiding Rel
open Contraction in
lemma retractEval [A.Quasicategory] [C.Quasicategory] {r : C ⟶ A} {g : A ⟶ C}
    (H : C ⟶ Arr C) (s : H ≫ src C = 𝟙 _) (t : H ≫ tgt C = r ≫ g)
    (rg : g ≫ r = 𝟙 A)
    (z : Vertex C) (y : Vertex A) (v : H.app _ (g.app _ y) = frozen Δ[1] (g.app _ y))
    (u : (act r).app _ (H.app _ z) = frozen Δ[1] (r.app _ z))
    (p : mappingSpace z (g.app _ y) ⟶ mappingSpace (r.app _ z) y)
    (hp : p ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act r) : WeakEquivalence p := by
  let d := forgetEndpoints (r.app _ z) y
  let l := SSet.const (X := mappingSpace (r.app _ z) y) (H.app _ z)
  have ds : d ≫ src A = SSet.const (r.app _ z) := (MappingUniversal.mem (𝟙 _)).1
  have dt : d ≫ tgt A = SSet.const y := (MappingUniversal.mem (𝟙 _)).2
  have e : l ≫ tgt C = (d ≫ act g) ≫ src C := by
    unfold l; rw [const_comp,src,ev,show d ≫ evalAt A 1 0 = _ from ds,const_comp]
    exact congrArg (fun q : C ⟶ C => SSet.const (X := mappingSpace (r.app _ z) y) (q.app _ z)) t
  obtain ⟨j,jl,jr⟩ := Comparison.compose _ _ e
  let a := restrictTo (j ≫ edgeRestriction C 1) (x := z) (y := g.app _ y)
    (by rw [(faceEnds j).1,jl]; unfold l; rw [const_comp]
        exact congrArg (fun q : C ⟶ C => SSet.const (X := mappingSpace (r.app _ z) y) (q.app _ z)) s)
    (by rw [(faceEnds j).2.1,jr,tgt,ev,show d ≫ evalAt A 1 1 = _ from dt,const_comp])
  have ha := Contraction.weak H s t rg z y v u a j jl jr rfl
  have := mappingKan (r.app _ z) y
  apply weakAfter ha
  have w : Rel (a ≫ p) (𝟙 _) := by
    apply Contraction.sameComposite (j ≫ (ihom Δ[2]).map r) (deg 0 d)
    · rw [postFace,Category.assoc a,hp]; rfl
    · exact degId 0 d 1 (.inr rfl)
    · rw [postFace,jl]; unfold l; rw [const_comp,u,deg0 d _ ds]
    · rw [postFace,jr,actComp,rg,act,CategoryTheory.Functor.map_id,Category.comp_id,
        degId 0 d 0 (.inl rfl)]
  exact (weakIso _).mpr ((moveIso w).mpr (anodyneIso _ (anodyneExtensions.of_isIso _)))

def vertexRestriction (f : J ⟶ C) (y : Vertex C) (k : Vertex J) :
    ToConst f y ⟶ mappingSpace ((Diagram.evaluate C k).app _ (Named f)) y :=
  restrictTo (forgetEndpoints _ _ ≫ act (Diagram.evaluate C k))
    (by
      have s := (MappingUniversal.mem (𝟙 (ToConst f y))).1
      rw [Category.id_comp] at s
      rw [src,ev,show forgetEndpoints _ _ ≫ evalAt _ 1 0 = _ from s,const_comp])
    (by
      have t := (MappingUniversal.mem (𝟙 (ToConst f y))).2
      rw [Category.id_comp] at t
      rw [tgt,ev,show forgetEndpoints _ _ ≫ evalAt _ 1 1 = _ from t,const_comp]
      have h : (Diagram.evaluate C k).app _ ((diagonal J C).app _ y) = y :=
        congrArg (fun q : C ⟶ C => q.app _ y) (Contraction.diagEval C k)
      rw [h])

open Contraction in
lemma lastEval [C.Quasicategory] {n : ℕ} (f : Δ[n] ⟶ C) (y : Vertex C) :
    WeakEquivalence (vertexRestriction f y (last n)) := by
  have := MotMapping.exponentials.2 Δ[n] C
  let η := curry (MappingUniversal.expand n)
  have s : η ≫ src _ = 𝟙 _ := by
    unfold η; rw [src,← end_uncurry,uncurry_curry]
    ext m z; apply stdSimplex.ext; intro; rfl
  have t : η ≫ tgt _ = SSet.const (last n) := by
    unfold η
    rw [tgt,← end_uncurry,uncurry_curry]; rfl
  have h : (η ≫ act f).app _ (last n) = frozen Δ[1] (f.app _ (last n)) := by
    have a : SSet.const (X := 𝟙_ SSet) (last n) ≫ η = SSet.const (frozen Δ[1] (last n)) := by
      apply uncurry_injective
      unfold η
      rw [uncurry_natural_left,uncurry_curry,frozenEq]
      ext m z
      apply stdSimplex.ext
      intro k
      change (if stdSimplex.asOrderHom z.1 k = 0 then Fin.last n else Fin.last n) = Fin.last n
      split <;> rfl
    rw [const_comp] at a
    have b := ConcreteCategory.congr_hom (NatTrans.congr_app a (op ⦋0⦌)) PUnit.unit
    rw [constVertex,constVertex] at b
    rw [NatTrans.comp_app,ConcreteCategory.comp_apply,b,frozenAct]
  refine retractEval (induced C η) ?_ ?_ (diagEval C (last n)) (Named f) y
    (inducedConstant η y) (evalComponent η _ f h) (vertexRestriction f y _) rfl
  · rw [src,inducedEnd,show η ≫ evalAt _ 1 0 = 𝟙 _ from s,pre_id]; rfl
  · rw [tgt,inducedEnd,show η ≫ evalAt _ 1 1 = _ from t,preConst]
end


section Object
variable {C J A B T : SSet.{u}}

lemma curryRel {a b : A ⊗ B ⟶ T} (h : Rel a b) : Rel (curry a) (curry b) := by
  apply relMap _ _ h
  rintro _ _ ⟨H,rfl,rfl⟩
  exact ⟨curry ((α_ _ _ _).inv ≫ H),by rw [← curry_natural_left]; rfl,
    by rw [← curry_natural_left]; rfl⟩

def productPairs (x z y : Vertex C) :
    mappingSpace x z ⊗ mappingSpace z y ⟶ Pairs C :=
  pairOver (fst _ _ ≫ forgetEndpoints _ _) (snd _ _ ≫ forgetEndpoints _ _)
    (by
      have a := (MappingUniversal.mem (𝟙 (mappingSpace x z))).2
      have b := (MappingUniversal.mem (𝟙 (mappingSpace z y))).1
      simp only [Category.id_comp] at a b
      rw [Category.assoc,Category.assoc,a,b,comp_const,comp_const])

variable [C.Quasicategory] (x z y : Vertex C)

def action : mappingSpace z y ⟶ Mapping (mappingSpace x z) (mappingSpace x y) :=
  let t := productPairs x z y ≫ (composition C).val
  curry (restrictTo (t ≫ edgeRestriction C 1)
    (by
      rw [(faceEnds _).1,show t ≫ edgeRestriction _ 2 = _ from
        (Category.assoc _ _ _).trans (congrArg (productPairs x z y ≫ ·) (composition C).property.1)]
      change (fst _ _ ≫ forgetEndpoints x z) ≫ src C = _
      have a := (MappingUniversal.mem (𝟙 (mappingSpace x z))).1
      rw [Category.id_comp] at a
      rw [Category.assoc,a,comp_const])
    (by
      rw [(faceEnds _).2.1,show t ≫ edgeRestriction _ 0 = _ from
        (Category.assoc _ _ _).trans (congrArg (productPairs x z y ≫ ·) (composition C).property.2)]
      change (snd _ _ ≫ forgetEndpoints z y) ≫ tgt C = _
      have a := (MappingUniversal.mem (𝟙 (mappingSpace z y))).2
      rw [Category.id_comp] at a
      rw [Category.assoc,a,comp_const]))

lemma actionAt (a : A ⟶ mappingSpace x z) (b : B ⟶ mappingSpace z y) :
    Composes (fst _ _ ≫ a ≫ forgetEndpoints _ _) (snd _ _ ≫ b ≫ forgetEndpoints _ _)
      (uncurry (b ≫ action x z y ≫ (MonoidalClosed.pre a).app _)) := by
  refine ⟨(a ⊗ₘ b) ≫ productPairs x z y ≫ (composition C).val,?_,?_,?_⟩
  · rw [Category.assoc,Category.assoc,(composition C).property.1]; rfl
  · rw [Category.assoc,Category.assoc,(composition C).property.2]; rfl
  · rw [← Category.assoc b,uncurry_pre_app,uncurry_natural_left,action,uncurry_curry]
    rfl

lemma simplexTest {n : ℕ} (f : Δ[n] ⟶ C)
    (h : ∀ z, WeakEquivalence (action x z y)) : WeakEquivalence (testMap x f y) := by
  let k := Restriction.last.{u} n
  let r := Diagram.evaluate C k
  obtain ⟨p,hp,wp⟩ : ∃ p : ToConst f y ⟶ mappingSpace (f.app _ k) y,
      p ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act r ∧ WeakEquivalence p := by
    rw [← Contraction.evalNamed k f]
    exact ⟨vertexRestriction f y k,rfl,lastEval f y⟩
  have := MotMapping.exponentials.2 Δ[n] C
  have := mappingKan (Named f) ((diagonal Δ[n] C).app _ y)
  have := mappingKan x y
  have := MotMapping.exponentials.1 (mappingSpace x (f.app _ k)) (mappingSpace x y)
  let a := atIndex x f k
  have wa := MappingTest.preWeak a ((testsWeak _).mp (lastTests x f)) (mappingSpace x y)
  apply (testsWeak _).mp
  apply Tests.cancel ((testsWeak _).mpr wa)
  apply (testsWeak _).mpr
  have e : p ≫ action x (f.app _ k) y =
      testMap x f y ≫ (MonoidalClosed.pre a).app (mappingSpace x y) := by
    have m : (mappingSpace x (f.app _ k) ◁ p) ≫ productPairs x (f.app _ k) y =
        (a ▷ ToConst f y) ≫ pairsMap x f y := by
      apply over_ext
      · rfl
      · change snd _ _ ≫ p ≫ forgetEndpoints _ _ = (a ▷ _) ≫ rightFamily x f y
        rw [hp,← atCross k (forgetEndpoints (Named f) ((diagonal Δ[n] C).app _ y))]
        rfl
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_pre_app,action,testMap,comparison,uncurry_curry,uncurry_curry]
    apply mapExt
    change (_ ◁ p) ≫ (productPairs x (f.app _ k) y ≫ (composition C).val) ≫
      edgeRestriction C 1 = (a ▷ _) ≫ (pairsMap x f y ≫ (composition C).val) ≫ edgeRestriction C 1
    simp only [← Category.assoc,m]
  rw [← e]
  exact weakBoth wp (h _)
end Object


section Enriched
open GeoVolumeTwo.MotMappingEnriched Crossing
open GeoVolumeTwo.MotMappingColimits (transpose evaluate_transpose evaluate_inj)
local notation "U" => Crossing.up
variable {C K P : SSet.{u}}

lemma faceCross (t : P ⟶ Tri (Mapping K C)) (i : Fin 3) :
    Family.cross t ≫ edgeRestriction C i =
      Family.cross (t ≫ edgeRestriction (Mapping K C) i) := by
  apply uncurry_injective
  rw [edgeRestriction,uncurry_pre_app,Family.cross,Family.cross,uncurry_curry,
    uncurry_curry,edgeRestriction,uncurry_pre_app,uncurry_natural_left]
  rfl

lemma crossConstant (t : P ⟶ Arr C) (K : SSet.{u}) :
    Family.cross (t ≫ act (diagonal K C)) = snd K P ≫ t := by
  apply uncurry_injective
  rw [Family.cross,uncurry_curry,act,uncurry_natural_right,diagonal,uncurry_natural_left,
      uncurry_curry,uncurry_natural_left]
  rfl

lemma postWeakMap [K.KanComplex] [P.KanComplex] (f : K ⟶ P) (h : WeakEquivalence f)
    (A : SSet.{u}) : WeakEquivalence ((ihom A).map f) := by
  have := MotMapping.exponentials.1 A K
  have := MotMapping.exponentials.1 A P
  obtain ⟨r,l,k⟩ := inverse f h
  have aux {D : SSet.{u}} (a : D ⟶ D) (e : Step (𝟙 _) a) :
      Rel ((ihom A).map a) (𝟙 _) := by
    let q := uncurry (𝟙 (Mapping A D))
    have s := curryRel (preRel q (.rel _ _ e))
    rw [Category.comp_id,curry_natural_right] at s
    unfold q at s
    rw [curry_uncurry,Category.id_comp] at s
    exact .symm _ _ s
  exact isoOfInverse _ ((ihom A).map r)
    (by rw [← CategoryTheory.Functor.map_comp]; exact aux _ k)
    (by rw [← CategoryTheory.Functor.map_comp]; exact aux _ l)

variable (X Y Z : Space.{u})

def atPointMap : U Y.val ⟶ lifted X Y := transpose (X := X) (Y := Y) (fst _ _)

lemma atPointWeak (hx : X.val = 𝟙_ SSet) : WeakEquivalence (atPointMap X Y) := by
  have : Y.val.KanComplex := Y.property
  have := liftKan Y.val
  have := liftedKan X Y
  let c : Vertex (U X.val) := ⟨by rw [hx]; exact PUnit.unit⟩
  let j (A : SSet.{u+1}) : A ⟶ A ⊗ U X.val :=
    CartesianMonoidalCategory.lift (𝟙 _) (SSet.const c)
  let i := j (lifted X Y) ≫ evaluateFamily X Y
  have e : atPointMap X Y ≫ i = 𝟙 _ := by
    have w := evaluate_transpose (X := X) (Y := Y) (fst (U Y.val) (U X.val))
    exact congrArg (j (U Y.val) ≫ ·) w
  have d : i ≫ atPointMap X Y = 𝟙 _ := by
    apply evaluate_inj (X := X) (Y := Y)
    have w : MotMappingColimits.evaluate (i ≫ atPointMap X Y) =
        (i ▷ U X.val) ≫ MotMappingColimits.evaluate (atPointMap X Y) := rfl
    rw [w,atPointMap,evaluate_transpose]
    ext n z
    change (evaluateFamily X Y).app n ((j _).app n z.1) = (evaluateFamily X Y).app n z
    apply congrArg (fun v => (evaluateFamily X Y).app n v)
    refine Prod.ext rfl ?_
    have : Subsingleton ((U X.val).obj n) := by rw [hx]; change Subsingleton (ULift.{u+1} PUnit.{u+1}); infer_instance
    exact Subsingleton.elim _ _
  exact isoOfInverse _ i (by rw [e]; exact .refl _) (by rw [d]; exact .refl _)

def readMap : lifted Y Z ⟶ Mapping (U Y.val) (U Z.val) :=
  curry ((β_ _ _).hom ≫ evaluateFamily Y Z)

lemma readWeak : WeakEquivalence (readMap Y Z) := by
  have : Z.val.KanComplex := Z.property
  have := liftKan Z.val
  have := liftedKan Y Z
  have := MotMapping.exponentials.1 (U Y.val) (U Z.val)
  let q := uncurry (𝟙 (Mapping (U Y.val) (U Z.val)))
  let i := transpose (X := Y) (Y := Z) ((β_ _ _).hom ≫ q)
  have e : readMap Y Z ≫ i = 𝟙 _ := by
    apply evaluate_inj (X := Y) (Y := Z)
    have w : MotMappingColimits.evaluate (readMap Y Z ≫ i) =
        (readMap Y Z ▷ U Y.val) ≫ MotMappingColimits.evaluate i := rfl
    have a : (U Y.val ◁ readMap Y Z) ≫ q = (β_ _ _).hom ≫ evaluateFamily Y Z := by
      unfold q; rw [← uncurry_natural_left,Category.comp_id,readMap,uncurry_curry]
    rw [w,show MotMappingColimits.evaluate i = _ from evaluate_transpose (X := Y) (Y := Z) _]
    exact (congrArg ((β_ _ _).hom ≫ ·) a)
  have d : i ≫ readMap Y Z = 𝟙 _ := by
    apply uncurry_injective
    rw [uncurry_natural_left,readMap,uncurry_curry]
    exact congrArg ((β_ _ _).hom ≫ ·) (evaluate_transpose (X := Y) (Y := Z) ((β_ _ _).hom ≫ q))
  exact isoOfInverse _ i (by rw [e]; exact .refl _) (by rw [d]; exact .refl _)


abbrev fromPoint := atPointMap X Y ≫ reverse (vertex X) (vertex Y)

lemma gridPoint :
    Family.cross (Crossing.leg (grid X Y (fst _ _))) =
    fst _ _ ≫ fromPoint X Y ≫ forgetEndpoints _ _ := by
  have h := grid_flat (X := X) (Y := Y) (atPointMap X Y)
  unfold atPointMap at h
  rw [evaluate_transpose] at h
  rw [fromPoint,atPointMap,← h]
  rfl

lemma gridComposite :
    Family.cross (Crossing.comparison (grid X Y (fst _ _)) Z ≫ forgetEndpoints _ _) =
      (β_ _ _).hom ≫ evaluateFamily Y Z ≫ fromPoint X Z ≫ forgetEndpoints _ _ := by
  let p := (β_ _ _).hom ≫ evaluateFamily Y Z
  have h := grid_flat (X := X) (Y := Z) (p ≫ atPointMap X Z)
  have e : MotMappingColimits.evaluate (p ≫ atPointMap X Z) =
      (p ▷ U X.val) ≫ MotMappingColimits.evaluate (atPointMap X Z) := rfl
  rw [e,atPointMap,evaluate_transpose] at h
  refine Eq.trans ?_ (congrArg (· ≫ forgetEndpoints _ _) h)
  apply uncurry_injective
  change uncurry (Family.cross (curry (curry (encode
      (postcompose (grid X Y (fst _ _)) Z)).val))) =
    uncurry ((ρ_ _).inv ≫ curry (MotMappingCore.swap _ _ ≫ uncurry (uncurry
      (curry (curry (encode (grid X Z ((p ▷ U X.val) ≫ fst _ _))).val)))))
  rw [Family.cross,uncurry_curry,uncurry_curry,uncurry_curry,uncurry_natural_left,
    uncurry_curry,uncurry_curry,uncurry_curry]
  ext m z
  apply MotMappingCore.LongHom.row_ext
  · rfl
  intros
  rfl


lemma enrichedComposes :
    Composes (fst _ _ ≫ fromPoint X Y ≫ forgetEndpoints _ _)
      (snd _ _ ≫ reverse (vertex Y) (vertex Z) ≫ forgetEndpoints _ _)
      (uncurry (readMap Y Z ≫ (ihom (U Y.val)).map (fromPoint X Z))) := by
  let d := grid X Y (fst _ _)
  refine ⟨Family.cross (Crossing.triangle d Z),?_,?_,?_⟩
  · erw [faceCross,triangle_bottom,crossPre,show d = grid X Y (fst _ _) from rfl,gridPoint]
    rfl
  · erw [faceCross,triangle_right,← Category.assoc,crossConstant]
  · erw [faceCross,triangle_diag,show d = grid X Y (fst _ _) from rfl,gridComposite,
      uncurry_natural_right,readMap,uncurry_curry]
    rfl

lemma fromPointWeak (hx : X.val = 𝟙_ SSet) : WeakEquivalence (fromPoint X Y) :=
  weakBoth (atPointWeak X Y hx) (reverseWeak X Y)

lemma enrichedAction [Spaces.{u}.Quasicategory] (hx : X.val = 𝟙_ SSet) :
    WeakEquivalence (action (vertex X) (vertex Y) (vertex Z)) := by
  have : Z.val.KanComplex := Z.property
  have := liftKan Z.val
  have := liftedKan Y Z
  have := liftedKan ((vertex Y).ob 0) ((vertex Z).ob 0)
  have := mappingKan (vertex X) (vertex Z)
  have := MotMapping.exponentials.1 (U Y.val) (mappingSpace (vertex X) (vertex Z))
  let a := fromPoint X Y
  let b : lifted Y Z ⟶ mappingSpace (vertex Y) (vertex Z) := reverse (vertex Y) (vertex Z)
  have h := curryRel (sameComposite (enrichedComposes X Y Z)
    (actionAt (vertex X) (vertex Y) (vertex Z) a b))
  erw [curry_uncurry,curry_uncurry] at h
  have w := weakBoth (readWeak Y Z) (postWeakMap _ (fromPointWeak X Z hx) (U Y.val))
  have v := (weakIso _).mpr ((moveIso h).mp ((weakIso _).mp w))
  apply (testsWeak _).mp
  apply Tests.cancel ((testsWeak _).mpr
    (MappingTest.preWeak a (fromPointWeak X Y hx) (mappingSpace (vertex X) (vertex Z))))
  exact (testsWeak _).mpr (weakAfter (a := b) (reverseWeak Y Z) v)
end Enriched

end GeoVolumeTwo.MotYonedaFree.Restriction.Point

namespace GeoVolumeTwo.MotYonedaFree.Restriction
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingExistence GeoVolumeTwo.MotMappingEnriched
theorem pointPreservation : PointPreservation.{u,v} := by
  apply Point.ofNaturalComparison
  have : Spaces.{u}.Quasicategory := MotMapping.spaces.1
  intro pt hp J _ f y
  apply Point.glueTests
  intro n a
  apply Point.simplexTest
  intro z
  have h : (pt.ob 0).val = 𝟙_ SSet := hp
  rw [vertex_eq pt,vertex_eq z,vertex_eq y]
  exact Point.enrichedAction _ _ _ h
end GeoVolumeTwo.MotYonedaFree.Restriction

