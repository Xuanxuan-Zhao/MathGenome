import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaDensity
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMapping
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaEmbedding
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotYoneda
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.Embedding GeoVolumeTwo.Mot.Density
open MonoidalClosed
open GeoVolumeTwo.MotMappingCore
variable {A C J : SSet.{u}}

/-- Interchange the diagram and arrow variables in a family of legs. -/
def transposeLeg (e : J ⟶ Mapping Δ[1] C) : Δ[1] ⟶ Mapping J C :=
  curry ((β_ _ _).hom ≫ uncurry e)

lemma transposeEnd (e : J ⟶ Mapping Δ[1] C) (i : Fin 2) :
    (evalAt _ 1 i).app _ (Named (transposeLeg e)) = Named (e ≫ evalAt C 1 i) := by
  have h : name (transposeLeg e) ≫ evalAt _ 1 i = name (e ≫ evalAt C 1 i) := by
    rw [← end_uncurry, name, uncurry_curry, ← Category.assoc, transposeLeg,
      name, ← curry_natural_left, ← end_uncurry]
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit

def elementCocone (j : A ⟶ C) (X : Vertex C) (t : J ⟶ paths j (SSet.const X)) :
    Vertex (cocones (t ≫ first _ _ ≫ j)) :=
  ⟨(X, Named (transposeLeg (t ≫ second _ _))), by
    obtain ⟨p,q⟩ := condition t
    rw [end_uncurry] at p
    erw [end_uncurry, SSet.comp_const] at q
    apply Prod.ext
    · change (fixedDiagram _).app _ X = (evalAt _ 1 0).app _ (Named _)
      erw [transposeEnd, p]
      exact congrArg Named (Category.assoc _ _ _).symm
    · change (diagonal J C).app _ X = (evalAt _ 1 1).app _ (Named _)
      erw [transposeEnd, q, diagonalNamed]⟩

lemma elementLegs (j : A ⟶ C) (X : Vertex C) (t : J ⟶ paths j (SSet.const X)) :
    legs _ (elementCocone j X t) = t ≫ second _ _ := by
  unfold legs
  dsimp only [elementCocone]
  rw [constName, uncurry_natural_left (SemiCartesianMonoidalCategory.toUnit _), name, uncurry_curry]
  change curry ((β_ _ _).hom ≫ uncurry (transposeLeg (t ≫ second _ _))) = _
  rw [transposeLeg, uncurry_curry]
  simp


open GeoVolumeTwo.MotMappingExistence SSet
variable {K T B : SSet.{u+1}}

lemma smallComma (h : Small.{u} B.N) (j : B ⟶ presheaves B) (X : Vertex (presheaves B)) :
    Small.{u} (paths j (SSet.const X)).N := by
  apply smallN
  intro m
  let T := stdSimplex.{u+1}.obj m.unop
  let g := SSet.const (X := B) X
  have := smallLevels h m
  have hb : Small.{u} (T ⟶ B) :=
    small_of_injective (β := B.obj m) (by exact SSet.yonedaEquiv.injective)
  have hf (a : T ⟶ B) : Small.{u} (families (a ≫ j) (a ≫ g)) :=
    smallFamilies (smallLevels (smallOpposite h)) (smallDelta _) _ _
  let enc : (T ⟶ paths j g) → Σ a : T ⟶ B, families (a ≫ j) (a ≫ g) :=
    fun p => ⟨p ≫ first _ _, p ≫ second _ _, by
      have w := condition p
      rw [end_uncurry, end_uncurry] at w
      exact w⟩
  have hinj : Function.Injective enc := by
    intro x y e
    apply over_ext
    · exact congrArg Sigma.fst e
    · exact congrArg (fun z : Σ a : T ⟶ B, families (a ≫ j) (a ≫ g) => z.2.val) e
  have hs := small_of_injective hinj
  exact small_of_injective (β := T ⟶ paths j g) SSet.yonedaEquiv.symm.injective
lemma identityEquivalence (A : SSet.{u}) : CategoricalEquivalence (𝟙 A) := by
  refine ⟨𝟙 A, ?_, ?_⟩ <;> rw [Category.id_comp] <;> exact ⟨Iso.refl _⟩

open Diagram

lemma denseOfPointwise (h : Small.{u} B.N) [B.Quasicategory] (j : B ⟶ presheaves B)
    (hp : ∀ (X : Vertex (presheaves B)) (k : Vertex B.op),
      let t := 𝟙 (paths j (SSet.const X))
      let f := t ≫ first _ _ ≫ j
      ∃ d, imageCocone (evaluate _ k) f (elementCocone j X t) d ∧
        IsColimit (f ≫ evaluate _ k) d) : dense.{u,u+1} j := by
  intro X
  have := MotMapping.spaces.{u}.1
  have := MotMapping.exponentials.{u+1}.2 B.op Spaces.{u}
  let t := 𝟙 (paths j (SSet.const X))
  refine ⟨_, smallComma h j X, Pointwise.pathsQuasi _ _, t, identityEquivalence _,
    elementCocone j X t, rfl, elementLegs j X t, ?_⟩
  exact ((MotMapping.pointwise B.op (smallOpposite h)).2.2 _
    (smallComma h j X) _).2 _ |>.mpr (hp X)
end GeoVolumeTwo.MotYoneda
open MonoidalClosed
namespace GeoVolumeTwo.MotYoneda.Factorization
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore SSet
open MappingUniversal Pointwise Comparison CartesianMonoidalCategory
variable {A C T : SSet.{u}}

def stationary (p : T ⟶ A) : T ⟶ Arr A := curry (snd _ _ ≫ p)

lemma stationary_end (p : T ⟶ A) (i : Fin 2) :
    stationary p ≫ evalAt A 1 i = p := by
  rw [← end_uncurry, stationary, uncurry_curry, ← Category.assoc]
  exact Category.id_comp p

lemma stationary_map (p : T ⟶ A) (f : A ⟶ C) :
    stationary p ≫ act f = stationary (p ≫ f) := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,stationary,stationary,uncurry_curry,uncurry_curry,Category.assoc]

lemma map_constant (p : T ⟶ Arr A) (x : Vertex C) :
    p ≫ act (SSet.const x) = stationary (SSet.const x) := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,stationary,uncurry_curry,comp_const,comp_const]

def shorten (T : SSet.{u}) : Δ[1] ⊗ (Δ[1] ⊗ T) ⟶ Δ[1] ⊗ T where
  app m := ↾fun z => (stdSimplex.objMk
    ((stdSimplex.asOrderHom z.1) ⊓ (stdSimplex.asOrderHom z.2.1)),z.2.2)
  naturality := by intros; rfl

lemma shorten_end (i : Fin 2) :
    MappingCore.atEnd i (Δ[1] ⊗ T) ≫ shorten T =
      if i = 0 then snd _ _ ≫ MappingCore.atEnd 0 T else 𝟙 _ := by
  fin_cases i <;> ext m z
  · apply stdSimplex.ext; intro j
    change min (0 : Fin 2) (stdSimplex.asOrderHom z.1 j) = 0
    exact min_eq_left (Fin.zero_le _)
  · rfl
  · apply stdSimplex.ext; intro j
    change min (1 : Fin 2) (stdSimplex.asOrderHom z.1 j) = stdSimplex.asOrderHom z.1 j
    exact min_eq_right (Fin.le_last _)
  · rfl

lemma shorten_side (i : Fin 2) :
    Δ[1] ◁ MappingCore.atEnd i T ≫ shorten T = MappingCore.atEnd i (Δ[1] ⊗ T) ≫ shorten T := by
  ext m z
  · apply stdSimplex.ext; intro j
    exact min_comm (stdSimplex.asOrderHom z.1 j) i
  · rfl

lemma prefixes (p : T ⟶ Arr A) :
    ∃ w : T ⟶ Arr (Arr A), w ≫ act (src A) = stationary (p ≫ src A) ∧
      w ≫ act (tgt A) = p ∧ w ≫ src (Arr A) = stationary (p ≫ src A) ∧
      w ≫ tgt (Arr A) = p ∧
      ∀ {U : SSet.{u}} (i : U ⟶ T) (a : Vertex A), i ≫ p = stationary (SSet.const a) →
        i ≫ w = stationary (i ≫ p) := by
  refine ⟨curry (curry (shorten T ≫ uncurry p)),?_,?_,?_,?_,?_⟩
  · apply uncurry_injective
    rw [act,uncurry_natural_right,uncurry_curry,src,← end_uncurry,uncurry_curry,
      ← Category.assoc,shorten_end,ite_eq_left rfl,Category.assoc,end_uncurry,stationary,uncurry_curry]
  · apply uncurry_injective
    rw [act,uncurry_natural_right,uncurry_curry,tgt,← end_uncurry,uncurry_curry,
      ← Category.assoc,shorten_end,ite_eq_right (by decide : (1 : Fin 2) ≠ 0),Category.id_comp]
  · rw [src,← end_uncurry,uncurry_curry]
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,← Category.assoc,shorten_side,shorten_end,
      ite_eq_left rfl,Category.assoc,end_uncurry,stationary,uncurry_curry]
  · rw [tgt,← end_uncurry,uncurry_curry]
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,← Category.assoc,shorten_side,shorten_end,
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0),Category.id_comp]

  · intro U i a ha
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,ha,stationary,uncurry_curry]
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,uncurry_natural_left,stationary,uncurry_curry]
    have eq : Δ[1] ◁ (Δ[1] ◁ i) ≫ shorten T = shorten U ≫ Δ[1] ◁ i := rfl
    have he := congrArg uncurry ha
    rw [uncurry_natural_left,stationary,uncurry_curry,comp_const] at he
    rw [← Category.assoc,eq,Category.assoc,he,comp_const,comp_const,comp_const]

lemma stationary_pre {U : SSet.{u}} (i : U ⟶ T) (p : T ⟶ A) :
    i ≫ stationary p = stationary (i ≫ p) := by
  apply uncurry_injective
  rw [uncurry_natural_left,stationary,stationary,uncurry_curry,uncurry_curry]
  rfl

variable (j : A ⟶ C) (X : Vertex C) (a : Vertex A)
abbrev el := paths j (SSet.const X)
abbrev proj : el j X ⟶ A := base _ _
abbrev total := paths (SSet.const a) (proj j X)
abbrev obj : total j X a ⟶ el j X := base _ _
abbrev arrow : total j X a ⟶ Arr A := leg _ _
abbrev fiber := fiberAt j (SSet.const X) a

lemma arrowEnds :
    arrow j X a ≫ src A = SSet.const a ∧ arrow j X a ≫ tgt A = obj j X a ≫ proj j X := by
  have h := endsOf (𝟙 (total j X a))
  rw [Category.id_comp,Category.id_comp,comp_const] at h
  exact h

def sectionMap : fiber j X a ⟶ total j X a :=
  pack (intoPaths j (SSet.const X) a) (stationary (SSet.const a))
    (by rw [src,stationary_end,comp_const]) (by rw [tgt,stationary_end]; rfl)

instance : Mono (sectionMap j X a) where
  right_cancellation := by
    intro Z p q h
    apply intoInj (g := SSet.const X) (f := j) a
    exact congrArg (· ≫ obj j X a) h

lemma lift [C.Quasicategory] :
    ∃ d : total j X a ⟶ Arr (el j X), d ≫ act (proj j X) = arrow j X a ∧
      d ≫ tgt _ = obj j X a ∧
      sectionMap j X a ≫ d = stationary (intoPaths j (SSet.const X) a) := by
  let i := sectionMap j X a
  let b := obj j X a ≫ leg j (SSet.const X)
  have ib : i ≫ b = inc j (SSet.const X) a := rfl
  have ia : i ≫ arrow j X a = stationary (SSet.const a) := rfl
  have h := endsOf (obj j X a)
  have m := mem (𝟙 (fiber j X a))
  rw [Category.id_comp] at m
  obtain ⟨z,l,r,t,k⟩ := fillLim i (arrow j X a) X j b (stationary (i ≫ b))
    (by rw [tgt,ev,(arrowEnds j X a).2]; exact h.1)
    (by rw [tgt,ev,(arrowEnds j X a).2]; exact h.2)
    (stationary_end _ 1)
    (by rw [stationary_map,← Category.assoc i (arrow j X a),ia,stationary_map,ib,inc,m.1,const_comp])
    (by rw [stationary_map,← Category.assoc i (arrow j X a),ia,stationary_map,ib,inc,m.2,const_comp])
  obtain ⟨d,p,q⟩ := bundle (f := j) (g := SSet.const X) (arrow j X a) z l r
  refine ⟨d,p,?_,?_⟩
  · apply over_ext
    · erw [← ev d (proj j X) 1,p]; exact (arrowEnds j X a).2
    · erw [← ev d (leg j (SSet.const X)) 1,q]; exact t
  · apply arrExt
    · rw [Category.assoc,p,stationary_map]; exact ia
    · rw [Category.assoc,q,stationary_map]; exact k

/-- The total space of pairs (a → b, j(b) → X) retracts up to homotopy
onto the pairs whose first arrow is the identity. -/
theorem retract [C.Quasicategory] :
    ∃ (r : total j X a ⟶ fiber j X a) (H : total j X a ⟶ Arr (total j X a)),
      sectionMap j X a ≫ r = 𝟙 _ ∧ H ≫ src _ = r ≫ sectionMap j X a ∧ H ≫ tgt _ = 𝟙 _ ∧
      sectionMap j X a ≫ H = stationary (sectionMap j X a) := by
  obtain ⟨d,p,q,k⟩ := lift j X a
  have ds : (d ≫ src _) ≫ proj j X = SSet.const a := by
    rw [src,← ev,p,(arrowEnds j X a).1]
  obtain ⟨r,hr⟩ := factorAt (f := j) (g := SSet.const X) a _ ds
  obtain ⟨w,s,t,w₀,w₁,fix⟩ := prefixes (arrow j X a)
  rw [(arrowEnds j X a).1] at s w₀
  obtain ⟨H,h,l⟩ := bundle (f := SSet.const a) (g := proj j X) d w
    (s.trans (map_constant d a).symm) (t.trans p.symm)
  refine ⟨r,H,?_,?_,?_,?_⟩
  · apply intoInj (f := j) (g := SSet.const X) a
    rw [Category.assoc,hr,← Category.assoc,k,src,stationary_end,Category.id_comp]
  · apply over_ext
    · erw [← ev H (obj j X a) 0,h]
      exact hr.symm
    · erw [← ev H (arrow j X a) 0,l,w₀]
      change _ = r ≫ stationary (SSet.const a)
      apply uncurry_injective
      rw [uncurry_natural_left,stationary,stationary,uncurry_curry,uncurry_curry,
        comp_const,comp_const,comp_const]
  · apply over_ext
    · erw [← ev H (obj j X a) 1,h,q]; rfl
    · erw [← ev H (arrow j X a) 1,l,w₁]; rfl

  · apply arrExt
    · rw [Category.assoc,h,k,stationary_map]; rfl
    · rw [Category.assoc,l,stationary_map]
      exact fix _ a rfl


open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

lemma anodyneOfRetraction (i : A ⟶ T) [Mono i] (r : T ⟶ A) (H : T ⟶ Arr T)
    (k : i ≫ r = 𝟙 _) (s : H ≫ src _ = r ≫ i) (t : H ≫ tgt _ = 𝟙 _)
    (h : i ≫ H = stationary i) : anodyneExtensions i := by
  intro E S p hp
  have : Fibration p := (HomotopicalAlgebra.fibration_iff _).mpr hp
  constructor
  intro f g sq
  let D := Subcomplex.range i
  let K := (β_ T Δ[1]).hom ≫ uncurry H
  have k₀ : MotKan.endpoint T 0 ≫ K = r ≫ i := (end_uncurry H 0).trans s
  have k₁ : MotKan.endpoint T 1 ≫ K = 𝟙 _ := (end_uncurry H 1).trans t
  have hk : (i ▷ _) ≫ K = fst _ _ ≫ i := by
    have e := congrArg uncurry h
    rw [uncurry_natural_left,stationary,uncurry_curry] at e
    exact congrArg ((β_ A Δ[1]).hom ≫ ·) e
  let a := fst (D : SSet) Δ[1] ≫ D.ι ≫ r ≫ f
  have ha : a ≫ p = (D.ι ▷ _) ≫ K ≫ g := by
    apply (cancel_epi (Subcomplex.toRange i ▷ Δ[1])).mp
    change (fst A Δ[1] ≫ i ≫ r ≫ f) ≫ p = (i ▷ _) ≫ K ≫ g
    rw [← Category.assoc i,k,Category.id_comp,Category.assoc,sq.w,← Category.assoc _ K,hk,
      Category.assoc]
  obtain ⟨L,_,l,m⟩ := MotKan.prism D p 0 (r ≫ f) a (K ≫ g)
    (by rw [Category.assoc,sq.w,← Category.assoc _ K,k₀,Category.assoc]) ha rfl
  refine ⟨⟨MotKan.endpoint _ 1 ≫ L,?_,?_⟩⟩
  · have e := congrArg (MotKan.endpoint A 1 ≫ (Subcomplex.toRange i ▷ Δ[1]) ≫ ·) l
    change i ≫ MotKan.endpoint T 1 ≫ L = i ≫ r ≫ f at e
    rwa [← Category.assoc i r,k,Category.id_comp] at e
  · rw [Category.assoc,m,← Category.assoc,k₁,Category.id_comp]

theorem section_anodyne [C.Quasicategory] : anodyneExtensions (sectionMap j X a) := by
  obtain ⟨r,H,k,s,t,h⟩ := retract j X a
  exact anodyneOfRetraction _ r H k s t h

end GeoVolumeTwo.MotYoneda.Factorization

namespace GeoVolumeTwo.MotYoneda.Evaluation
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore SSet
open MappingUniversal Pointwise Comparison GeoVolumeTwo.MotMappingExistence.Crossing
open GeoVolumeTwo.MotMappingEnriched GeoVolumeTwo.MotMappingPointwise
variable {J B : SSet.{u+1}} (F : J ⟶ Spaces.{u}) (c : Vertex (cocones F))

def transformation : Coend.pt ⟶ mappingSpace (Named F) (Named (fixed J (c.val.1.ob 0))) :=
  restrictTo (SSet.const c.val.2)
    (by
      have e := (barEnds c Coend.pt).1
      rw [const_comp (g := fixedDiagram F)] at e
      exact e)
    (by
      have e := (barEnds c Coend.pt).2
      rw [const_comp (g := diagonal J Spaces),diagonalNamed,vertex_eq (foot c)] at e
      exact e)

def bridge : Bridge F (fixed J (c.val.1.ob 0)) Coend.pt :=
  decode (prismEquiv _ _ _ (transformation F c))

lemma colimit (h : ∀ Y : Space.{u}, Kan.WeakTest (comparison (bridge F c) Y)) :
    IsColimit F c := by
  refine isColimitOfComparison _ h c (vertex_eq _) ?_
  rw [MotMappingExistence.Crossing.leg,bridge,encode_decode]
  change _ = (curry (curry (uncurry (uncurry
    (transformation F c ≫ forgetEndpoints _ _))))).app _ PUnit.unit
  rw [curry_uncurry,curry_uncurry]
  change c.val.2 = (SSet.const (X := Coend.pt) c.val.2).app _ PUnit.unit
  simp

open Embedding Diagram
variable (j : B ⟶ presheaves B) (X : Vertex (presheaves B)) (k : Vertex B.op)
abbrev index := paths j (SSet.const X)
abbrev diagram := 𝟙 (index j X) ≫ first _ _ ≫ j
abbrev evaluated := diagram j X ≫ Diagram.evaluate Spaces k

def cocone : Vertex (cocones (evaluated j X k)) :=
  (mapCocone (diagram j X) (Diagram.evaluate Spaces k)).app _
    (elementCocone j X (𝟙 _))

theorem densityOfComparison (h : Small.{u} B.N) [B.Quasicategory]
    (test : ∀ X k (Y : Space.{u}), Kan.WeakTest
      (comparison (bridge (evaluated j X k) (cocone j X k)) Y)) : Density.dense.{u,u+1} j := by
  apply denseOfPointwise h j
  intro X k
  exact (imageCocone_iff _ _ _).mpr (colimit _ (cocone j X k) (test X k))

end GeoVolumeTwo.MotYoneda.Evaluation

namespace GeoVolumeTwo.MotYoneda.Factorization
open GeoVolumeTwo.Mot SSet HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

lemma weakOfAnodyne {A T Y : SSet.{u}} [A.KanComplex] [Y.KanComplex]
    (i : A ⟶ T) (g : T ⟶ Y) (hi : anodyneExtensions i)
    (hg : Mot.WeakEquivalence (i ≫ g)) : Mot.WeakEquivalence g := by
  let : MorphismProperty.HasFunctorialFactorization anodyneExtensions
      (fibrations SSet.{u}) := MotKan.factorization
  let F := MorphismProperty.functorialFactorizationData anodyneExtensions (fibrations SSet.{u})
  let q := F.factorizationData g
  have hp : Fibration q.p := (HomotopicalAlgebra.fibration_iff _).mpr q.hp
  have hw := (MotKan.weakIso _).mp hg
  have ht := MotKan.liftComposite (i ≫ q.i) q.p
    (anodyneExtensions.comp_mem _ _ hi q.hi) (by rw [Category.assoc,q.fac]; exact hw)
  have he := MotKan.trivialIso q.p ht
  exact ⟨⟨_,isFibrant_of_fibration q.p⟩,⟨Y,inferInstance⟩,q.i,𝟙 _,q.p,q.hi,
    anodyneExtensions.of_isIso _,q.fac.trans (Category.comp_id _).symm,he.1,he.2⟩

open Embedding Diagram
theorem totalEvaluation {B : SSet.{u+1}} [B.Quasicategory] (j : B ⟶ presheaves B)
    (hr : represents j) (X : Vertex (presheaves B)) (a : Vertex B) :
    let ev := evaluate Spaces.{u} (SSet.opObjEquiv.symm a)
    ∃ g : total j X a ⟶ SSet.uliftFunctor.{u+1,u}.obj (objectSpace (ev.app _ X)),
      Mot.WeakEquivalence g ∧ Mot.WeakEquivalence (sectionMap j X a ≫ g) := by
  intro ev
  have := MotMapping.spaces.{u}.1
  have := MotMapping.exponentials.{u+1}.2 B.op Spaces.{u}
  have : (fiber j X a).KanComplex := MotMappingCore.Pointwise.mappingKan _ _
  have : (objectSpace (ev.app _ X)).KanComplex := ((ev.app _ X).ob 0).property
  have := MotMappingEnriched.liftKan (objectSpace (ev.app _ X))
  obtain ⟨pt,_,_,_,_,_,h⟩ := hr
  obtain ⟨e,_,v,_,_,he,_⟩ := h a X
  obtain ⟨r,_,k,_⟩ := retract j X a
  have w : Mot.WeakEquivalence (sectionMap j X a ≫ r ≫ e ≫ v) := by
    rw [← Category.assoc,k,Category.id_comp]
    exact he
  exact ⟨_,weakOfAnodyne _ _ (section_anodyne j X a) w,w⟩

end GeoVolumeTwo.MotYoneda.Factorization

namespace GeoVolumeTwo.MotYoneda.Under
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore SSet
open MappingUniversal Pointwise Comparison Embedding Diagram

variable {A C : SSet.{u}} (a : Vertex A)
abbrev under := paths (SSet.const a) (𝟙 A)
abbrev target : under a ⟶ A := base _ _
abbrev edge : under a ⟶ Arr A := leg _ _

def fibers : SSet.{u} where
  obj n := Σ b : Vertex A, (mappingSpace a b).obj n
  map {_ _} f := ↾fun x => ⟨x.1, (mappingSpace a x.1).map f x.2⟩
  map_id := by
    intro m; apply ConcreteCategory.hom_ext; intro x
    exact congrArg (Sigma.mk x.1) (ConcreteCategory.congr_hom ((mappingSpace a x.1).map_id m) x.2)
  map_comp := by
    intro m n k f g; apply ConcreteCategory.hom_ext; intro x
    exact congrArg (Sigma.mk x.1) (ConcreteCategory.congr_hom ((mappingSpace a x.1).map_comp f g) x.2)

def part (b : Vertex A) : mappingSpace a b ⟶ fibers a where
  app _ := ↾fun z => ⟨b,z⟩
  naturality := by intros; rfl

def collect (p : ∀ b : Vertex A, mappingSpace a b ⟶ C) : fibers a ⟶ C where
  app n := ↾fun z => (p z.1).app n z.2
  naturality := by
    intro m n f
    ext z
    exact NatTrans.naturality_apply (p z.1) f z.2

lemma collect_ext {f g : fibers a ⟶ C} (e : ∀ b, part a b ≫ f = part a b ≫ g) : f = g := by
  ext n x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (e x.1) n) x.2

def inj (b : Vertex A) : mappingSpace a b ⟶ under a :=
  pack (SSet.const b) (forgetEndpoints a b)
    (by rw [comp_const]; simpa only [Category.id_comp] using (mem (𝟙 (mappingSpace a b))).1)
    (by rw [Category.comp_id]; simpa only [Category.id_comp] using (mem (𝟙 (mappingSpace a b))).2)

def includeFibers := collect a (inj a)

instance : Mono (includeFibers a) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  rintro ⟨b,x⟩ ⟨c,y⟩ e
  have q := congrArg (fun z : (under a).obj n => z.val.1) e
  change (SSet.const (X := mappingSpace a b) b).app n x =
    (SSet.const (X := mappingSpace a c) c).app n y at q
  have eq : b = c := by
    have w := congrArg (A.map (SimplexCategory.const ⦋0⦌ n.unop 0).op) q
    simp at w
    rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← Functor.map_comp] at w
    rw [← op_comp, show SimplexCategory.const ⦋0⦌ n.unop 0 ≫ SimplexCategory.const n.unop ⦋0⦌ 0 = 𝟙 _ by subsingleton,op_id] at w
    simpa using w
  subst c
  have h : x = y := Subtype.ext (Prod.ext (by rfl)
    (congrArg (fun z : (under a).obj n => z.val.2) e))
  subst y
  rfl

lemma edgeEnds : edge a ≫ src A = SSet.const a ∧ edge a ≫ tgt A = target a := by
  have h := endsOf (𝟙 (under a))
  rw [Category.id_comp,Category.id_comp,comp_const,Category.comp_id] at h
  exact h

lemma assemble [C.Quasicategory] (F : A ⟶ C) (pt : Vertex C) (u₀ : Vertex (Arr C))
    (s : (src C).app _ u₀ = pt) (t : (tgt C).app _ u₀ = F.app _ a)
    (e : ∀ b, mappingSpace a b ⟶ mappingSpace pt (F.app _ b))
    (tri : ∀ b, mappingSpace a b ⟶ Tri C)
    (l : ∀ b, tri b ≫ edgeRestriction _ 2 = SSet.const u₀)
    (r : ∀ b, tri b ≫ edgeRestriction _ 0 = forgetEndpoints a b ≫ act F)
    (d : ∀ b, tri b ≫ edgeRestriction _ 1 = e b ≫ forgetEndpoints _ _) :
    ∃ w : under a ⟶ Arr C, w ≫ src C = SSet.const pt ∧ w ≫ tgt C = target a ≫ F ∧
      ∀ b, inj a b ≫ w = e b ≫ forgetEndpoints _ _ := by
  obtain ⟨z,x,y,k⟩ := liftSpine (includeFibers a) (SSet.const u₀) (edge a ≫ act F)
    (collect a tri) (by rw [const_comp,t,src,ev,(edgeEnds a).1,const_comp])
    (by rw [comp_const]; apply collect_ext; intro b
        rw [← Category.assoc,comp_const]; exact l b)
    (by apply collect_ext; intro b
        rw [← Category.assoc]; exact r b)
  refine ⟨z ≫ edgeRestriction _ 1,?_,?_,?_⟩
  · rw [(faceEnds z).1,x,const_comp,s]
  · rw [(faceEnds z).2.1,y,tgt,ev,(edgeEnds a).2]
  · intro b
    have m : inj a b ≫ z = tri b := by
      change (part a b ≫ includeFibers a) ≫ z = _
      rw [Category.assoc,k]; rfl
    rw [← Category.assoc,m,d]

/-- A coherent family of points over the undercategory, inducing the
Yoneda equivalences on all fixed-target fibers simultaneously. -/
theorem family {B : SSet.{u+1}} [B.Quasicategory] (j : B ⟶ presheaves B)
    (hr : represents j) (hf : fullyFaithful j) (x : Vertex B) :
    let F := j ≫ evaluate Spaces.{u} (SSet.opObjEquiv.symm x)
    ∃ pt : Vertex Spaces.{u}, objectSpace pt = 𝟙_ SSet ∧
    ∃ w : under x ⟶ Arr Spaces.{u}, w ≫ src _ = SSet.const pt ∧ w ≫ tgt _ = target x ≫ F ∧
      ∀ b, ∃ e : mappingSpace x b ⟶ mappingSpace pt (F.app _ b),
        Mot.WeakEquivalence e ∧ inj x b ≫ w = e ≫ forgetEndpoints _ _ := by
  intro F
  have := MotMapping.spaces.{u}.1
  have := MotMapping.exponentials.{u+1}.2 B.op Spaces.{u}
  obtain ⟨pt,hpt,s,_,s₀,s₁,h⟩ := hr
  let u₀ := s 0 (B.σ 0 x)
  have hu : (src Spaces).app _ u₀ = pt := by
    unfold u₀
    rw [src,s₀]
    simp
  have hv : (tgt Spaces).app _ u₀ = F.app _ x := by
    unfold u₀
    rw [tgt,s₁]
    have aux (f : ⦋0⦌ ⟶ ⦋1⦌) : B.map f.op (B.σ 0 x) = x := by
      change B.map f.op (B.map (SimplexCategory.σ 0).op x) = x
      rw [← ConcreteCategory.comp_apply,← B.map_comp,← op_comp,
        show f ≫ SimplexCategory.σ 0 = 𝟙 _ by subsingleton,op_id,B.map_id]; rfl
    rw [aux,aux]
    change (uncurry (𝟙 (presheaves B))).app _ (_, _) =
      (uncurry (𝟙 (presheaves B))).app _
        ((SSet.const (X := 𝟙_ SSet) (SSet.opObjEquiv.symm x)).app _ PUnit.unit,j.app _ x)
    simp
  choose d hd wd using hf x
  have spec (b : Vertex B) :
      ∃ (e : mappingSpace x b ⟶ mappingSpace pt (F.app _ b))
        (t : mappingSpace x b ⟶ Tri Spaces.{u}), Mot.WeakEquivalence e ∧
        t ≫ edgeRestriction _ 2 = SSet.const u₀ ∧
        t ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act F ∧
        t ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _ := by
    obtain ⟨e,t,_,we,_,_,l,r,k⟩ := h x (j.app _ b)
    refine ⟨d b ≫ e,d b ≫ t,?_,?_,?_,?_⟩
    · have := mappingKan x b
      have := mappingKan (j.app _ x) (j.app _ b)
      have := mappingKan pt (F.app _ b)
      exact (MotKan.weakIso _).mpr (((MotKan.weakIso _).mp (wd b)).comp
        ((MotKan.weakIso _).mp we))
    · rw [Category.assoc,l,comp_const]
    · rw [Category.assoc,r,← Category.assoc,hd,Category.assoc,← Functor.map_comp]
    · rw [Category.assoc,k,Category.assoc]; rfl
  choose e t we l r k using spec
  obtain ⟨w,p,q,z⟩ := assemble x F pt u₀ hu hv e t l r k
  exact ⟨pt,hpt,w,p,q,fun b => ⟨e b,we b,z b⟩⟩

end GeoVolumeTwo.MotYoneda.Under

namespace GeoVolumeTwo.MotYoneda.Factorization
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore SSet
open MappingUniversal Pointwise Comparison Embedding Diagram
variable {A C : SSet.{u}} (j : A ⟶ C) (X : Vertex C) (a : Vertex A)

def forgetElement : total j X a ⟶ Under.under a :=
  pack (obj j X a ≫ proj j X) (arrow j X a)
    (by rw [comp_const]; exact (arrowEnds j X a).1)
    (by rw [Category.comp_id]; exact (arrowEnds j X a).2)

def atElement (z : Vertex (el j X)) :
    mappingSpace a ((proj j X).app _ z) ⟶ total j X a :=
  pack (SSet.const z) (forgetEndpoints a ((proj j X).app _ z))
    (by rw [comp_const]; simpa only [Category.id_comp] using
      (mem (𝟙 (mappingSpace a ((proj j X).app _ z)))).1)
    (by rw [const_comp]; simpa only [Category.id_comp] using
      (mem (𝟙 (mappingSpace a ((proj j X).app _ z)))).2)

lemma forget_atElement (z : Vertex (el j X)) :
    atElement j X a z ≫ forgetElement j X a = Under.inj a ((proj j X).app _ z) := by
  apply over_ext
  · exact const_comp z (proj j X)
  · rfl

/-- Presentation of the evaluated diagram by families of points on the
factorization space, with the comparison specified on every fiber. -/
theorem evaluatedPoints {B : SSet.{u+1}} [B.Quasicategory] (f : B ⟶ presheaves B)
    (hr : represents f) (hf : fullyFaithful f) (P : Vertex (presheaves B)) (b : Vertex B) :
    let D := Evaluation.evaluated f P (SSet.opObjEquiv.symm b)
    ∃ pt : Vertex Spaces.{u}, objectSpace pt = 𝟙_ SSet ∧
    ∃ w : total f P b ⟶ Arr Spaces.{u}, w ≫ src _ = SSet.const pt ∧
      w ≫ tgt _ = obj f P b ≫ D ∧
      ∀ z : Vertex (el f P),
        ∃ e : mappingSpace b ((proj f P).app _ z) ⟶ mappingSpace pt (D.app _ z),
          Mot.WeakEquivalence e ∧ atElement f P b z ≫ w = e ≫ forgetEndpoints _ _ := by
  intro D
  obtain ⟨pt,hpt,w,l,r,k⟩ := Under.family f hr hf b
  refine ⟨pt,hpt,forgetElement f P b ≫ w,?_,?_,?_⟩
  · rw [Category.assoc,l,comp_const]
  · rw [Category.assoc,r]; rfl
  · intro z
    rw [← Category.assoc,forget_atElement]
    exact k _

end GeoVolumeTwo.MotYoneda.Factorization
open CartesianMonoidalCategory MonoidalClosed
open scoped SSet.modelCategoryQuillen
namespace GeoVolumeTwo.MotYoneda.DensityTransport
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingPointwise
open MappingUniversal Pointwise Comparison SSet Border

variable {A B C D J K T : SSet.{u}}

/-- Transport prescribed at time 1, relative to a subcomplex of the parameter space. -/
def Right (p : C ⟶ D) : Prop :=
  ∀ ⦃T : SSet.{u}⦄ (U : T.Subcomplex) (a : (U : SSet) ⟶ Arr C)
    (y : T ⟶ C) (b : T ⟶ Arr D), a ≫ tgt _ = U.ι ≫ y →
    a ≫ act p = U.ι ≫ b → y ≫ p = b ≫ tgt _ →
    ∃ z : T ⟶ Arr C, U.ι ≫ z = a ∧ z ≫ tgt _ = y ∧ z ≫ act p = b

def At (p : C ⟶ D) (x : Vertex D) : Prop :=
  ∀ ⦃T : SSet.{u}⦄ (U : T.Subcomplex) (a : (U : SSet) ⟶ C),
    a ≫ p = SSet.const x → ∃ z : T ⟶ C, U.ι ≫ z = a ∧ z ≫ p = SSet.const x

lemma combine (L : J.Subcomplex) (U : T.Subcomplex)
    (a : J ⊗ (U : SSet) ⟶ C) (b : (L : SSet) ⊗ T ⟶ C)
    (w : (L.ι ▷ _) ≫ a = (_ ◁ U.ι) ≫ b) :
    ∃ g : (L.unionProd U : SSet) ⟶ C,
      Subcomplex.unionProd.ι₁ L U ≫ g = a ∧ Subcomplex.unionProd.ι₂ L U ≫ g = b := by
  let q := Subcomplex.unionProd.isPushout L U
  exact ⟨q.desc _ _ w,q.inl_desc _ _ _,q.inr_desc _ _ _⟩

lemma restrictRight {p : C ⟶ D} (h : Right p)
    (L : J.Subcomplex) (q : Border.Rel L.ι p) : Right q.π := by
  let π : Mapping J C ⟶ q.pt := q.π
  change Right π
  intro T U a y b u v w
  let g : q.pt ⟶ Mapping L C := q.fst
  let f : q.pt ⟶ Mapping J D := q.snd
  have eg : π ≫ g = (pre L.ι).app C := q.π_fst
  have ef : π ≫ f = (ihom J).map p := q.π_snd
  have comm : g ≫ (ihom L.toSSet).map p = f ≫ (pre L.ι).app D := q.isPullback.w
  obtain ⟨c,l,r⟩ := combine L U (swap a) (swap (b ≫ act g))
    (by rw [← swapPre,← swapLeft,← Category.assoc,← v,actComp,eg])
  obtain ⟨z,k,t,m⟩ := h (L.unionProd U) c (uncurry y) (swap (b ≫ act f))
    (by
      apply (Subcomplex.unionProd.isPushout L U).hom_ext
      · rw [← Category.assoc,l,tgt,swapEnd,u,uncurry_natural_left,Subcomplex.unionProd.ι₁_ι_assoc]
      · rw [← Category.assoc,r,tgt,swapEnd,ev,← w,Category.assoc,eg,
          uncurry_pre_app,Subcomplex.unionProd.ι₂_ι_assoc])
    (by
      apply (Subcomplex.unionProd.isPushout L U).hom_ext
      · rw [← Category.assoc,l,Subcomplex.unionProd.ι₁_ι_assoc,
          ← swapRight,← swapLeft,← Category.assoc,← v,actComp,ef]
      · rw [← Category.assoc,r,Subcomplex.unionProd.ι₂_ι_assoc,
          ← swapRight,← swapPre,actComp,actComp,comm])
    (by rw [tgt,swapEnd,ev,← w,Category.assoc,ef,uncurry_natural_right])
  obtain ⟨d,rfl⟩ := swapSurj z
  refine ⟨d,swapInj ?_,uncurry_injective ?_,?_⟩
  · rw [swapLeft,← Subcomplex.unionProd.ι₁_ι,Category.assoc,k,l]
  · rw [tgt,← swapEnd]; exact t
  apply uncurry_injective
  apply q.hom_ext
  · change uncurry _ ≫ g = uncurry b ≫ g
    rw [← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg uncurry (swapInj (by
      rw [actComp,eg,swapPre,← Subcomplex.unionProd.ι₂_ι,Category.assoc,k,r]))
  · change uncurry _ ≫ f = uncurry b ≫ f
    rw [← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg uncurry (swapInj (by rw [actComp,ef,swapRight,m]))

lemma restrictAt {p : C ⟶ D} {x : Vertex D} (h : At p x)
    (L : J.Subcomplex) (q : Border.Rel L.ι p) (v : Vertex q.pt)
    (hv : q.snd.app _ v = frozen J x) : At q.π v := by
  let π : Mapping J C ⟶ q.pt := q.π
  change At π v
  intro T U a w
  let g : q.pt ⟶ Mapping L C := q.fst
  let f : q.pt ⟶ Mapping J D := q.snd
  have eg : π ≫ g = (pre L.ι).app C := q.π_fst
  have ef : π ≫ f = (ihom J).map p := q.π_snd
  have comm : g ≫ (ihom L.toSSet).map p = f ≫ (pre L.ι).app D := q.isPullback.w
  let b := SSet.const (X := T) v
  have e : U.ι ≫ b = a ≫ π := (comp_const _ _).trans w.symm
  have s : uncurry (b ≫ f) = SSet.const x := by
    unfold b; rw [const_comp,show f.app _ v = _ from hv,← frozenEq]
  obtain ⟨c,l,r⟩ := combine L U (uncurry a) (uncurry (b ≫ g))
    (by rw [← uncurry_pre_app,← uncurry_natural_left,← Category.assoc,e,Category.assoc,eg])
  obtain ⟨z,k,t⟩ := h (L.unionProd U) c (by
    apply (Subcomplex.unionProd.isPushout L U).hom_ext
    · rw [← Category.assoc,l,← uncurry_natural_right,← ef,← Category.assoc,← e,Category.assoc,
        uncurry_natural_left,s,comp_const,comp_const]
    · rw [← Category.assoc,r,← uncurry_natural_right,Category.assoc,comm,← Category.assoc,
        uncurry_pre_app,s,comp_const,comp_const])
  refine ⟨curry z,uncurry_injective ?_,?_⟩
  · rw [uncurry_natural_left,uncurry_curry,← Subcomplex.unionProd.ι₁_ι,Category.assoc,k,l]
  apply q.hom_ext
  · change (curry z ≫ π) ≫ g = b ≫ g
    apply uncurry_injective
    rw [Category.assoc,eg,uncurry_pre_app,uncurry_curry,← Subcomplex.unionProd.ι₂_ι,Category.assoc,k,r]
  · change (curry z ≫ π) ≫ f = b ≫ f
    apply uncurry_injective
    rw [Category.assoc,ef,uncurry_natural_right,uncurry_curry,t,s]

lemma simpleLift {p : C ⟶ D} (h : Right p) {n : ℕ} (b : Δ[n] ⟶ D)
    (hb : ∀ x, At p (b.app _ x)) : ∃ z, z ≫ p = b := by
  let x := stdSimplex.obj₀Equiv.symm (Fin.last n)
  let U : (Δ[n] : SSet.{u}).Subcomplex := ⊥
  have empty : Limits.IsInitial (U : SSet) := Subcomplex.isInitialBot
  obtain ⟨y,_,w⟩ := hb x U (empty.to _) (empty.hom_ext _ _)
  obtain ⟨z,_,_,k⟩ := h U (empty.to _) y (curry (expand n ≫ b))
    (empty.hom_ext _ _) (empty.hom_ext _ _) (by
      rw [w,tgt,← end_uncurry,uncurry_curry,← Category.assoc]
      exact (const_comp x b).symm)
  refine ⟨z ≫ src _,?_⟩
  rw [src,← ev,k,← end_uncurry,uncurry_curry,← Category.assoc]
  have e : MappingCore.atEnd 0 Δ[n] ≫ expand.{u} n = 𝟙 _ := by
    ext m t; apply stdSimplex.ext; intro; rfl
  rw [e,Category.id_comp]

/-- Homotopies over a fixed diagram are sections of the relative arrow object. -/
lemma connect {p : C ⟶ D} (h : Right p) {a b : T ⟶ C} (w : a ≫ p = b ≫ p)
    (hv : ∀ x, At p ((a ≫ p).app _ x))
    (ih : ∀ ⦃E F : SSet.{u}⦄ (q : E ⟶ F), Right q → ∀ g : T ⟶ F,
      (∀ x, At q (g.app _ x)) → ∃ z, z ≫ q = g) :
    ∃ t : T ⟶ Arr C, t ≫ src C = a ∧ t ≫ tgt C = b ∧ t ≫ act p = still (a ≫ p) := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom ∂Δ[1].ι p
  let π : Arr C ⟶ q.pt := q.π
  let f : q.pt ⟶ Mapping bd C := q.fst
  let g : q.pt ⟶ Arr D := q.snd
  have l : π ≫ f = (pre ∂Δ[1].ι).app C := q.π_fst
  have r : π ≫ g = act p := q.π_snd
  have u : pairEnds a b ≫ (ihom bd).map p = still (a ≫ p) ≫ (pre ∂Δ[1].ι).app D := by
    rw [pairPost,w]
    exact ((pairIff _ _ _).mpr ⟨stillEnd _ _,stillEnd _ _⟩).symm
  let z := q.isPullback.lift _ _ u
  have z₁ : z ≫ f = pairEnds a b := q.isPullback.lift_fst _ _ _
  have z₂ : z ≫ g = still (a ≫ p) := q.isPullback.lift_snd _ _ _
  obtain ⟨t,k⟩ := ih π (restrictRight h _ q) z (fun x => restrictAt (hv x) _ q _ (by
    change (z ≫ g).app _ x = _
    rw [z₂,stillVertex]))
  have e := (pairIff a b t).mp (by rw [← l,← Category.assoc,k,z₁])
  exact ⟨t,e.1,e.2,by rw [← r,← Category.assoc,k,z₂]⟩

/-- The right fibration criterion of HTT 2.1.3.4, using relative prisms.
Lift the simplex provisionally, then repair its boundary by a vertical homotopy.
The homotopy lives over a base of strictly smaller dimension. -/
lemma boundary (n : ℕ) : ∀ ⦃C D : SSet.{u}⦄ (p : C ⟶ D), Right p →
    ∀ (a : (∂Δ[n] : SSet) ⟶ C) (b : Δ[n] ⟶ D), a ≫ p = ∂Δ[n].ι ≫ b →
    (∀ x, At p (b.app _ x)) → ∃ z : Δ[n] ⟶ C, ∂Δ[n].ι ≫ z = a ∧ z ≫ p = b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro C D p h a b e v
    obtain ⟨y,w⟩ := simpleLift h b v
    obtain ⟨t,l,r,k⟩ := connect h (a := a) (b := ∂Δ[n].ι ≫ y)
      (by rw [Category.assoc,w,e]) (by rw [e]; exact fun x => v x.val) (by
        intro E F q hq g vg
        apply skeletalLift
        intro m x c hc
        exact ih m ((∂Δ[n] : SSet.{u}).dim_lt_of_nonDegenerate x n)
          q hq c _ hc (fun t => vg ((SSet.yonedaEquiv.symm x.val).app _ t)))
    obtain ⟨z,s,_,m⟩ := h ∂Δ[n] t y (still b) r
      (by rw [k,stillPre,e]) (by rw [w,tgt,stillEnd])
    exact ⟨z ≫ src _,by rw [← Category.assoc,s,l],by rw [src,← ev,m,stillEnd]⟩

theorem trivial {p : C ⟶ D} (h : Right p) (v : ∀ x, At p x) : Kan.Trivial p := by
  apply (MotKan.boundary _).mp
  intro n
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨z,l,r⟩ := boundary n p h a b sq.w (fun x => v _)
  exact ⟨⟨z,l,r⟩⟩

/-- A single varying source with fixed target admits backwards transport. -/
lemma sourceRight [D.Quasicategory] (f : J ⟶ D) (y : Vertex D) :
    Right (base f (SSet.const y)) := by
  intro T U a b d k m n
  let g := SSet.const (X := J) y
  obtain ⟨l,r⟩ := arrSides a
  obtain ⟨s,t⟩ := endsOf b
  obtain ⟨w,lw,rw',tw,uw⟩ := fillLim U.ι d y f (b ≫ leg f g) (a ≫ act (leg f g))
    (by rw [tgt,ev,← n]; exact s)
    (by rw [tgt,ev,← n]; exact t)
    (by rw [tgt,ev,k,Category.assoc])
    (by rw [l,m,Category.assoc])
    (by rw [r,m,Category.assoc])
  obtain ⟨z,o,e⟩ := bundle (f := f) (g := g) d w lw rw'
  refine ⟨z,arrExt ?_ ?_,over_ext ?_ ?_,o⟩
  · rw [Category.assoc,o,m]
  · rw [Category.assoc,e,uw]
  · erw [← ev z (base f g) 1,o,n]
  · erw [← ev z (leg f g) 1,e,tw]; rfl

def Left (q : A ⟶ J) : Prop :=
  ∀ ⦃T : SSet.{u}⦄ (x : T ⟶ A) (d : T ⟶ Arr J), x ≫ q = d ≫ src _ →
    ∃ z : T ⟶ Arr A, z ≫ src _ = x ∧ z ≫ act q = d

lemma targetLeft [D.Quasicategory] (f : J ⟶ D) (y : Vertex D) :
    Left (base (SSet.const y) f) := by
  intro T x d n
  let U : T.Subcomplex := ⊥
  have empty : Limits.IsInitial (U : SSet) := Subcomplex.isInitialBot
  let g := SSet.const (X := J) y
  obtain ⟨s,t⟩ := endsOf x
  obtain ⟨w,l,r,k,_⟩ := fillCol U.ι d y f (x ≫ leg g f) (empty.to _)
    (by rw [src,ev,← n]; exact s) (by rw [src,ev,← n]; exact t)
    (empty.hom_ext _ _) (empty.hom_ext _ _) (empty.hom_ext _ _)
  obtain ⟨z,o,e⟩ := bundle (f := g) (g := f) d w l r
  refine ⟨z,over_ext ?_ ?_,o⟩
  · erw [← ev z (base g f) 0,o,n]
  · erw [← ev z (leg g f) 0,e,k]; rfl

end GeoVolumeTwo.MotYoneda.DensityTransport
namespace GeoVolumeTwo.MotYoneda.DensityTransport
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingPointwise
open MappingUniversal Pointwise Comparison SSet Border
variable {A B C D J K T E : SSet.{u}}

lemma anodyneVia (U : T.Subcomplex) (H : Δ[1] ⊗ T ⟶ T)
    (s : MappingCore.atEnd 0 T ≫ H = 𝟙 _)
    (t : Subcomplex.range (MappingCore.atEnd 1 T ≫ H) ≤ U)
    (h : Subcomplex.range (Δ[1] ◁ U.ι ≫ H) ≤ U) : anodyneExtensions U.ι := by
  intro X Y p hp
  have : HomotopicalAlgebra.Fibration p := (HomotopicalAlgebra.fibration_iff _).mpr hp
  constructor
  intro a b sq
  let r := Subcomplex.lift _ t
  let w := Subcomplex.lift _ h
  obtain ⟨z,_,l,k⟩ := MotKan.prism U p 1 (r ≫ a)
    ((β_ _ _).hom ≫ w ≫ a) ((β_ _ _).hom ≫ H ≫ b)
    (by rw [Category.assoc,sq.w]; rfl)
    (by rw [Category.assoc,Category.assoc,sq.w]; rfl)
    (by rw [← Category.assoc,← Category.assoc,← Category.assoc U.ι]
        congr 1)
  refine ⟨⟨MotKan.endpoint T 0 ≫ z,?_,?_⟩⟩
  · have m : U.ι ≫ MotKan.endpoint T 0 = MotKan.endpoint _ 0 ≫ (U.ι ▷ _) := rfl
    rw [← Category.assoc,m,Category.assoc,l,← Category.assoc,← Category.assoc]
    suffices d : (MotKan.endpoint _ 0 ≫ (β_ _ _).hom) ≫ w = 𝟙 _ by rw [d,Category.id_comp]
    apply (cancel_mono U.ι).mp
    exact (show U.ι ≫ MappingCore.atEnd 0 T ≫ H = 𝟙 _ ≫ U.ι by rw [s]; simp)
  · rw [Category.assoc,k,← Category.assoc _ H,← Category.assoc]
    exact (congrArg (· ≫ b) s).trans (Category.id_comp b)

/-- The top face and the cylinder on the specified subcomplex. -/
def corner (U : T.Subcomplex) : (Δ[1] ⊗ T).Subcomplex where
  obj m := {z | z.1 = stdSimplex.const 1 1 m ∨ z.2 ∈ U.obj m}
  map := by
    intro m n f z hz
    rcases hz with hz|hz
    · left
      change (Δ[1] : SSet.{u}).map f z.1 = _
      rw [hz]; rfl
    · exact Or.inr (U.map f hz)

def advance (T : SSet.{u}) : Δ[1] ⊗ (Δ[1] ⊗ T) ⟶ Δ[1] ⊗ T :=
  (α_ _ _ _).inv ≫ (expand 1 ▷ T)

lemma advance_zero : MappingCore.atEnd 0 (Δ[1] ⊗ T) ≫ advance T = 𝟙 _ := by
  ext m z
  · apply stdSimplex.ext; intro i; rfl
  · rfl

lemma advance_one : MappingCore.atEnd 1 (Δ[1] ⊗ T) ≫ advance T =
    snd _ _ ≫ MappingCore.atEnd 1 T := by
  ext m z
  · apply stdSimplex.ext; intro i; rfl
  · rfl

lemma advance_corner (U : T.Subcomplex) {m} (x : (Δ[1] : SSet.{u}).obj m)
    (z : (Δ[1] ⊗ T).obj m) (hz : z ∈ (corner U).obj m) :
    (advance T).app m (x,z) ∈ (corner U).obj m := by
  rcases hz with hz|hz
  · left
    change (expand 1).app _ (x,z.1) = _
    rw [hz]
    apply stdSimplex.ext
    intro i
    change (if stdSimplex.asOrderHom x i = 0 then (1 : Fin 2) else Fin.last 1) = 1
    split <;> rfl
  · exact Or.inr hz

lemma corner_anodyne {q : E ⟶ J} (hq : Left q) (U : T.Subcomplex) (d : Δ[1] ⊗ T ⟶ J) :
    anodyneExtensions ((corner U).preimage (first d q)).ι := by
  let X := fiberProduct d q
  let π := first d q
  let e := second d q
  let a := Δ[1] ◁ π ≫ advance T
  have a₀ : MappingCore.atEnd 0 X ≫ a = π := by
    change π ≫ MappingCore.atEnd 0 (Δ[1] ⊗ T) ≫ advance T = _
    rw [advance_zero,Category.comp_id]
  obtain ⟨g,s,w⟩ := hq e (curry (a ≫ d)) (by
    rw [src,← end_uncurry,uncurry_curry,← Category.assoc,a₀]
    exact (fiberProductSquare d q).w.symm)
  have k := congrArg uncurry w
  rw [act,uncurry_natural_right,uncurry_curry] at k
  let H := pairOver a (uncurry g) k.symm
  apply anodyneVia _ H
  · apply over_ext
    · exact a₀
    · exact (end_uncurry g 0).trans s
  · intro m z hz
    obtain ⟨x,rfl⟩ := hz
    change (MappingCore.atEnd 1 X ≫ a ≫ 𝟙 _).app m x ∈ (corner U).obj m
    rw [Category.comp_id]
    change (π ≫ MappingCore.atEnd 1 (Δ[1] ⊗ T) ≫ advance T).app m x ∈ _
    rw [advance_one]
    exact Or.inl rfl
  · intro m z hz
    obtain ⟨x,rfl⟩ := hz
    exact advance_corner U x.1 (π.app _ x.2.val) x.2.property
end GeoVolumeTwo.MotYoneda.DensityTransport
namespace GeoVolumeTwo.MotYoneda.DensityTransport
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingPointwise
open MappingUniversal Pointwise Comparison SSet Border
variable {C E J M T : SSet.{u}} (p : C ⟶ J) (q : E ⟶ J)
  (f : fiberProduct p q ⟶ M) (g : E ⟶ M)

/-- A lift through p together with a path to g after pairing with each point above it.
The path is specified after arbitrary reindexing, so the data form a simplicial set. -/
structure Datum (m : SimplexCategoryᵒᵖ) where
  x : C.obj m
  path : ∀ ⦃n⦄ (α : m ⟶ n) (e : E.obj n), p.app _ (C.map α x) = q.app _ e → (Arr M).obj n
  natural : ∀ ⦃n k⦄ (α : m ⟶ n) (β : n ⟶ k) (e : E.obj n) h h',
    (Arr M).map β (path α e h) = path (α ≫ β) (E.map β e) h'
  start : ∀ ⦃n⦄ (α : m ⟶ n) (e : E.obj n) h,
    (src M).app _ (path α e h) = f.app n ⟨(C.map α x,e),h⟩
  finish : ∀ ⦃n⦄ (α : m ⟶ n) (e : E.obj n) h,
    (tgt M).app _ (path α e h) = g.app n e

variable {p q f g} {m n : SimplexCategoryᵒᵖ}
lemma Datum.eq {a b : Datum p q f g m} (h : a.x = b.x)
    (e : ∀ ⦃n⦄ (α : m ⟶ n) (v : E.obj n) i j, a.path α v i = b.path α v j) : a = b := by
  cases a; cases b; dsimp only at h; subst_vars
  congr 1
  funext n α v i
  exact e α v i i

lemma Datum.path_eq (a : Datum p q f g m) {α β : m ⟶ n} (w : α = β) (e : E.obj n)
    (i : p.app _ (C.map α a.x) = q.app _ e) (j : p.app _ (C.map β a.x) = q.app _ e) :
    a.path α e i = a.path β e j := by subst β; rfl

def Datum.reindex (a : Datum p q f g m) (α : m ⟶ n) : Datum p q f g n where
  x := C.map α a.x
  path _ β v i := a.path (α ≫ β) v (by rw [Functor.map_comp]; exact i)
  natural := by
    intro k l β γ v i j
    dsimp only
    apply a.natural
  start := by
    intro k β v i
    rw [a.start]
    congr 1
    apply Subtype.ext; apply Prod.ext
    · exact ConcreteCategory.congr_hom (C.map_comp α β) a.x
    · rfl
  finish := by intros; apply a.finish

variable (p q f g) in
def solutions : SSet.{u} where
  obj := Datum p q f g
  map {_ _} α := ↾fun x => x.reindex α
  map_id := by
    intro m; apply ConcreteCategory.hom_ext; intro a
    apply Datum.eq
    · exact ConcreteCategory.congr_hom (C.map_id _) _
    · intro n α v i j
      exact a.path_eq (Category.id_comp α) v _ _
  map_comp := by
    intro m n k α β; apply ConcreteCategory.hom_ext; intro a
    apply Datum.eq
    · exact ConcreteCategory.congr_hom (C.map_comp α β) _
    · intros; rfl

variable (f g) in
def choice : solutions p q f g ⟶ C where
  app _ := ↾fun z => z.x
  naturality := by intros; rfl

variable (f g) in
abbrev project := choice f g ≫ p

def read (a : T ⟶ solutions p q f g) (t : T.obj m) (e : E.obj m)
    (h : (a ≫ project f g).app _ t = q.app _ e) :=
  (a.app _ t).path (𝟙 m) e (by rw [C.map_id]; exact h)

lemma read_map (a : T ⟶ solutions p q f g) (α : m ⟶ n) (t : T.obj m) (e : E.obj m)
    (h : (a ≫ project f g).app _ t = q.app _ e) h' :
    (Arr M).map α (read a t e h) = read a (T.map α t) (E.map α e) h' := by
  unfold read
  have w : (a.app m t).reindex α = a.app n (T.map α t) :=
    (NatTrans.naturality_apply a α t).symm
  have aux (b : Datum p q f g n) (w : (a.app m t).reindex α = b)
      (i : p.app n (C.map (𝟙 n) b.x) = q.app n (E.map α e)) :
      (Arr M).map α ((a.app m t).path (𝟙 m) e (by rw [C.map_id]; exact h)) =
        b.path (𝟙 n) (E.map α e) i := by
    subst b
    exact (a.app m t).natural _ _ _ _ _
  exact aux _ w _

lemma read_at (a : T ⟶ solutions p q f g) (α : m ⟶ n) (t : T.obj m) (e : E.obj n)
    (i : p.app n (C.map α (a.app m t).x) = q.app n e) j :
    (a.app _ t).path α e i = read a (T.map α t) e j := by
  have w : (a.app m t).reindex α = a.app n (T.map α t) :=
    (NatTrans.naturality_apply a α t).symm
  have aux (b : Datum p q f g n) (w : (a.app m t).reindex α = b)
      (k : p.app n (C.map (𝟙 n) b.x) = q.app n e) :
      (a.app _ t).path α e i = b.path (𝟙 n) e k := by
    subst b
    exact (a.app m t).path_eq (Category.comp_id α).symm e _ _
  exact aux _ w _

lemma sol_ext {a b : T ⟶ solutions p q f g} (x : a ≫ choice f g = b ≫ choice f g)
    (h : ∀ ⦃m⦄ (t : T.obj m) (e : E.obj m) i j, read a t e i = read b t e j) : a = b := by
  ext m t
  apply Datum.eq (ConcreteCategory.congr_hom (NatTrans.congr_app x m) t)
  intro n α v i j
  have s (a : T ⟶ solutions p q f g) (k : p.app n (C.map α (a.app m t).x) = q.app n v) :
      (a ≫ project f g).app _ (T.map α t) = q.app _ v := by
    change p.app n ((a ≫ choice f g).app _ (T.map α t)) = _
    rw [NatTrans.naturality_apply]; exact k
  exact (read_at a α t v i (s a i)).trans
    ((h _ _ _ (s b j)).trans (read_at b α t v j (s b j)).symm)

def pair {d : T ⟶ J} (x : T ⟶ C) (hx : x ≫ p = d) (q : E ⟶ J) :
    fiberProduct d q ⟶ fiberProduct p q :=
  pairOver (first d q ≫ x) (second d q)
    (by rw [Category.assoc,hx]; exact (fiberProductSquare d q).w)

def pathsOf {d : T ⟶ J} (a : T ⟶ solutions p q f g) (ha : a ≫ project f g = d) :
    fiberProduct d q ⟶ Arr M where
  app m := ↾fun z => read a z.val.1 z.val.2 (by rw [ha]; exact z.property)
  naturality := by
    intro m n α
    ext z
    exact (read_map a α z.val.1 z.val.2 (by rw [ha]; exact z.property)
      (by rw [ha]; exact ((fiberProduct d q).map α z).property)).symm

lemma paths_start {d : T ⟶ J} (a : T ⟶ solutions p q f g) (ha : a ≫ project f g = d) :
    pathsOf a ha ≫ src _ = pair (a ≫ choice f g) ((Category.assoc ..).trans ha) q ≫ f := by
  ext m z
  have h : p.app _ (C.map (𝟙 m) (a.app _ z.val.1).x) = q.app _ z.val.2 := by
    rw [C.map_id]; exact (show (a ≫ project f g).app _ z.val.1 = _ by rw [ha]; exact z.property)
  refine ((a.app _ z.val.1).start _ _ h).trans ?_
  apply congrArg (f.app _)
  apply Subtype.ext
  exact Prod.ext (ConcreteCategory.congr_hom (C.map_id m) _) rfl

lemma paths_finish {d : T ⟶ J} (a : T ⟶ solutions p q f g) (ha : a ≫ project f g = d) :
    pathsOf a ha ≫ tgt _ = second d q ≫ g := by
  ext m z
  exact (a.app m z.val.1).finish (𝟙 m) z.val.2 (by
    rw [C.map_id]; exact (show (a ≫ project f g).app _ z.val.1 = _ by rw [ha]; exact z.property))

section
variable {d : T ⟶ J} (x : T ⟶ C) (hx : x ≫ p = d) (H : fiberProduct d q ⟶ Arr M)
    (hs : H ≫ src _ = pair x hx q ≫ f) (ht : H ≫ tgt _ = second _ _ ≫ g)

def arg (t : T.obj m) (α : m ⟶ n) (v : E.obj n)
    (i : p.app n (C.map α (x.app m t)) = q.app n v) : (fiberProduct d q).obj n :=
  ⟨(T.map α t,v),by
    change d.app n (T.map α t) = q.app n v
    rw [← hx,NatTrans.comp_app,ConcreteCategory.comp_apply,NatTrans.naturality_apply]
    exact i⟩

set_option maxHeartbeats 600000 in
include hs ht in
def write (t : T.obj m) : Datum p q f g m where
  x := x.app _ t
  path _ α v i := H.app _ (arg x hx t α v i)
  natural := by
    intro n k α β v i j
    rw [← NatTrans.naturality_apply]
    apply congrArg (H.app _)
    apply Subtype.ext
    apply Prod.ext
    · change T.map β (T.map α t) = T.map (α ≫ β) t
      rw [T.map_comp]; rfl
    · rfl
  start := by
    intro n α v i
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hs n) (arg x hx t α v i)).trans ?_
    apply congrArg (f.app _)
    apply Subtype.ext
    apply Prod.ext
    · change x.app _ (T.map α t) = C.map α (x.app _ t)
      rw [NatTrans.naturality_apply]
    · rfl
  finish := by
    intro n α v i
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ht n) (arg x hx t α v i)

include hs ht in
def assemble : T ⟶ solutions p q f g where
  app m := ↾fun t => write x hx H hs ht t
  naturality := by
    intro m n α
    ext t
    apply Datum.eq (NatTrans.naturality_apply x α t)
    intro k β e i j
    apply congrArg (H.app k)
    apply Subtype.ext
    apply Prod.ext
    · change T.map β (T.map α t) = T.map (α ≫ β) t
      rw [T.map_comp]; rfl
    · rfl

include hs ht in
lemma extract (ha : assemble x hx H hs ht ≫ project f g = d) :
    pathsOf (assemble x hx H hs ht) ha = H := by
  ext m t
  apply congrArg (H.app m)
  apply Subtype.ext
  exact Prod.ext (ConcreteCategory.congr_hom (T.map_id _) _) rfl
end

def side (U : T.Subcomplex) (d : T ⟶ J) (q : E ⟶ J) :
    fiberProduct (U.ι ≫ d) q ⟶ fiberProduct d q := pair (p := d) U.ι rfl q

lemma side_anodyne (U : T.Subcomplex) (d : T ⟶ J) (q : E ⟶ J)
    (h : anodyneExtensions (U.preimage (first d q)).ι) : anodyneExtensions (side U d q) := by
  let i : fiberProduct (U.ι ≫ d) q ≅ (U.preimage (first d q) : SSet) :=
    { hom := { app _ := ↾fun z => ⟨(side U d q).app _ z,z.val.1.property⟩
               naturality := by intros; rfl }
      inv := { app _ := ↾fun z => ⟨(⟨z.val.val.1,z.property⟩,z.val.val.2),z.val.property⟩
               naturality := by intros; rfl }
      hom_inv_id := by rfl
      inv_hom_id := by rfl }
  have hi : IsIso i.hom := ⟨i.inv,i.hom_inv_id,i.inv_hom_id⟩
  exact anodyneExtensions.comp_mem i.hom (U.preimage (first d q)).ι (anodyneExtensions.of_isIso i.hom) h

lemma relative [M.KanComplex] (U : T.Subcomplex) (d : T ⟶ J)
    (a : (U : SSet) ⟶ solutions p q f g) (w : a ≫ project f g = U.ι ≫ d)
    (x : T ⟶ C) (hx : x ≫ p = d) (u : U.ι ≫ x = a ≫ choice f g)
    (k : anodyneExtensions (side U d q)) :
    ∃ z : T ⟶ solutions p q f g, U.ι ≫ z = a ∧ z ≫ choice f g = x := by
  have l : side U d q ≫ pair x hx q =
      pair (a ≫ choice f g) ((Category.assoc ..).trans w) q := by
    apply over_ext
    · change first (U.ι ≫ d) q ≫ U.ι ≫ x = first (U.ι ≫ d) q ≫ a ≫ choice f g
      rw [u]
    · rfl
  obtain ⟨H,r,s,t⟩ := pathExtension _ k (pair x hx q ≫ f) (second d q ≫ g) (pathsOf a w)
    (by rw [end_uncurry,← Category.assoc,l]; exact paths_start a w)
    (by rw [end_uncurry]; exact paths_finish a w)
  rw [end_uncurry] at s t
  let z := assemble x hx H s t
  have hz : z ≫ project f g = d := hx
  refine ⟨z,sol_ext u ?_,rfl⟩
  intro m v e i j
  have h : (U.ι ≫ d).app m v = q.app m e := by rw [← w]; exact j
  have eq := (extract x hx H s t hz).trans rfl
  rw [← eq] at r
  exact ConcreteCategory.congr_hom (NatTrans.congr_app r m)
    (show (fiberProduct (U.ι ≫ d) q).obj m from ⟨(v,e),h⟩)
end GeoVolumeTwo.MotYoneda.DensityTransport
namespace GeoVolumeTwo.MotYoneda.DensityTransport
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingPointwise
open MappingUniversal Pointwise Comparison SSet Border
variable {A B C D J K T E : SSet.{u}}
open MotKan
open Subcomplex.unionProd

abbrev one := (Λ[1,1] : (Δ[1] : SSet.{u}).Subcomplex)

lemma corner_eq (U : T.Subcomplex) : corner U = one.unionProd U := by
  ext m z
  refine Iff.trans ?_ (Subcomplex.mem_unionProd_iff one U z).symm
  change z.1 = stdSimplex.const 1 1 m ∨ z.2 ∈ U.obj m ↔ _
  constructor
  · rintro (h|h)
    · right; rw [h]; exact (SSet.const (X := Δ[1]) (hornPoint 1) |>.app m z.1).property
    · exact Or.inl h
  · rintro (h|h)
    · exact Or.inr h
    · exact Or.inl (horn_val 1 ⟨_,h⟩)

lemma one_end (T : SSet.{u}) :
    (one.ι ▷ T) = snd _ _ ≫ MappingCore.atEnd 1 T := by
  ext m z
  · exact horn_val 1 z.1
  · rfl

variable {p : C ⟶ J} {q : E ⟶ J} {M : SSet.{u}} (f : fiberProduct p q ⟶ M) (g : E ⟶ M)

lemma project_right [M.KanComplex] (hp : Right p) (hq : Left q) : Right (project f g) := by
  intro T U a y b k m n
  obtain ⟨x,r,s,t⟩ := hp U (a ≫ act (choice f g)) (y ≫ choice f g) b
    (by rw [tgt,ev,k,Category.assoc]) (by rw [actComp]; exact m) n
  have hx : uncurry x ≫ p = uncurry b := by rw [← uncurry_natural_right]; exact congrArg uncurry t
  have ca : (one.ι ▷ _) ≫ uncurry a = (one : SSet) ◁ U.ι ≫ snd _ _ ≫ y := by
    rw [one_end,Category.assoc,end_uncurry,k]; rfl
  obtain ⟨c,l,h⟩ := combine one U _ _ ca
  have e : (one.unionProd U).ι ≫ uncurry x = c ≫ choice f g := by
    apply (Subcomplex.unionProd.isPushout one U).hom_ext
    · rw [ι₁_ι_assoc,← Category.assoc _ c,l,← uncurry_natural_left,r,act,uncurry_natural_right]
    · rw [ι₂_ι_assoc,← Category.assoc _ c,h,one_end,Category.assoc,end_uncurry,s,Category.assoc]
  have w : c ≫ project f g = (one.unionProd U).ι ≫ uncurry b := by
    rw [project,← Category.assoc,← e,Category.assoc,hx]
  obtain ⟨z,u,v⟩ := relative _ _ c w (uncurry x) hx e (side_anodyne _ _ _
    (by rw [← corner_eq]; exact corner_anodyne hq U _))
  refine ⟨curry z,uncurry_injective ?_,?_,uncurry_injective ?_⟩
  · rw [uncurry_natural_left,uncurry_curry,← ι₁_ι,Category.assoc,u,l]
  · rw [tgt,← end_uncurry,uncurry_curry]
    let j : T ⟶ (one : SSet) ⊗ T := CartesianMonoidalCategory.lift (SSet.const (hornPoint 1)) (𝟙 T)
    change (j ≫ ι₂ one U ≫ (one.unionProd U).ι) ≫ z = _
    rw [Category.assoc,Category.assoc,u,h]; rfl
  · rw [act,uncurry_natural_right,uncurry_curry,project,← Category.assoc,v,hx]

lemma atOfBoundary {x : Vertex J}
    (h : ∀ n (a : (∂Δ[n] : SSet) ⟶ C), a ≫ p = SSet.const x →
      ∃ z : Δ[n] ⟶ C, ∂Δ[n].ι ≫ z = a ∧ z ≫ p = SSet.const x) : At p x := by
  let k := SSet.const (X := 𝟙_ SSet) x
  have ht : Kan.Trivial (second p k) := by
    apply (MotKan.boundary _).mp
    intro n
    refine ⟨fun {a b} sq => ?_⟩
    obtain ⟨d,l,r⟩ := h n (a ≫ first p k)
      (by rw [Category.assoc,(fiberProductSquare p k).w,← Category.assoc,sq.w]
          exact comp_const _ _)
    exact ⟨⟨pairOver d b (r.trans (comp_const b x).symm),over_ext l sq.w.symm,rfl⟩⟩
  intro T U a w
  let z : (U : SSet) ⟶ fiberProduct p k := pairOver a (toUnit _) (w.trans (comp_const _ _).symm)
  have : HasLiftingProperty U.ι (second p k) := ht _ (show Mono U.ι by infer_instance)
  have sq : CommSq z U.ι (second p k) (toUnit T) := ⟨SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
  refine ⟨sq.lift ≫ first p k,by rw [← Category.assoc,sq.fac_left]; rfl,?_⟩
  rw [Category.assoc,(fiberProductSquare p k).w,← Category.assoc,sq.fac_right]
  exact comp_const _ _

structure Chart {X : SSet.{u}} (p : C ⟶ J) (x : Vertex J) (u : X ⟶ C) : Prop where
  over : u ≫ p = SSet.const x
  mono : Mono u
  covers : ∀ ⦃T : SSet.{u}⦄ (a : T ⟶ C), a ≫ p = SSet.const x → ∃ b, b ≫ u = a

variable {x : Vertex J} {u : A ⟶ C} {v : B ⟶ E}

def coordinate (l : Chart p x u) (r : Chart q x v) :
    B ⊗ A ⟶ fiberProduct p q :=
  pairOver (snd _ _ ≫ u) (fst _ _ ≫ v)
    (by rw [Category.assoc,Category.assoc,l.over,r.over,comp_const,comp_const])

def restrictionMap (l : Chart p x u) (r : Chart q x v) : A ⟶ Mapping B M :=
  curry (coordinate l r ≫ f)

def includeChart (r : Chart q x v) (T : SSet.{u}) :
    B ⊗ T ⟶ fiberProduct (SSet.const (X := T) x) q :=
  pairOver (snd _ _) (fst _ _ ≫ v)
    (by rw [Category.assoc,r.over,comp_const,comp_const])

lemma chartSurj (r : Chart q x v) (T : SSet.{u}) : IsIso (includeChart r T) := by
  let d := SSet.const (X := T) x
  obtain ⟨w,e⟩ := r.covers (second d q) (by rw [← (fiberProductSquare d q).w]; exact comp_const _ _)
  have := r.mono
  refine ⟨CartesianMonoidalCategory.lift w (first d q),?_,?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · apply (cancel_mono v).mp
      change (includeChart r T ≫ w) ≫ v = fst _ _ ≫ v
      rw [Category.assoc,e]; rfl
    · rfl
  · exact over_ext rfl e

lemma chart_pair (l : Chart p x u) (r : Chart q x v) (b : T ⟶ A)
    (i : (b ≫ u) ≫ p = SSet.const x) :
    includeChart r T ≫ pair (b ≫ u) i q = B ◁ b ≫ coordinate l r := rfl

lemma sol_ext_paths {a b : T ⟶ solutions p q f g} {d : T ⟶ J}
    (ha : a ≫ project f g = d) (hb : b ≫ project f g = d)
    (hx : a ≫ choice f g = b ≫ choice f g) (he : pathsOf a ha = pathsOf b hb) : a = b := by
  apply sol_ext hx
  intro m t e i j
  exact ConcreteCategory.congr_hom (NatTrans.congr_app he m)
    (show (fiberProduct d q).obj m from ⟨(t,e),by rw [← ha]; exact i⟩)

lemma restrict_chart {a : T ⟶ solutions p q f g}
    (ha : a ≫ project f g = SSet.const x) (r : Chart q x v)
    {R : SSet.{u}} (i : R ⟶ T) (h : (i ≫ a) ≫ project f g = SSet.const x) :
    includeChart r R ≫ pathsOf (i ≫ a) h =
      B ◁ i ≫ includeChart r T ≫ pathsOf a ha := rfl

lemma project_at [A.KanComplex] [M.KanComplex] (l : Chart p x u) (r : Chart q x v)
    (h : Mot.WeakEquivalence (restrictionMap f l r)) : At (project f g) x := by
  apply atOfBoundary
  intro n a ha
  obtain ⟨b,k⟩ := l.covers (a ≫ choice f g) ((Category.assoc ..).trans ha)
  obtain ⟨H,hh⟩ := swapSurj (includeChart r _ ≫ pathsOf a ha)
  have s : H ≫ src _ = b ≫ restrictionMap f l r := by
    apply uncurry_injective
    rw [src,← swapEnd,hh,Category.assoc,paths_start,uncurry_natural_left,restrictionMap,uncurry_curry]
    have e : (b ≫ u) ≫ p = SSet.const x := by rw [k,Category.assoc]; exact ha
    rw [← Category.assoc (includeChart r _),← Category.assoc (B ◁ b),← chart_pair l r b e]
    congr 2
    apply over_ext
    · change first _ _ ≫ a ≫ choice f g = first _ _ ≫ b ≫ u
      rw [k]
    · rfl
  let y : Δ[n] ⟶ Mapping B M := curry (fst _ _ ≫ v ≫ g)
  have t : H ≫ tgt _ = ∂Δ[n].ι ≫ y := by
    apply uncurry_injective
    rw [tgt,← swapEnd,hh,Category.assoc,paths_finish,uncurry_natural_left]
    unfold y
    rw [uncurry_curry]; rfl
  have := MotMappingCore.exponentials.1 B M
  obtain ⟨d,L,m,d₀,d₁,kL⟩ := (MotKan.homotopyTest _).mpr h n b y
    ((β_ _ _).hom ≫ uncurry H) ((end_uncurry H 0).trans s) ((end_uncurry H 1).trans t)
  let Z := curry ((β_ _ _).hom ≫ L)
  have z₀ : Z ≫ src _ = d ≫ restrictionMap f l r := by
    rw [src,← end_uncurry]; unfold Z; rw [uncurry_curry]; exact d₀
  have z₁ : Z ≫ tgt _ = y := by
    rw [tgt,← end_uncurry]; unfold Z; rw [uncurry_curry]; exact d₁
  have kz : ∂Δ[n].ι ≫ Z = H := by
    apply uncurry_injective
    rw [uncurry_natural_left]; unfold Z; rw [uncurry_curry]
    change (β_ _ _).hom ≫ (∂Δ[n].ι ▷ _) ≫ L = _
    rw [kL]; rfl
  have i : (d ≫ u) ≫ p = SSet.const x := by rw [Category.assoc,l.over,comp_const]
  have := chartSurj r Δ[n]
  let W := inv (includeChart r Δ[n]) ≫ swap Z
  have ws : W ≫ src _ = pair (d ≫ u) i q ≫ f := by
    apply (cancel_epi (includeChart r Δ[n])).mp
    unfold W
    rw [← Category.assoc,IsIso.hom_inv_id_assoc,src,swapEnd,z₀,uncurry_natural_left,
      restrictionMap,uncurry_curry,← Category.assoc _ (pair _ _ _),chart_pair,Category.assoc]
  have wt : W ≫ tgt _ = second _ _ ≫ g := by
    apply (cancel_epi (includeChart r Δ[n])).mp
    unfold W
    rw [← Category.assoc,IsIso.hom_inv_id_assoc,tgt,swapEnd,z₁]
    unfold y
    rw [uncurry_curry]; rfl
  let z := assemble (d ≫ u) i W ws wt
  have hz : z ≫ project f g = SSet.const x := i
  have hz' : (∂Δ[n].ι ≫ z) ≫ project f g = SSet.const x := by
    rw [Category.assoc,hz,comp_const]
  refine ⟨z,sol_ext_paths f g hz' ha ?_ ?_,hz⟩
  · change (∂Δ[n].ι ≫ d) ≫ u = _
    rw [m,k]
  · have := chartSurj r (∂Δ[n] : SSet)
    apply (cancel_epi (includeChart r _)).mp
    rw [restrict_chart f g hz r _ hz',extract _ _ W ws wt hz,show includeChart r Δ[n] ≫ W = swap Z by unfold W; rw [IsIso.hom_inv_id_assoc],
      ← swapLeft,kz,hh]
end GeoVolumeTwo.MotYoneda.DensityTransport
namespace GeoVolumeTwo.MotYoneda.DensityTransport
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingPointwise
open MappingUniversal Pointwise Comparison SSet Border
variable {A B C D J K T E : SSet.{u}}
variable {p : C ⟶ J} {q : E ⟶ J} {M : SSet.{u}} (f : fiberProduct p q ⟶ M)

/-- Evaluation over a family of sections. -/
def evaluate (a : J ⊗ T ⟶ C) (h : a ≫ p = fst _ _) : E ⊗ T ⟶ M :=
  pairOver ((q ▷ T) ≫ a) (fst _ _) (by rw [Category.assoc,h]; rfl) ≫ f

def Fiberwise : Prop :=
  ∀ x : Vertex J, ∃ (A B : SSet.{u}) (_ : A.KanComplex)
    (u : A ⟶ C) (v : B ⟶ E) (l : Chart p x u) (r : Chart q x v),
    Mot.WeakEquivalence (restrictionMap f l r)

lemma solve [M.KanComplex] (hp : Right p) (hq : Left q) (h : Fiberwise f)
    (g : E ⟶ M) : Kan.Trivial (project f g) := by
  apply trivial (project_right f g hp hq)
  intro x
  obtain ⟨A,B,i,u,v,l,r,w⟩ := h x
  exact project_at f g l r w

lemma rightParam (hp : Right p) (K : SSet.{u}) : Right (p ▷ K) := by
  intro T U a y b u v w
  obtain ⟨z,l,r,s⟩ := hp U (a ≫ act (fst C K)) (y ≫ fst _ _) (b ≫ act (fst J K))
    (by rw [tgt,ev,u,Category.assoc])
    (by rw [← Category.assoc U.ι b,← v,actComp,actComp]; rfl)
    (by rw [tgt,ev,← w]; rfl)
  let e := CartesianMonoidalCategory.lift (uncurry z) (uncurry b ≫ snd _ _)
  refine ⟨curry e,uncurry_injective ?_,?_,uncurry_injective ?_⟩
  · rw [uncurry_natural_left,uncurry_curry]
    apply CartesianMonoidalCategory.hom_ext
    · change (Δ[1] ◁ U.ι) ≫ uncurry z = _
      rw [← uncurry_natural_left,l,act,uncurry_natural_right]
    · change ((Δ[1] ◁ U.ι) ≫ uncurry b) ≫ snd _ _ = _
      rw [← uncurry_natural_left,← v,act,uncurry_natural_right]; rfl
  · rw [tgt,← end_uncurry,uncurry_curry]
    apply CartesianMonoidalCategory.hom_ext
    · exact (end_uncurry z 1).trans r
    · change (MappingCore.atEnd 1 T ≫ uncurry b) ≫ snd _ _ = _
      rw [end_uncurry,← w]; rfl
  · rw [act,uncurry_natural_right,uncurry_curry]
    apply CartesianMonoidalCategory.hom_ext
    · change uncurry z ≫ p = _
      rw [← uncurry_natural_right,s,act,uncurry_natural_right]
    · rfl

lemma leftParam (hq : Left q) (K : SSet.{u}) : Left (q ▷ K) := by
  intro T a b w
  obtain ⟨z,r,s⟩ := hq (a ≫ fst _ _) (b ≫ act (fst J K)) (by rw [src,ev,← w]; rfl)
  let e := CartesianMonoidalCategory.lift (uncurry z) (uncurry b ≫ snd _ _)
  refine ⟨curry e,?_,uncurry_injective ?_⟩
  · rw [src,← end_uncurry,uncurry_curry]
    apply CartesianMonoidalCategory.hom_ext
    · exact (end_uncurry z 0).trans r
    · change (MappingCore.atEnd 0 T ≫ uncurry b) ≫ snd _ _ = _
      rw [end_uncurry,← w]; rfl
  · rw [act,uncurry_natural_right,uncurry_curry]
    apply CartesianMonoidalCategory.hom_ext
    · change uncurry z ≫ q = _
      rw [← uncurry_natural_right,s,act,uncurry_natural_right]
    · rfl

def pin (a : A ⟶ C) (t : Vertex T) : A ⟶ C ⊗ T :=
  CartesianMonoidalCategory.lift a (SSet.const t)

lemma chartParam {x : Vertex J} {a : A ⟶ C} (l : Chart p x a) (t : Vertex T) :
    Chart (p ▷ T) (x,t) (pin a t) := by
  have := l.mono
  refine ⟨?_,mono_of_mono_fac (show pin a t ≫ fst C T = a from rfl),?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · exact l.over
    · rfl
  · intro K b h
    obtain ⟨u,k⟩ := l.covers (b ≫ fst C T) (congrArg (· ≫ fst J T) h)
    refine ⟨u,CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · exact k
    · change u ≫ SSet.const t = _
      rw [comp_const]
      exact congrArg (· ≫ snd J T) h.symm

def withParam (T : SSet.{u}) : fiberProduct (p ▷ T) (q ▷ T) ⟶ M :=
  pairOver (first _ _ ≫ fst C T) (second _ _ ≫ fst E T)
    (congrArg (· ≫ fst J T) (fiberProductSquare (p ▷ T) (q ▷ T)).w) ≫ f

lemma fiberwiseParam (h : Fiberwise f) (T : SSet.{u}) : Fiberwise (withParam f T) := by
  rintro ⟨x,t⟩
  obtain ⟨A,B,i,u,v,l,r,w⟩ := h x
  exact ⟨A,B,i,_,_,chartParam l t,chartParam r t,w⟩

variable (q) in
def graph (i : A ⟶ T) : E ⊗ A ⟶ fiberProduct (J ◁ i) (q ▷ T) :=
  pairOver (q ▷ A) (E ◁ i) rfl

variable (q) in
def ungraph (i : A ⟶ T) : fiberProduct (J ◁ i) (q ▷ T) ⟶ E ⊗ A :=
  CartesianMonoidalCategory.lift (second _ _ ≫ fst _ _) (first _ _ ≫ snd _ _)

lemma graph_iso (i : A ⟶ T) : IsIso (graph q i) := by
  refine ⟨ungraph q i,rfl,?_⟩
  have h := (fiberProductSquare (J ◁ i) (q ▷ T)).w
  apply over_ext
  · apply CartesianMonoidalCategory.hom_ext
    · exact congrArg (· ≫ fst J T) h.symm
    · rfl
  · apply CartesianMonoidalCategory.hom_ext
    · rfl
    · exact congrArg (· ≫ snd J T) h

lemma extend [M.KanComplex] (hp : Right p) (hq : Left q) (h : Fiberwise f)
    (i : A ⟶ T) [Mono (J ◁ i)] (a : J ⊗ A ⟶ C) (ha : a ≫ p = fst _ _)
    (b : E ⊗ T ⟶ M) (H : E ⊗ A ⟶ Arr M)
    (s : H ≫ src _ = evaluate f a ha) (t : H ≫ tgt _ = E ◁ i ≫ b) :
    ∃ (d : J ⊗ T ⟶ C) (hd : d ≫ p = fst _ _) (L : E ⊗ T ⟶ Arr M),
      J ◁ i ≫ d = a ∧ L ≫ src _ = evaluate f d hd ∧ L ≫ tgt _ = b ∧ E ◁ i ≫ L = H := by
  let P := p ▷ T
  let Q := q ▷ T
  let F := withParam f T
  let x := CartesianMonoidalCategory.lift a (snd J A ≫ i)
  have k : x ≫ P = J ◁ i := CartesianMonoidalCategory.hom_ext _ _ ha rfl
  let W := ungraph q i ≫ H
  have := graph_iso (q := q) i
  have l : W ≫ src _ = pair x k Q ≫ F := by
    apply (cancel_epi (graph q i)).mp
    change H ≫ src _ = _
    exact s
  have r : W ≫ tgt _ = second (J ◁ i) Q ≫ b := by
    apply (cancel_epi (graph q i)).mp
    exact t
  let z := assemble x k W l r
  have e : z ≫ project F b = J ◁ i := k
  have ht := solve F (rightParam hp T) (leftParam hq T) (fiberwiseParam f h T) b
  have : HasLiftingProperty (J ◁ i) (project F b) :=
    ht _ (show Mono (J ◁ i) by infer_instance)
  have sq : CommSq z (J ◁ i) (project F b) (𝟙 _) := ⟨e.trans (Category.comp_id _).symm⟩
  let y := sq.lift
  let d := y ≫ choice F b ≫ fst C T
  have hd : d ≫ p = fst _ _ := congrArg (· ≫ fst J T) sq.fac_right
  let G : E ⊗ T ⟶ fiberProduct (𝟙 (J ⊗ T)) Q := pairOver Q (𝟙 _) rfl
  let L := G ≫ pathsOf y sq.fac_right
  refine ⟨d,hd,L,?_,?_,?_,?_⟩
  · unfold d y
    rw [← Category.assoc,sq.fac_left]; rfl
  · unfold L; rw [Category.assoc,paths_start]; rfl
  · unfold L; rw [Category.assoc,paths_finish]; rfl
  · have eq : graph q i ≫ pathsOf z e = H := by
      rw [extract _ _ W l r e]; rfl
    have e' : (J ◁ i ≫ y) ≫ project F b = J ◁ i := by unfold y; rw [sq.fac_left]; exact e
    change graph q i ≫ pathsOf (J ◁ i ≫ y) e' = H
    have zz : J ◁ i ≫ y = z := sq.fac_left
    exact (congrArg (graph q i ≫ ·)
      (show pathsOf (J ◁ i ≫ y) e' = pathsOf z e by
        generalize J ◁ i ≫ y = Z at zz e' ⊢
        subst Z; rfl)).trans eq

structure Sections {N : SSet.{u}} (p : C ⟶ J) (s : J ⊗ N ⟶ C) : Prop where
  over : s ≫ p = fst _ _
  unique : ∀ ⦃T : SSet.{u}⦄ (a b : T ⟶ N), J ◁ a ≫ s = J ◁ b ≫ s → a = b
  all : ∀ ⦃T : SSet.{u}⦄ (a : J ⊗ T ⟶ C), a ≫ p = fst _ _ → ∃ b, J ◁ b ≫ s = a

lemma evaluate_pre {N : SSet.{u}} (s : J ⊗ N ⟶ C) (w : s ≫ p = fst _ _)
    (a : T ⟶ N) (k : (J ◁ a ≫ s) ≫ p = fst _ _) :
    evaluate f (J ◁ a ≫ s) k = E ◁ a ≫ evaluate f s w := rfl

/-- Fiberwise equivalences induce an equivalence on spaces of sections
when the first projection transports backwards and the second forwards. -/
theorem sections_equivalence {N : SSet.{u}} [M.KanComplex] [N.KanComplex]
    (hp : Right p) (hq : Left q) (h : Fiberwise f)
    (s : J ⊗ N ⟶ C) (hs : Sections p s) :
    Mot.WeakEquivalence (curry (evaluate f s hs.over)) := by
  have := MotMappingCore.exponentials.1 E M
  apply (MotKan.homotopyTest _).mp
  intro n a b H l r
  let i := (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
  have : Mono (J ◁ i) := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro x y e
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    exact Prod.ext h₁ (Subtype.ext h₂)
  let U := curry ((β_ _ _).hom ≫ H)
  have u : U ≫ src _ = a ≫ curry (evaluate f s hs.over) := by
    rw [src,← end_uncurry]; unfold U; rw [uncurry_curry]; exact l
  have v : U ≫ tgt _ = i ≫ b := by
    rw [tgt,← end_uncurry]; unfold U; rw [uncurry_curry]; exact r
  have m : (J ◁ a ≫ s) ≫ p = fst _ _ := by rw [Category.assoc,hs.over]; rfl
  obtain ⟨d,k,L,e,d₀,d₁,eq⟩ := extend f hp hq h i _ m (uncurry b) (swap U)
    (by rw [src,swapEnd,u,uncurry_natural_left,uncurry_curry,evaluate_pre f s hs.over])
    (by rw [tgt,swapEnd,v,uncurry_natural_left])
  obtain ⟨z,rfl⟩ := hs.all d k
  obtain ⟨W,rfl⟩ := swapSurj L
  rw [src,swapEnd,evaluate_pre f s hs.over] at d₀
  rw [tgt,swapEnd] at d₁
  have j := swapInj ((swapLeft W i).trans eq)
  refine ⟨z,(β_ _ _).hom ≫ uncurry W,hs.unique _ _ e,?_,?_,?_⟩
  · change MappingCore.atEnd 0 _ ≫ uncurry W = _
    rw [end_uncurry]
    apply uncurry_injective
    rw [d₀,uncurry_natural_left,uncurry_curry]
  · exact (end_uncurry W 1).trans (uncurry_injective d₁)
  · have w := congrArg uncurry j
    unfold U at w
    rw [uncurry_natural_left,uncurry_curry] at w
    change (β_ _ _).hom ≫ Δ[1] ◁ i ≫ uncurry W = _
    rw [w]; rfl

end GeoVolumeTwo.MotYoneda.DensityTransport
namespace GeoVolumeTwo.MotYoneda.Points
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingPointwise
open MappingUniversal Pointwise Comparison SSet
open GeoVolumeTwo.MotMappingEnriched GeoVolumeTwo.MotMappingExistence.Crossing
open GeoVolumeTwo.MotMappingColimits GeoVolumeTwo.MotMappingCopowers
variable {T K C : SSet.{u}}

/-- Exchange the diagram variable with the triangle variable. -/
def flipTri (h : T ⟶ Tri (Mapping K C)) : K ⊗ T ⟶ Tri C :=
  curry (Family.inter _ _ _ ≫ uncurry (uncurry h))

lemma flipTri_face (h : T ⟶ Tri (Mapping K C)) (i : Fin 3) :
    flipTri h ≫ edgeRestriction _ i = Border.swap (h ≫ edgeRestriction _ i) := by
  apply uncurry_injective
  rw [edgeRestriction,uncurry_pre_app,flipTri,uncurry_curry,Border.swap,uncurry_curry,
    edgeRestriction,uncurry_pre_app,uncurry_natural_left]
  rfl

lemma swap_diag (e : T ⟶ Arr C) :
    Border.swap (e ≫ act (diagonal K C)) = snd _ _ ≫ e := by
  apply uncurry_injective
  rw [Border.swap,uncurry_curry,act,uncurry_natural_right,diagonal,uncurry_natural_left,
    uncurry_curry,uncurry_natural_left]
  rfl

variable {P R : SSet.{u+1}} {X Y Z : Space.{u}}
def unitPoint (X Y : Space.{u}) : up Y.val ⟶ lifted X Y :=
  transpose (X := X) (Y := Y) (fst _ _)

lemma unit_eval (X Y : Space.{u}) : evaluate (unitPoint X Y) = fst _ _ :=
  evaluate_transpose _

lemma unit_iso (h : X.val = 𝟙_ SSet) (Y : Space.{u}) : IsIso (unitPoint X Y) := by
  let a : up X.val ⟶ 𝟙_ SSet := toUnit _
  have ha : IsIso a := by
    have e : IsIso (toUnit (up X.val)) := by
      rw [h]
      exact ⟨SSet.const (ULift.up PUnit.unit),by rfl,by rfl⟩
    exact e
  let j : lifted X Y ⟶ lifted X Y ⊗ up X.val := (ρ_ _).inv ≫ _ ◁ inv a
  have s : j ≫ fst _ _ = 𝟙 _ := rfl
  have : IsIso (fst (lifted X Y) (up X.val)) :=
    inferInstanceAs (IsIso ((lifted X Y ◁ a) ≫ (ρ_ _).hom))
  refine ⟨j ≫ evaluateFamily X Y,?_,?_⟩
  · have e : unitPoint X Y ≫ j = CartesianMonoidalCategory.lift (𝟙 _) (toUnit _ ≫ inv a) ≫
        (unitPoint X Y ▷ _) := rfl
    rw [← Category.assoc,e,Category.assoc]
    change _ ≫ evaluate (unitPoint X Y) = _
    rw [unit_eval]; rfl
  · apply evaluate_inj
    rw [evaluate,comp_whiskerRight,Category.assoc]
    change _ ≫ evaluate (unitPoint X Y) = _
    rw [unit_eval]
    change fst _ _ ≫ j ≫ evaluateFamily X Y = evaluateFamily X Y
    have w : fst _ _ ≫ j = 𝟙 _ := by
      apply (cancel_mono (fst (lifted X Y) (up X.val))).mp
      rw [Category.assoc,s,Category.comp_id,Category.id_comp]
    rw [← Category.assoc,w,Category.id_comp]

def actionMap (Y Z : Space.{u}) : up Y.val ⊗ lifted Y Z ⟶ up Z.val :=
  (β_ _ _).hom ≫ evaluateFamily Y Z

lemma actionIso (Y Z : Space.{u}) : IsIso (curry (actionMap Y Z)) := by
  let r : Mapping (up Y.val) (up Z.val) ⟶ lifted Y Z :=
    transpose (X := Y) (Y := Z) ((β_ _ _).hom ≫ uncurry (𝟙 _))
  have e : evaluate r = (β_ _ _).hom ≫ uncurry (𝟙 _) := evaluate_transpose _
  refine ⟨r,?_,?_⟩
  · apply evaluate_inj
    rw [evaluate,comp_whiskerRight,Category.assoc]
    change _ ≫ evaluate r = _
    rw [e]
    change (β_ _ _).hom ≫ up Y.val ◁ curry (actionMap Y Z) ≫ uncurry (𝟙 _) = _
    rw [← uncurry_natural_left,Category.comp_id,uncurry_curry]
    unfold actionMap
    change (β_ _ _).hom ≫ (β_ _ _).hom ≫ evaluateFamily Y Z = _
    simp [evaluate]
  · apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry]
    change (β_ _ _).hom ≫ evaluate r = _
    rw [e]; simp

def universal (X Y : Space.{u}) := grid X Y (fst (up Y.val) (up X.val))

lemma grid_action (X Y Z : Space.{u}) :
    Border.swap (comparison (universal X Y) Z ≫ forgetEndpoints _ _) =
      actionMap Y Z ≫ unitPoint X Z ≫ reverse (vertex X) (vertex Z) ≫ forgetEndpoints _ _ := by
  apply uncurry_injective
  let D := postcompose (universal X Y) Z
  let P := up Y.val ⊗ lifted Y Z
  let p := actionMap Y Z ≫ unitPoint X Z
  let L := postcompose (identBridge Coend.pt X) Z
  change uncurry (curry (MotMappingCore.swap _ _ ≫ uncurry (uncurry
    (curry (curry (encode D).val))))) = uncurry (p ≫ curry (GeoVolumeTwo.MotMappingEnriched.prism X Z))
  rw [uncurry_curry,uncurry_curry,uncurry_curry,uncurry_natural_left,uncurry_curry]
  ext n z
  let w : At Coend.pt P n.unop := (PUnit.unit,z.1,z.2)
  let v : At (up Y.val) (lifted Y Z) n.unop := (z.2.1,z.1,z.2.2)
  refine Eq.trans (b := cell (L.change p) w) ?_ ?_
  swap
  · change (encode (L.change p)).val.app _ w = _
    rw [encode_change]
    exact post_ident Z (X := X) (baseChange p w)
  · unfold L
    rw [postChange]
    have ep : evaluate p = fst _ _ ≫ actionMap Y Z := by
      change ((actionMap Y Z ≫ unitPoint X Z) ▷ _) ≫ evaluateFamily _ _ = _
      rw [comp_whiskerRight,Category.assoc]
      change _ ≫ evaluate (unitPoint X Z) = _
      rw [unit_eval]; rfl
    rw [ep]
    apply LongHom.row_ext
    · rfl
    intro a b m s h
    rfl

abbrev point (X Y : Space.{u}) :=
  unitPoint X Y ≫ reverse (vertex X) (vertex Y)

lemma grid_first (X Y Z : Space.{u}) :
    Border.swap (toUnit (lifted Y Z) ≫ GeoVolumeTwo.MotMappingExistence.Crossing.leg (universal X Y)) =
      fst _ _ ≫ point X Y ≫ forgetEndpoints _ _ := by
  have h := grid_flat (unitPoint X Y)
  rw [unit_eval] at h
  unfold point
  rw [← h]
  rw [Border.swapLeft]
  rfl

def pointTriangle (X Y Z : Space.{u}) := flipTri (triangle (universal X Y) Z)

lemma pointTriangle_edges (X Y Z : Space.{u}) :
    pointTriangle X Y Z ≫ edgeRestriction _ 2 = fst _ _ ≫ point X Y ≫ forgetEndpoints _ _ ∧
    pointTriangle X Y Z ≫ edgeRestriction _ 0 = snd _ _ ≫ reverse (vertex Y) (vertex Z) ≫ forgetEndpoints _ _ ∧
    pointTriangle X Y Z ≫ edgeRestriction _ 1 = actionMap Y Z ≫ point X Z ≫ forgetEndpoints _ _ := by
  unfold pointTriangle
  refine ⟨?_,?_,?_⟩
  · rw [flipTri_face,triangle_bottom]; exact grid_first X Y Z
  · rw [flipTri_face,triangle_right,← Category.assoc (reverse _ _)]
    exact swap_diag (reverse (vertex Y) (vertex Z) ≫ forgetEndpoints _ _)
  · rw [flipTri_face,triangle_diag]; exact grid_action X Y Z

open GeoVolumeTwo.MotKan
section
variable {A B D : SSet.{u}}
lemma weakComp [A.KanComplex] [B.KanComplex] [D.KanComplex] {f : A ⟶ B} {g : B ⟶ D}
    (h : Mot.WeakEquivalence f) (k : Mot.WeakEquivalence g) :
    Mot.WeakEquivalence (f ≫ g) :=
  (weakIso _).mpr (((weakIso _).mp h).comp ((weakIso _).mp k))

lemma weakMove [A.KanComplex] [B.KanComplex] {f g : A ⟶ B} (h : Rel f g)
    (k : Mot.WeakEquivalence f) : Mot.WeakEquivalence g :=
  (weakIso _).mpr ((moveIso h).mp ((weakIso _).mp k))

lemma weakCancel [A.KanComplex] [B.KanComplex] [D.KanComplex] {f : A ⟶ B} {g : B ⟶ D}
    (h : Mot.WeakEquivalence g) (k : Mot.WeakEquivalence (f ≫ g)) :
    Mot.WeakEquivalence f := by
  obtain ⟨r,s,t⟩ := inverse g h
  have hr := isoOfInverse r g (.symm _ _ (.rel _ _ s)) (.symm _ _ (.rel _ _ t))
  have w := weakComp k hr
  rw [Category.assoc] at w
  exact weakMove (.symm _ _ (by simpa using preRel f (.rel _ _ t))) w

lemma weakPreCancel [A.KanComplex] [B.KanComplex] [D.KanComplex] {f : A ⟶ B} {g : B ⟶ D}
    (h : Mot.WeakEquivalence f) (k : Mot.WeakEquivalence (f ≫ g)) :
    Mot.WeakEquivalence g := by
  obtain ⟨r,s,t⟩ := inverse f h
  have hr := isoOfInverse r f (.symm _ _ (.rel _ _ s)) (.symm _ _ (.rel _ _ t))
  have w := weakComp hr k
  rw [← Category.assoc] at w
  exact weakMove (.symm _ _ (by simpa using post (.rel _ _ s) g)) w

lemma stepCurry {f g : A ⊗ B ⟶ D} (h : Step f g) : Step (curry f) (curry g) := by
  obtain ⟨H,rfl,rfl⟩ := h
  refine ⟨curry ((α_ _ _ _).inv ≫ H),?_,?_⟩ <;>
    apply uncurry_injective <;>
    rw [uncurry_natural_left,uncurry_curry,uncurry_curry] <;> rfl

lemma relCurry {f g : A ⊗ B ⟶ D} (h : Rel f g) : Rel (curry f) (curry g) :=
  relMap _ (fun _ _ e => stepCurry e) h

lemma mapStep {f g : A ⟶ B} (h : Step f g) (D : SSet.{u}) :
    Step ((ihom D).map f) ((ihom D).map g) := by
  obtain ⟨H,rfl,rfl⟩ := h
  refine ⟨curry ((α_ _ _ _).inv ≫ (uncurry (𝟙 (Mapping D A)) ▷ _) ≫ H),?_,?_⟩ <;>
    apply uncurry_injective <;> rw [uncurry_natural_left,uncurry_curry] <;>
    conv_rhs => rw [← Category.id_comp ((ihom D).map _),uncurry_natural_right]
  all_goals rfl

lemma mapWeak [A.KanComplex] [B.KanComplex] {f : A ⟶ B}
    (h : Mot.WeakEquivalence f) (D : SSet.{u}) :
    Mot.WeakEquivalence ((ihom D).map f) := by
  have := exponentials.1 D A
  have := exponentials.1 D B
  obtain ⟨r,s,t⟩ := inverse f h
  apply isoOfInverse _ ((ihom D).map r)
  · rw [← Functor.map_comp,← (ihom D).map_id]
    exact .symm _ _ (.rel _ _ (mapStep t D))
  · rw [← Functor.map_comp,← (ihom D).map_id]
    exact .symm _ _ (.rel _ _ (mapStep s D))

lemma preStep {f g : A ⟶ B} (h : Step f g) (D : SSet.{u}) :
    Step ((pre f).app D) ((pre g).app D) := by
  obtain ⟨H,rfl,rfl⟩ := h
  refine ⟨curry (A ◁ (β_ _ _).hom ≫
    (α_ _ _ _).inv ≫ (H ▷ _) ≫ uncurry (𝟙 (Mapping B D))),?_,?_⟩ <;>
    apply uncurry_injective <;> rw [uncurry_natural_left,uncurry_curry] <;>
    conv_rhs => rw [← Category.id_comp ((pre _).app D),uncurry_pre_app]
  all_goals rfl

lemma preInverse [D.KanComplex] {f : A ⟶ B} {r : B ⟶ A}
    (s : Step (𝟙 B) (r ≫ f)) (t : Step (𝟙 A) (f ≫ r)) :
    Mot.WeakEquivalence ((pre f).app D) := by
  have := exponentials.1 A D
  have := exponentials.1 B D
  have l := preStep s D
  have k := preStep t D
  simp only [pre_id,pre_map,NatTrans.comp_app,NatTrans.id_app] at l k
  exact isoOfInverse _ ((pre r).app D) (.symm _ _ (.rel _ _ l)) (.symm _ _ (.rel _ _ k))

lemma preWeak [A.KanComplex] [B.KanComplex] [D.KanComplex] {f : A ⟶ B}
    (h : Mot.WeakEquivalence f) : Mot.WeakEquivalence ((pre f).app D) := by
  obtain ⟨r,s,t⟩ := inverse f h
  exact preInverse s t

lemma isoWeak [A.KanComplex] [B.KanComplex] (f : A ⟶ B) [IsIso f] : Mot.WeakEquivalence f :=
  (weakIso _).mpr (anodyneIso _ (anodyneExtensions.of_isIso _))
end

lemma pointWeak (h : X.val = 𝟙_ SSet) (Y : Space.{u}) : Mot.WeakEquivalence (point X Y) := by
  have : Y.val.KanComplex := Y.property
  have := liftKan Y.val
  have := liftedKan X Y
  have := kan (vertex X) (vertex Y)
  have := unit_iso h Y
  exact weakComp (isoWeak (unitPoint X Y)) (reverseWeak X Y)

/-- The action of a map of spaces on a family of points, expressed by
composition triangles in the coherent nerve. -/
def Test (x y z : Vertex Spaces.{u}) : Prop :=
  ∀ {B : SSet.{u+1}} [B.KanComplex] (w : B ⟶ mappingSpace x y), Mot.WeakEquivalence w →
    ∀ (d : B ⊗ mappingSpace y z ⟶ mappingSpace x z)
      (t : B ⊗ mappingSpace y z ⟶ Tri Spaces.{u}),
      t ≫ edgeRestriction _ 2 = fst _ _ ≫ w ≫ forgetEndpoints _ _ →
      t ≫ edgeRestriction _ 0 = snd _ _ ≫ forgetEndpoints _ _ →
      t ≫ edgeRestriction _ 1 = d ≫ forgetEndpoints _ _ →
      Mot.WeakEquivalence (curry d)

lemma pointTest (h : X.val = 𝟙_ SSet) (Y Z : Space.{u}) :
    Test (vertex X) (vertex Y) (vertex Z) := by
  intro B hb w hw d t l r m
  have : Y.val.KanComplex := Y.property
  have := liftKan Y.val
  have := liftedKan Y Z
  have := kan (vertex X) (vertex Y)
  have := kan (vertex Y) (vertex Z)
  have := kan (vertex X) (vertex Z)
  have := exponentials.1 B (mappingSpace (vertex X) (vertex Z))
  have := exponentials.1 (up Y.val) (mappingSpace (vertex X) (vertex Z))
  have : Z.val.KanComplex := Z.property
  have := liftKan Z.val
  have := exponentials.1 (up Y.val) (up Z.val)
  have := spaces.{u}.1
  obtain ⟨a,L,l₀,l₁⟩ := onto _ hw (point X Y)
  have ha := weakCancel hw (weakMove (.rel _ _ ⟨L,l₀,l₁⟩) (pointWeak h Y))
  let F : up Y.val ⊗ lifted Y Z ⟶ B ⊗ mappingSpace (vertex Y) (vertex Z) := a ⊗ₘ reverse (vertex Y) (vertex Z)
  let b := actionMap Y Z ≫ point X Z
  have e := pointTriangle_edges X Y Z
  let W := (fst (up Y.val) (lifted Y Z) ▷ Δ[1]) ≫ L
  have i₀ : ι₀ ≫ W = fst _ _ ≫ point X Y := by unfold W; rw [ι₀_comp_assoc,l₀]
  have i₁ : ι₁ ≫ W = fst _ _ ≫ a ≫ w := by unfold W; rw [ι₁_comp_assoc,l₁]
  have rel : Rel b (F ≫ d) := by
    refine compareTriangles (pointTriangle X Y Z) (F ≫ t) e.2.2
      (by erw [Category.assoc,m,Category.assoc]) ?_ (W ≫ forgetEndpoints _ _) ?_ ?_
      (MappingUniversal.mem W).1 ?_
    · erw [e.2.1,Category.assoc F,r]; rfl
    · erw [← Category.assoc,i₀,e.1,Category.assoc]
    · erw [← Category.assoc,i₁,Category.assoc F,l]; rfl
    · have aux := (MappingUniversal.mem (reverse (vertex Y) (vertex Z))).1
      rw [(MappingUniversal.mem W).2,← Category.assoc (pointTriangle X Y Z),e.2.1]
      erw [Category.assoc,Category.assoc,aux,comp_const]
  have := actionIso Y Z
  have wb : Mot.WeakEquivalence (curry b) := by
    unfold b
    rw [curry_natural_right]
    exact weakComp (isoWeak _) (mapWeak (pointWeak h Z) _)
  have wf := weakMove (relCurry rel) wb
  have eq : curry (F ≫ d) = reverse (vertex Y) (vertex Z) ≫ curry d ≫
      (pre a).app (mappingSpace (vertex X) (vertex Z)) := by
    apply uncurry_injective
    erw [uncurry_curry]
  erw [eq] at wf
  have := liftedKan ((vertex Y).ob 0) ((vertex Z).ob 0)
  exact weakCancel (preWeak ha) (weakPreCancel (reverseWeak Y Z) wf)

theorem test (x y z : Vertex Spaces.{u}) (h : Diagram.objectSpace x = 𝟙_ SSet) :
    Test x y z := by
  rw [vertex_eq x,vertex_eq y,vertex_eq z]
  exact pointTest (X := x.ob 0) h (y.ob 0) (z.ob 0)
end GeoVolumeTwo.MotYoneda.Points
namespace GeoVolumeTwo.MotYoneda.Detection
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingPointwise
open MappingUniversal Pointwise Comparison SSet DensityTransport Points
variable {J C T E B : SSet.{u}}

lemma fixedSwap (F : J ⟶ C) : uncurry (SSet.const (X := T) (Named F)) = fst _ _ ≫ F := by
  rw [constName,name,uncurry_natural_left,uncurry_curry]; rfl

abbrev mapsTo (F : J ⟶ C) (y : Vertex C) :=
  mappingSpace (Named F) ((diagonal J C).app _ y)

abbrev barMap (F : J ⟶ C) (y : Vertex C) :
    J ⊗ mapsTo F y ⟶ Arr C := Border.swap (forgetEndpoints _ _)

lemma barEnds' (F : J ⟶ C) (y : Vertex C) :
    barMap F y ≫ src _ = fst _ _ ≫ F ∧ barMap F y ≫ tgt _ = SSet.const y := by
  have h := mem (𝟙 (mapsTo F y))
  rw [Category.id_comp] at h
  unfold barMap
  rw [src,tgt,Border.swapEnd,Border.swapEnd,h.1,h.2,fixedSwap,diagonalNamed,fixedSwap,comp_const]
  exact ⟨rfl,rfl⟩

def sec (F : J ⟶ C) (y : Vertex C) :
    J ⊗ mapsTo F y ⟶ paths F (SSet.const y) :=
  pack (fst _ _) (barMap F y) (barEnds' _ _).1 (by rw [comp_const]; exact (barEnds' _ _).2)

lemma sec_sections (F : J ⟶ C) (y : Vertex C) :
    Sections (base F (SSet.const y)) (sec F y) := by
  refine ⟨rfl,?_,?_⟩
  · intro T a b h
    apply mapExt
    apply Border.swapInj
    rw [Border.swapLeft,Border.swapLeft]
    exact congrArg (· ≫ leg F (SSet.const y)) h
  · intro T a h
    obtain ⟨e,k⟩ := Border.swapSurj (a ≫ leg F (SSet.const y))
    obtain ⟨s,t⟩ := endsOf a
    rw [h] at s t
    have u : e ≫ src _ = SSet.const (Named F) := by
      apply uncurry_injective
      rw [src,← Border.swapEnd,k,fixedSwap]; exact s
    have v : e ≫ tgt _ = SSet.const ((diagonal J C).app _ y) := by
      apply uncurry_injective
      rw [tgt,← Border.swapEnd,k,diagonalNamed,fixedSwap]; exact t
    let b := restrictTo e u v
    refine ⟨b,over_ext h.symm ?_⟩
    change J ◁ b ≫ Border.swap (forgetEndpoints _ _) = _
    rw [← Border.swapLeft]; exact k

def fromSource (F : J ⟶ C) (y : Vertex C) (x : Vertex J) :
    mappingSpace (F.app _ x) y ⟶ paths F (SSet.const y) :=
  pack (SSet.const x) (forgetEndpoints _ _)
    (by rw [const_comp]; simpa only [Category.id_comp] using (mem (𝟙 (mappingSpace (F.app _ x) y))).1)
    (by rw [comp_const]; simpa only [Category.id_comp] using (mem (𝟙 (mappingSpace (F.app _ x) y))).2)

lemma chartSource (F : J ⟶ C) (y : Vertex C) (x : Vertex J) :
    Chart (base F (SSet.const y)) x (fromSource F y x) := by
  refine ⟨rfl,⟨?_⟩,?_⟩
  · intro T a b h
    exact mapExt (congrArg (· ≫ leg F (SSet.const y)) h)
  · intro T a h
    obtain ⟨s,t⟩ := endsOf a
    rw [h,const_comp] at s
    rw [comp_const] at t
    exact ⟨restrictTo _ s t,over_ext h.symm rfl⟩

def Presents (q : E ⟶ J) (F : J ⟶ C) (pt : Vertex C) (w : E ⟶ Arr C) : Prop :=
  w ≫ src _ = SSet.const pt ∧ w ≫ tgt _ = q ≫ F ∧
  ∀ x : Vertex J, ∃ (B : SSet.{u}) (_ : B.KanComplex) (v : B ⟶ E),
    Chart q x v ∧ ∃ b : B ⟶ mappingSpace pt (F.app _ x),
      Mot.WeakEquivalence b ∧ v ≫ w = b ≫ forgetEndpoints _ _

set_option maxHeartbeats 550000 in
theorem evaluation [C.Quasicategory] {q : E ⟶ J} (hq : Left q) (F : J ⟶ C)
    (pt y : Vertex C) (w : E ⟶ Arr C) (hw : Presents q F pt w)
    (test : ∀ x, ∀ {B : SSet.{u}} [B.KanComplex] (u : B ⟶ mappingSpace pt (F.app _ x)),
      Mot.WeakEquivalence u → ∀ (d : B ⊗ mappingSpace (F.app _ x) y ⟶ mappingSpace pt y)
        (t : B ⊗ mappingSpace (F.app _ x) y ⟶ Tri C),
        t ≫ edgeRestriction _ 2 = fst _ _ ≫ u ≫ forgetEndpoints _ _ →
        t ≫ edgeRestriction _ 0 = snd _ _ ≫ forgetEndpoints _ _ →
        t ≫ edgeRestriction _ 1 = d ≫ forgetEndpoints _ _ →
        Mot.WeakEquivalence (curry d)) :
    ∃ (e : mapsTo F y ⟶ Mapping E (mappingSpace pt y)) (z : E ⊗ mapsTo F y ⟶ Tri C),
      Mot.WeakEquivalence e ∧ z ≫ edgeRestriction _ 2 = fst _ _ ≫ w ∧
      z ≫ edgeRestriction _ 0 = (q ▷ _) ≫ barMap F y ∧
      z ≫ edgeRestriction _ 1 = uncurry e ≫ forgetEndpoints _ _ := by
  let g := SSet.const (X := J) y
  let p := base F g
  let a := first p q
  let b := second p q
  have h : a ≫ p = b ≫ q := (fiberProductSquare p q).w
  have sides := endsOf a
  obtain ⟨t,l,r⟩ := Comparison.compose (b ≫ w) (a ≫ leg F g)
    (by rw [Category.assoc,hw.2.1,← Category.assoc b q,← h]; exact sides.1.symm)
  let f := restrictTo (t ≫ edgeRestriction _ 1)
    (by rw [(faceEnds t).1,l,Category.assoc,hw.1,comp_const] : _ = SSet.const pt)
    (by rw [(faceEnds t).2.1,r,sides.2]; exact comp_const _ _ : _ = SSet.const y)
  have hf : Fiberwise f := by
    intro x
    obtain ⟨B,hB,v,hv,u,hu,e⟩ := hw.2.2 x
    have := mappingKan (F.app _ x) y
    let i := chartSource F y x
    let j := coordinate i hv
    refine ⟨_,_,this,_,_,i,hv,test x u hu (j ≫ f) (j ≫ t) ?_ ?_ ?_⟩
    · rw [Category.assoc,l,← Category.assoc]
      change (fst B _ ≫ v) ≫ w = _
      rw [Category.assoc,e]
    · rw [Category.assoc,r]; rfl
    · rw [Category.assoc,Category.assoc]; rfl
  have := exponentials.2 J C
  have := mappingKan (Named F) ((diagonal J C).app _ y)
  have := mappingKan pt y
  let j : E ⊗ mapsTo F y ⟶ fiberProduct p q := pairOver ((q ▷ _) ≫ sec F y) (fst _ _) rfl
  refine ⟨_,j ≫ t,sections_equivalence f (sourceRight F y) hq hf _ (sec_sections F y),?_,?_,?_⟩
  · rw [Category.assoc,l]; rfl
  · rw [Category.assoc,r]; rfl
  · rw [Category.assoc,uncurry_curry]; rfl

lemma assoc [C.Quasicategory] (a b c : T ⟶ Tri C)
    (h : a ≫ edgeRestriction _ 1 = b ≫ edgeRestriction _ 0)
    (k : a ≫ edgeRestriction _ 2 = c ≫ edgeRestriction _ 0)
    (l : b ≫ edgeRestriction _ 2 = c ≫ edgeRestriction _ 2) :
    ∃ d : T ⟶ Tri C,
      d ≫ edgeRestriction _ 2 = c ≫ edgeRestriction _ 1 ∧
      d ≫ edgeRestriction _ 0 = a ≫ edgeRestriction _ 0 ∧
      d ≫ edgeRestriction _ 1 = b ≫ edgeRestriction _ 1 := by
  have := exponentials.2 T C
  have : InnerFibration (toUnit (Mapping T C)) :=
    (quasicategory_iff_of_isTerminal _ CartesianMonoidalCategory.isTerminalTensorUnit).mp inferInstance
  obtain ⟨z,u,v,w,_⟩ := lift31 (toUnit (Mapping T C)) PUnit.unit
    ((flip T C 2).symm a) ((flip T C 2).symm b) ((flip T C 2).symm c)
    (by rw [face_flip,face_flip,h]) (by rw [face_flip,face_flip,k])
    (by rw [face_flip,face_flip,l]) rfl rfl rfl
  let D := Mapping T C
  refine ⟨flip T C 2 (D.δ 1 z),?_,?_,?_⟩ <;>
    apply (flip T C 1).symm.injective <;>
    rw [← face_flip,← face_flip,Equiv.symm_apply_apply]
  · rw [← w]; symm; exact SSet.δ_comp_δ_apply (i := 1) (j := 2) (by decide) z
  · rw [← u]; exact SSet.δ_comp_δ_apply (i := 0) (j := 0) (by decide) z
  · rw [← v]; symm; exact SSet.δ_comp_δ_apply (i := 1) (j := 1) (by decide) z

lemma swap_legs (F : J ⟶ C) (c : Vertex (cocones F)) :
    Border.swap (SSet.const (X := T) c.val.2) = fst J T ≫ legs F c := by
  have e : SSet.const (X := T) c.val.2 =
      toUnit T ≫ SSet.const (X := 𝟙_ SSet) c.val.2 := (comp_const _ _).symm
  rw [e,Border.swapLeft]
  apply uncurry_injective
  rw [uncurry_natural_left,Border.swap,uncurry_curry,legs,uncurry_natural_left,
    uncurry_curry,uncurry_natural_left]
  rfl

lemma postTriangles [C.Quasicategory] (F : J ⟶ C) (c : Vertex (cocones F)) (y : Vertex C) :
    ∃ (e : mappingSpace (apex F c) y ⟶ mapsTo F y)
      (t : mappingSpace (apex F c) y ⟶ Tri (Mapping J C)),
      t ≫ edgeRestriction _ 2 = SSet.const c.val.2 ∧
      t ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act (diagonal J C) ∧
      t ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _ := by
  have := exponentials.2 J C
  let A := mappingSpace (apex F c) y
  obtain ⟨s,r⟩ := barEnds c A
  change SSet.const (X := A) c.val.2 ≫ src _ = SSet.const (X := A) c.val.1 ≫ fixedDiagram F at s
  have ss := s.trans ((congrArg (SSet.const (X := A) c.val.1 ≫ ·) (constName C F).symm).trans (comp_const _ _))
  have h := mem (𝟙 A)
  rw [Category.id_comp] at h
  obtain ⟨t,k,l⟩ := Comparison.compose (SSet.const (X := A) c.val.2)
    (forgetEndpoints (apex F c) y ≫ act (diagonal J C)) (by rw [src,ev,h.1]; exact r)
  refine ⟨restrictTo (t ≫ edgeRestriction _ 1) ?_ ?_,t,k,l,rfl⟩
  · rw [(faceEnds t).1,k]; exact ss
  · rw [(faceEnds t).2.1,l,tgt,ev,h.2,const_comp]

variable {R : SSet.{u}} {q : E ⟶ J} {F : J ⟶ C} {pt : Vertex C}
lemma compare [C.Quasicategory] (c : Vertex (cocones F)) (y : Vertex C)
    (w : E ⟶ Arr C) (i : R ⟶ E) (b : R ⟶ mappingSpace pt (apex F c))
    (u : R ⟶ Tri C) (u₂ : u ≫ edgeRestriction _ 2 = i ≫ w)
    (u₀ : u ≫ edgeRestriction _ 0 = i ≫ q ≫ legs F c)
    (u₁ : u ≫ edgeRestriction _ 1 = b ≫ forgetEndpoints _ _)
    (e : mapsTo F y ⟶ Mapping E (mappingSpace pt y)) (z : E ⊗ mapsTo F y ⟶ Tri C)
    (z₂ : z ≫ edgeRestriction _ 2 = fst _ _ ≫ w)
    (z₀ : z ≫ edgeRestriction _ 0 = (q ▷ _) ≫ barMap F y)
    (z₁ : z ≫ edgeRestriction _ 1 = uncurry e ≫ forgetEndpoints _ _)
    (d : mappingSpace (apex F c) y ⟶ mapsTo F y)
    (t : mappingSpace (apex F c) y ⟶ Tri (Mapping J C))
    (t₂ : t ≫ edgeRestriction _ 2 = SSet.const c.val.2)
    (t₀ : t ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act (diagonal J C))
    (t₁ : t ≫ edgeRestriction _ 1 = d ≫ forgetEndpoints _ _) :
    ∃ v : R ⊗ mappingSpace (apex F c) y ⟶ Tri C,
      v ≫ edgeRestriction _ 2 = fst _ _ ≫ b ≫ forgetEndpoints _ _ ∧
      v ≫ edgeRestriction _ 0 = snd _ _ ≫ forgetEndpoints _ _ ∧
      v ≫ edgeRestriction _ 1 =
        uncurry (d ≫ e ≫ (pre i).app _) ≫ forgetEndpoints _ _ := by
  let A := mappingSpace (apex F c) y
  let a := ((i ≫ q) ▷ A) ≫ flipTri t
  let m := (i ⊗ₘ d) ≫ z
  have h : a ≫ edgeRestriction _ 1 = m ≫ edgeRestriction _ 0 := by
    unfold a m
    rw [Category.assoc,flipTri_face,t₁,Border.swapLeft,Category.assoc _ z,z₀]; rfl
  have k : a ≫ edgeRestriction _ 2 = (fst R A ≫ u) ≫ edgeRestriction _ 0 := by
    unfold a
    rw [Category.assoc,flipTri_face,t₂,swap_legs,Category.assoc _ u,u₀]; rfl
  have l : m ≫ edgeRestriction _ 2 = (fst R A ≫ u) ≫ edgeRestriction _ 2 := by
    unfold m
    rw [Category.assoc,z₂,Category.assoc _ u,u₂]; rfl
  obtain ⟨v,r,s,o⟩ := assoc a m _ h k l
  refine ⟨v,by rw [r,Category.assoc,u₁],?_,?_⟩
  · rw [s]; unfold a
    rw [Category.assoc,flipTri_face,t₀,swap_diag]; rfl
  · rw [o]; unfold m
    rw [Category.assoc,z₁,uncurry_natural_left,uncurry_pre_app]; rfl

open GeoVolumeTwo.MotMappingCopowers
set_option maxHeartbeats 700000 in
theorem criterion {J E R : SSet.{u+1}} [R.KanComplex] {q:E ⟶ J}
    (hq : Left q) (F:J ⟶ Spaces.{u}) (c : Vertex (cocones F)) (pt:Vertex Spaces.{u})
    (hpt:Diagram.objectSpace pt = 𝟙_ SSet)
    (w:E ⟶ Arr Spaces.{u}) (hw:Presents q F pt w)
    (i:R ⟶ E) (r:E ⟶ R) (hr : Step (r ≫ i) (𝟙 E)) (hi : i ≫ r = 𝟙 R)
    (b:R ⟶ mappingSpace pt (apex F c)) (hb:Mot.WeakEquivalence b)
    (u' : R ⟶ Tri Spaces.{u}) (u₂ : u' ≫ edgeRestriction _ 2 = i ≫ w)
    (u₀ : u' ≫ edgeRestriction _ 0 = i ≫ q ≫ legs F c)
    (u₁ : u' ≫ edgeRestriction _ 1 = b ≫ forgetEndpoints _ _) : IsColimit F c := by
  have := MotMapping.spaces.{u}.1
  apply (MotMappingExistence.isColimit_iff F c).mpr
  intro y
  obtain ⟨d,t,t₂,t₀,t₁⟩ := postTriangles F c y
  refine ⟨d,t,?_,t₂,t₀,t₁⟩
  obtain ⟨e,z,he,z₂,z₀,z₁⟩ := evaluation hq F pt y w hw (fun x => Points.test pt (F.app _ x) y hpt)
  obtain ⟨v,l,m,o⟩ := compare c y w i b u' u₂ u₀ u₁ e z z₂ z₀ z₁ d t t₂ t₀ t₁
  have h := Points.test pt (apex F c) y hpt b hb _ v l m o
  rw [curry_uncurry] at h
  have := exponentials.2 J Spaces.{u}
  have : (mapsTo F y).KanComplex := mappingKan _ _
  have := mappingKan (apex F c) y
  have := mappingKan pt y
  have := exponentials.1 E (mappingSpace pt y)
  have := exponentials.1 R (mappingSpace pt y)
  have hpre : Mot.WeakEquivalence ((pre i).app (mappingSpace pt y)) := by
    have h₁ := preStep hr (mappingSpace pt y)
    simp only [pre_id,pre_map,NatTrans.comp_app,NatTrans.id_app] at h₁
    apply isoOfInverse _ ((pre r).app (mappingSpace pt y))
    · exact .rel _ _ h₁
    · rw [← NatTrans.comp_app,← pre_map,hi,pre_id,NatTrans.id_app]; exact .refl _
  exact weakCancel (weakComp he hpre) h
end GeoVolumeTwo.MotYoneda.Detection
namespace GeoVolumeTwo.MotYoneda.Detection
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingPointwise
open MappingUniversal Pointwise Comparison SSet DensityTransport Points
variable {J C T E B : SSet.{u}}

lemma same [C.Quasicategory] {x y : Vertex C} {a b : T ⟶ mappingSpace x y}
    (t z : T ⟶ Tri C) (d : t ≫ edgeRestriction _ 1 = a ≫ forgetEndpoints _ _)
    (e : z ≫ edgeRestriction _ 1 = b ≫ forgetEndpoints _ _)
    (r : t ≫ edgeRestriction _ 0 = z ≫ edgeRestriction _ 0)
    (l : t ≫ edgeRestriction _ 2 = z ≫ edgeRestriction _ 2) : MotMappingCopowers.Rel a b := by
  refine MotMappingCopowers.compareTriangles t z d e r (fst _ _ ≫ t ≫ edgeRestriction _ 2)
    (by rw [ι₀_fst_assoc]) (by rw [ι₁_fst_assoc,l]) ?_ ?_
  · rw [Category.assoc,← (faceEnds t).1,d,(mem a).1,comp_const]
  · rw [Category.assoc,(faceEnds t).2.2,Category.assoc]

set_option maxHeartbeats 700000 in
lemma present [B.Quasicategory] [C.Quasicategory]
    (p : J ⟶ B) (a : Vertex B) (L : B ⟶ C) (pt : Vertex C) (u₀ : Vertex (Arr C))
    (hu : (src C).app _ u₀ = pt) (hv : (tgt C).app _ u₀ = L.app _ a)
    (i : T ⟶ paths (SSet.const a) p) [Mono i]
    (hi : i ≫ leg (SSet.const a) p = Border.still (SSet.const a))
    (spec : ∀ b, ∃ (e : mappingSpace a b ⟶ mappingSpace pt (L.app _ b))
        (t : mappingSpace a b ⟶ Tri C), Mot.WeakEquivalence e ∧
        t ≫ edgeRestriction _ 2 = SSet.const u₀ ∧
        t ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act L ∧
        t ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _) :
    ∃ w, Presents (base (SSet.const a) p) (p ≫ L) pt w ∧ i ≫ w = SSet.const u₀ := by
  have h := endsOf (𝟙 (paths (SSet.const a) p))
  rw [Category.id_comp,Category.id_comp,comp_const] at h
  obtain ⟨Z,l,r,k⟩ := liftSpine i (SSet.const u₀) (leg (SSet.const a) p ≫ act L)
    (deg 1 (SSet.const u₀)) (by rw [const_comp,hv,src,ev,h.1,const_comp])
    (by rw [degId 1 _ 2 (.inr rfl),comp_const])
    (by rw [MotMappingExistence.degOther 1 _ 0 (.inr ⟨rfl,rfl⟩),← Category.assoc i,hi,
       Border.stillPost,const_comp,atI,const_comp,hv]; rfl)
  let w := Z ≫ edgeRestriction _ 1
  have s : w ≫ src _ = SSet.const pt := by
    unfold w; rw [(faceEnds Z).1,l,const_comp,hu]
  have t : w ≫ tgt _ = base (SSet.const a) p ≫ p ≫ L := by
    unfold w; rw [(faceEnds Z).2.1,r,tgt,ev,h.2,Category.assoc]
  refine ⟨w,⟨s,t,?_⟩,by unfold w; rw [← Category.assoc,k,degId 1 _ 1 (.inl rfl)]⟩
  intro x
  let A := mappingSpace a (p.app _ x)
  have : A.KanComplex := mappingKan _ _
  have m := mem (𝟙 A)
  rw [Category.id_comp] at m
  let v : A ⟶ paths (SSet.const a) p := pack (SSet.const x) (forgetEndpoints _ _)
    (by rw [comp_const]; exact m.1) (by rw [const_comp]; exact m.2)
  have hv' : Chart (base (SSet.const a) p) x v := by
    refine ⟨rfl,⟨?_⟩,?_⟩
    · intro T f g h'
      exact mapExt (congrArg (· ≫ leg (SSet.const a) p) h')
    · intro T f h'
      obtain ⟨s',t'⟩ := endsOf f
      rw [comp_const] at s'
      rw [h',const_comp] at t'
      exact ⟨restrictTo _ s' t',over_ext h'.symm rfl⟩
  let b := restrictTo (v ≫ w) (by rw [Category.assoc,s,comp_const] : _ = SSet.const pt)
    (by rw [Category.assoc,t,← Category.assoc,hv'.1,const_comp] : _ = SSet.const ((p ≫ L).app _ x))
  obtain ⟨e,z,he,l',r',k'⟩ := spec (p.app _ x)
  have := mappingKan pt ((p ≫ L).app _ x)
  refine ⟨A,inferInstance,v,hv',b,weakMove (same z (v ≫ Z) k' ?_ ?_ ?_) he,rfl⟩
  · rw [Category.assoc]; rfl
  · rw [r',Category.assoc v,r]; rfl
  · rw [l',Category.assoc,l,comp_const]

lemma legs_image {D : SSet.{u}} (F : J ⟶ C) (c : Vertex (cocones F)) (ev : C ⟶ D) :
    legs _ ((mapCocone F ev).app _ c) = legs _ c ≫ act ev := by
  have h := Border.swapRight (SSet.const (X := 𝟙_ SSet) c.val.2) ev
  rw [const_comp,swap_legs F c,Category.assoc] at h
  have k := swap_legs (T := 𝟙_ SSet) _ ((mapCocone F ev).app _ c)
  have e := k.symm.trans h
  exact congrArg ((ρ_ J).inv ≫ ·) e

open Embedding Diagram Factorization
set_option maxHeartbeats 1000000 in
theorem evaluatedColimit {B : SSet.{u+1}} [B.Quasicategory] (j : B ⟶ presheaves B)
    (hr : represents j) (hf : fullyFaithful j) (X : Vertex (presheaves B)) (x : Vertex B) :
    IsColimit _ (Evaluation.cocone j X (SSet.opObjEquiv.symm x)) := by
  let F := j ≫ evaluate Spaces.{u} (SSet.opObjEquiv.symm x)
  have := MotMapping.spaces.{u}.1
  have := MotMapping.exponentials.{u+1}.2 B.op Spaces.{u}
  obtain ⟨pt,hpt,s,_,s₀,s₁,h⟩ := hr
  let u₀ := s 0 (B.σ 0 x)
  have hu : (src Spaces).app _ u₀ = pt := by
    unfold u₀
    rw [src,s₀]
    simp
  have hv : (tgt Spaces).app _ u₀ = F.app _ x := by
    unfold u₀
    rw [tgt,s₁]
    have aux (f : ⦋0⦌ ⟶ ⦋1⦌) : B.map f.op (B.σ 0 x) = x := by
      change B.map f.op (B.map (SimplexCategory.σ 0).op x) = x
      rw [← ConcreteCategory.comp_apply,← B.map_comp,← op_comp,
        show f ≫ SimplexCategory.σ 0 = 𝟙 _ by subsingleton,op_id,B.map_id]; rfl
    rw [aux,aux]
    change (uncurry (𝟙 (presheaves B))).app _ (_, _) =
      (uncurry (𝟙 (presheaves B))).app _
        ((SSet.const (X := 𝟙_ SSet) (SSet.opObjEquiv.symm x)).app _ PUnit.unit,j.app _ x)
    simp
  choose d hd wd using hf x
  have spec (b : Vertex B) :
      ∃ (e : mappingSpace x b ⟶ mappingSpace pt (F.app _ b))
        (t : mappingSpace x b ⟶ Tri Spaces.{u}), Mot.WeakEquivalence e ∧
        t ≫ edgeRestriction _ 2 = SSet.const u₀ ∧
        t ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act F ∧
        t ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _ := by
    obtain ⟨e,t,_,we,_,_,l,r,k⟩ := h x (j.app _ b)
    refine ⟨d b ≫ e,d b ≫ t,?_,?_,?_,?_⟩
    · have := mappingKan x b
      have := mappingKan (j.app _ x) (j.app _ b)
      have := mappingKan pt (F.app _ b)
      exact (MotKan.weakIso _).mpr (((MotKan.weakIso _).mp (wd b)).comp
        ((MotKan.weakIso _).mp we))
    · rw [Category.assoc,l,comp_const]
    · rw [Category.assoc,r,← Category.assoc,hd,Category.assoc,← Functor.map_comp]
    · rw [Category.assoc,k,Category.assoc]; rfl
  obtain ⟨w,hw,iw⟩ := present (proj j X) x F pt u₀ hu hv (sectionMap j X x) rfl spec
  obtain ⟨r,H,k,Hs,Ht,_⟩ := retract j X x
  have : (fiber j X x).KanComplex := mappingKan _ _
  obtain ⟨b,u,_,hb,_,_,u₂,u₀',u₁⟩ := h x X
  refine criterion (targetLeft (proj j X) x) _ (Evaluation.cocone j X (SSet.opObjEquiv.symm x))
    pt hpt w hw (sectionMap j X x) r
    ⟨(β_ _ _).hom ≫ uncurry H, (end_uncurry H 0).trans Hs, (end_uncurry H 1).trans Ht⟩
    k b hb u (u₂.trans iw.symm) ?_ u₁
  unfold Evaluation.cocone
  rw [legs_image,elementLegs]
  exact u₀'

end GeoVolumeTwo.MotYoneda.Detection

namespace GeoVolumeTwo.MotYoneda
theorem density_conditional : GeoVolumeTwo.Mot.Density.Expected.density.{u} := by
  intro B hB h j hr hf
  apply denseOfPointwise h j
  intro X k
  obtain ⟨x,rfl⟩ := SSet.opObjEquiv.symm.surjective k
  exact (GeoVolumeTwo.MotMappingPointwise.imageCocone_iff _ _ _).mpr
    (Detection.evaluatedColimit j hr hf X x)
end GeoVolumeTwo.MotYoneda

theorem _root_.«GeoVolumeTwo».«MotYoneda».«density» : _root_.«GeoVolumeTwo».«Mot».«Density».«Expected».«density» :=
  @_root_.«GeoVolumeTwo».«MotYoneda».«density_conditional»
