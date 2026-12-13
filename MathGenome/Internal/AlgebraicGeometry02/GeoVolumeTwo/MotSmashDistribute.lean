import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSmashDistribute
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompact

/-!
# Products after the two motivic reflections

We restrict the original product to the full local subcategories. The
reflection unit at a product of local objects splits by extending both
projections, and is therefore invertible. This lets us restrict the
diagonal adjunction, including initiality in its comma categories.

For separate cocontinuity we first postcompose the partial product with
localization. Stability lets this composite descend twice. Finally the
round trip from local objects through presheaves detects colimits.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotSmashDistribute
open Mot Motivic Pointed Relations SSet SSet.HomotopyCategory
open Mot.MappingUniversal MotMappingCore MotMappingCore.Pointwise Comparison
open MotMappingPointwise MotCompact

variable {C D A B T : SSet.{u+1}}

lemma distributesOfPreserves [C.Quasicategory] {F : C ⟶ C}
    (h : Preserves.{u+1,u} F) : Distributes F := by
  intro J hj f c hc d hd
  obtain ⟨e,he,hu⟩ := h J hj f c hc
  have : (Mot.cocones (f ≫ F)).Quasicategory := pathsQuasi (fixedDiagram (f ≫ F)) (diagonal J C)
  obtain ⟨a,_⟩ := obtainArrow (hd e)
  obtain ⟨s,t⟩ := endPair 0 d e a
  let l := a ≫ Mot.MappingUniversal.incl 0 d e
  let b := edgeOf (x := d) (y := e) l s t
  have : IsIso (homMk b) := (good_iff b).mp (goodBetween 0 hd hu l s t)
  exact ⟨e,he,⟨asIso (homMk b)⟩⟩

/-- A full inclusion specified by strict lifts of diagrams on image vertices. -/
structure Full (i : A ⟶ B) : Prop where
  mono : Mono i
  lift : ∀ (T : SSet.{u+1}) (f : T ⟶ B),
    (∀ x : Vertex T, ∃ y, i.app _ y = f.app _ x) → ∃ g, g ≫ i = f

variable {i : A ⟶ B} {j : C ⟶ D}
lemma ofLocalImage {S} (h : LocalImage S i) : Full i where
  mono := by
    constructor
    intro T f g e
    exact (h.2 T (g ≫ i) (fun x => h.1 _)).unique e rfl
  lift T f hf := (h.2 T f (fun x => by obtain ⟨y,hy⟩ := hf x; rw [← hy]; exact h.1 y)).exists

lemma Full.mapping (h : Full i) (J : SSet.{u+1}) : Full ((ihom J).map i) where
  mono := by
    have := h.mono
    constructor
    intro T f g e
    apply uncurry_injective
    apply (cancel_mono i).mp
    rw [← uncurry_natural_right,← uncurry_natural_right,e]
  lift T f hf := by
    obtain ⟨g,hg⟩ := h.lift _ (uncurry f) (fun x => by
      obtain ⟨y,hy⟩ := hf x.2
      let a := SSet.const (X := (𝟙_ SSet)) y
      let b := SSet.const (X := (𝟙_ SSet)) x.2
      have w : uncurry a ≫ i = (J ◁ b) ≫ uncurry f := by
        rw [← uncurry_natural_right,← uncurry_natural_left]
        unfold a b
        rw [const_comp,hy,const_comp]
      have v := ConcreteCategory.congr_hom (NatTrans.congr_app w (Opposite.op ⦋0⦌)) ((x.1,PUnit.unit) : Vertex (J ⊗ 𝟙_ SSet))
      change i.app _ ((uncurry a).app _ ((x.1,PUnit.unit) : Vertex (J ⊗ 𝟙_ SSet))) = (uncurry f).app _ ((J ◁ b).app _ ((x.1,PUnit.unit) : Vertex (J ⊗ 𝟙_ SSet))) at v
      have m : (J ◁ b).app (Opposite.op ⦋0⦌) ((x.1,PUnit.unit) : Vertex (J ⊗ 𝟙_ SSet)) = x := by
        refine Prod.ext rfl ?_
        exact constVertex (A := 𝟙_ SSet) x.2 PUnit.unit
      rw [m] at v
      exact ⟨_,v⟩)
    exact ⟨curry g,by rw [← curry_natural_right,hg,curry_uncurry]⟩

lemma Full.arrow (h : Full i) (a : T ⟶ Arr B) (p q : T ⟶ A)
    (s : a ≫ src B = p ≫ i) (t : a ≫ tgt B = q ≫ i) :
    ∃ b, b ≫ act i = a ∧ b ≫ src A = p ∧ b ≫ tgt A = q := by
  have := h.mono
  obtain ⟨f,hf⟩ := h.lift _ (uncurry a) (fun x => by
    let k := stdSimplex.obj₀Equiv x.1
    have w : (Mot.MappingCore.atEnd k T).app _ x.2 = x := by
      refine Prod.ext ?_ rfl
      change (SSet.const (X := T) (stdSimplex.const 1 k _)).app _ x.2 = x.1
      rw [constVertex]
      apply stdSimplex.obj₀Equiv.injective
      rfl
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (end_uncurry a k) _) x.2
    rw [NatTrans.comp_app,ConcreteCategory.comp_apply,w] at e
    rw [e]
    rcases (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) k with r|r
    · rw [r,show a ≫ evalAt B 1 0 = _ from s]; exact ⟨_,rfl⟩
    · rw [r,show a ≫ evalAt B 1 1 = _ from t]; exact ⟨_,rfl⟩)
  have e : curry f ≫ act i = a := by rw [act,← curry_natural_right,hf,curry_uncurry]
  exact ⟨_,e,(cancel_mono i).mp (by rw [src,← ev,e]; exact s),
    (cancel_mono i).mp (by rw [tgt,← ev,e]; exact t)⟩

lemma Full.actMono (h : Full i) : Mono (act i) := (h.mapping Δ[1]).mono

lemma Full.pathsMap (h : Full i) (k : Full j)
    {f g : A ⟶ C} {p q : B ⟶ D}
    (s : i ≫ p = f ≫ j) (t : i ≫ q = g ≫ j) :
    Full (mapPaths i j s t) := by
  have := h.mono
  have := k.actMono
  constructor
  · constructor
    intro U a b e
    apply over_ext
    · apply (cancel_mono i).mp
      exact congrArg (· ≫ base p q) e
    · apply (cancel_mono (act j)).mp
      exact congrArg (· ≫ leg p q) e
  intro T a ha
  obtain ⟨b,hb⟩ := h.lift T (a ≫ base p q) (fun x => by
    obtain ⟨y,hy⟩ := ha x
    exact ⟨foot y,congrArg ((base p q).app (Opposite.op ⦋0⦌)) hy⟩)
  obtain ⟨e,he,l,r⟩ := k.arrow (a ≫ leg p q) (b ≫ f) (b ≫ g)
    (by rw [(endsOf a).1,← hb,Category.assoc,s,Category.assoc])
    (by rw [(endsOf a).2,← hb,Category.assoc,t,Category.assoc])
  exact ⟨pack b e l r,over_ext hb he⟩

lemma Full.mapSpace (h : Full i) (x y : Vertex A) :
    ∃ e : mappingSpace x y ≅ mappingSpace (i.app _ x) (i.app _ y),
      e.hom ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act i := by
  have := h.actMono
  let a := forgetEndpoints x y
  let b := forgetEndpoints (i.app _ x) (i.app _ y)
  have ends {U : SSet.{u+1}} (v w : Vertex U) :
      forgetEndpoints v w ≫ src U = SSet.const v ∧
      forgetEndpoints v w ≫ tgt U = SSet.const w := by
    simpa only [Category.id_comp] using mem (𝟙 (mappingSpace v w))
  obtain ⟨c,hc,l,r⟩ := h.arrow b (SSet.const x) (SSet.const y)
    (by rw [const_comp]; exact (ends _ _).1) (by rw [const_comp]; exact (ends _ _).2)
  let d := restrictTo (x := i.app _ x) (y := i.app _ y) (a ≫ act i)
    (by rw [src,ev,← const_comp]; exact congrArg (· ≫ i) (ends x y).1)
    (by rw [tgt,ev,← const_comp]; exact congrArg (· ≫ i) (ends x y).2)
  refine ⟨⟨d,restrictTo c l r,mapExt ?_,mapExt ?_⟩,rfl⟩
  · apply (cancel_mono (act i)).mp
    change (d ≫ c) ≫ act i = (𝟙 _ ≫ a) ≫ act i
    rw [Category.assoc,hc,Category.id_comp]; rfl
  · change (restrictTo c l r ≫ a) ≫ act i = 𝟙 _ ≫ b
    rw [Category.id_comp]; exact hc

lemma Full.initial (h : Full i) (x : Vertex A) (hx : Initial (i.app _ x)) : Initial x := by
  intro y n a
  obtain ⟨e,_⟩ := h.mapSpace x y
  obtain ⟨b,hb⟩ := hx (i.app _ y) n (a ≫ e.hom)
  exact ⟨b ≫ e.inv,by rw [← Category.assoc,hb,Category.assoc,e.hom_inv_id,Category.comp_id]⟩

lemma Full.faithful (h : Full i) : Sections.FF i := by
  intro x y
  obtain ⟨e,he⟩ := h.mapSpace x y
  exact ⟨e.hom,he,(Tests.weak _).mp (Tests.ofInverse e.hom e.inv
    (by rw [e.hom_inv_id]; exact .refl _) (by rw [e.inv_hom_id]; exact .refl _))⟩

lemma Full.square (h : Full i) : Full (i ⊗ₘ i) where
  mono := by
    have := h.mono
    constructor
    intro T a b e
    apply CartesianMonoidalCategory.hom_ext
    · apply (cancel_mono i).mp
      exact congrArg (· ≫ fst _ _) e
    · apply (cancel_mono i).mp
      exact congrArg (· ≫ snd _ _) e
  lift T f hf := by
    obtain ⟨g,hg⟩ := h.lift T (f ≫ fst _ _) (fun x => by
      obtain ⟨y,hy⟩ := hf x
      exact ⟨y.1,congrArg ((fst B B).app (Opposite.op ⦋0⦌)) hy⟩)
    obtain ⟨l,hl⟩ := h.lift T (f ≫ snd _ _) (fun x => by
      obtain ⟨y,hy⟩ := hf x
      exact ⟨y.2,congrArg ((snd B B).app (Opposite.op ⦋0⦌)) hy⟩)
    exact ⟨CartesianMonoidalCategory.lift g l,CartesianMonoidalCategory.hom_ext _ _ hg hl⟩


open MotKan MotMappingCopowers
lemma sourceEnd (x y : Vertex C) :
    forgetEndpoints x y ≫ src C = SSet.const x := by
  simpa only [Category.id_comp] using (mem (𝟙 (mappingSpace x y))).1
lemma targetEnd (x y : Vertex C) :
    forgetEndpoints x y ≫ tgt C = SSet.const y := by
  simpa only [Category.id_comp] using (mem (𝟙 (mappingSpace x y))).2

set_option maxHeartbeats 800000 in
/-- Postcomposition by an equivalence acts invertibly on mapping spaces.
Use relative outer horn filling to construct the inverse and a homotopy. -/
lemma goodPost [C.Quasicategory] {x y : Vertex C} (z : Vertex C) (a : pt ⟶ Arr C)
    (s : a ≫ src C = SSet.const x) (t : a ≫ tgt C = SSet.const y)
    (h : Good (readSimplex a)) :
    ∃ (p : mappingSpace z x ⟶ mappingSpace z y) (b : mappingSpace z x ⟶ Tri C),
      Tests.TestsKan p ∧ b ≫ edgeRestriction C 2 = forgetEndpoints _ _ ∧
      b ≫ edgeRestriction C 0 = toUnit _ ≫ a ∧
      b ≫ edgeRestriction C 1 = p ≫ forgetEndpoints _ _ := by
  let X := mappingSpace z x
  let Y := mappingSpace z y
  obtain ⟨b,l,r⟩ := Comparison.compose (forgetEndpoints z x) (toUnit X ≫ a)
    (by rw [targetEnd,Category.assoc,s,comp_const])
  let p : X ⟶ Y := restrictTo (b ≫ edgeRestriction C 1)
    (by rw [(faceEnds b).1,l,sourceEnd])
    (by rw [(faceEnds b).2.1,r,Category.assoc,t,comp_const])
  obtain ⟨d,k,m,_⟩ := liftRight (Limits.initial.to Y) (toUnit Y ≫ a) (forgetEndpoints z y)
    (Limits.initial.to _) (by rw [Category.assoc,t,comp_const,targetEnd]) (readGood a h Y)
    (Limits.initial.hom_ext _ _) (Limits.initial.hom_ext _ _)
  let q : Y ⟶ X := restrictTo (d ≫ edgeRestriction C 2)
    (by rw [← (faceEnds d).1,m,sourceEnd])
    (by rw [(faceEnds d).2.2,k,Category.assoc,s,comp_const])
  have un {V W : SSet.{u+1}} (f : V ⟶ W) : f ≫ toUnit W = toUnit V :=
    SemiCartesianMonoidalCategory.toUnit_unique _ _
  refine ⟨p,b,Tests.ofInverse p q ?_ ?_,l,r,rfl⟩
  · have := rimMono X
    obtain ⟨e,e₀,e₁,w⟩ := liftRight (X ◁ ∂Δ[1].ι) (toUnit _ ≫ a)
      (fst _ _ ≫ b ≫ edgeRestriction C 1) (both (p ≫ d) b)
      (by rw [Category.assoc,t,comp_const,Category.assoc,(faceEnds b).2.1,r,
            Category.assoc,t,comp_const,comp_const])
      (readGood a h _)
      (by
        apply both_ext
        · change (p ≫ d) ≫ edgeRestriction C 0 = toUnit X ≫ a
          rw [Category.assoc,k,← Category.assoc,un]
        · exact r)
      (by
        apply both_ext
        · change (p ≫ d) ≫ edgeRestriction C 1 = b ≫ edgeRestriction C 1
          rw [Category.assoc,m]; rfl
        · rfl)
    let H : X ⊗ Δ[1] ⟶ X := restrictTo (e ≫ edgeRestriction C 2)
      (by rw [← (faceEnds e).1,e₁,Category.assoc,(faceEnds b).1,l,sourceEnd,comp_const])
      (by rw [(faceEnds e).2.2,e₀,Category.assoc,s,comp_const])
    refine .rel _ _ ⟨H,mapExt ?_,mapExt ?_⟩
    · have k₀ : ι₀ ≫ e = p ≫ d := congrArg (ins X 0 ≫ ·) w
      change ι₀ ≫ e ≫ edgeRestriction C 2 = p ≫ d ≫ edgeRestriction C 2
      rw [← Category.assoc,k₀,Category.assoc]
    · have k₁ : ι₁ ≫ e = b := congrArg (ins X 1 ≫ ·) w
      change ι₁ ≫ e ≫ edgeRestriction C 2 = 𝟙 _ ≫ forgetEndpoints z x
      rw [← Category.assoc,k₁,l,Category.id_comp]
  · apply Reflect.same (q ≫ b) d
    · rfl
    · rw [m,Category.id_comp]
    · rw [Category.assoc,r,k,← Category.assoc,un]
    · rw [Category.assoc,l]; rfl

lemma restrictExists [C.Quasicategory] {x y : Vertex C} (z : Vertex C) (a : pt ⟶ Arr C)
    (s : a ≫ src C = SSet.const x) (t : a ≫ tgt C = SSet.const y) :
    ∃ (p : mappingSpace y z ⟶ mappingSpace x z) (b : mappingSpace y z ⟶ Tri C),
      b ≫ edgeRestriction C 2 = toUnit _ ≫ a ∧
      b ≫ edgeRestriction C 0 = forgetEndpoints _ _ ∧
      b ≫ edgeRestriction C 1 = p ≫ forgetEndpoints _ _ := by
  obtain ⟨b,l,r⟩ := Comparison.compose (toUnit (mappingSpace y z) ≫ a) (forgetEndpoints y z)
    (by rw [sourceEnd,Category.assoc,t,comp_const])
  exact ⟨restrictTo (b ≫ edgeRestriction C 1)
    (by rw [(faceEnds b).1,l,Category.assoc,s,comp_const])
    (by rw [(faceEnds b).2.1,r,targetEnd]),b,l,r,rfl⟩

lemma readNamed {n} (e : C _⦋n⦌) :
    readSimplex (SSet.const (X := pt) (Named (SSet.yonedaEquiv.symm e))) = e :=
  (Reflect.simplexNamed _).trans (Equiv.apply_symm_apply _ _)

lemma namedEnds (e : Arrow C) (i : Fin 2) :
    SSet.const (X := pt) (Named (SSet.yonedaEquiv.symm e)) ≫ evalAt C 1 i =
    SSet.const (C.δ i.rev e) := by
  rw [const_comp]
  apply congrArg
  have h := Reflect.simplexEnd (Named (SSet.yonedaEquiv.symm e)) i.rev
  rw [Reflect.simplexNamed,Equiv.apply_symm_apply,Fin.rev_rev] at h
  exact h.symm

lemma localMove [C.Quasicategory] {x y : Vertex C} {S : Set (Arrow C)}
    (a : pt ⟶ Arr C) (s : a ≫ src C = SSet.const x) (t : a ≫ tgt C = SSet.const y)
    (h : Good (readSimplex a)) (hx : Local S x) : Local S y := by
  intro e he
  obtain ⟨p,⟨b,l,r,m⟩,hp⟩ := hx e he
  obtain ⟨q,d,k,u,v⟩ := restrictExists (x := C.δ 1 e) (y := C.δ 0 e) y _ (namedEnds e 0) (namedEnds e 1)
  rw [comp_const] at k
  refine ⟨q,⟨d,k,u,v⟩,?_⟩
  obtain ⟨f,F,hf,F₂,F₀,F₁⟩ := goodPost (C.δ 0 e) a s t h
  obtain ⟨g,G,hg,G₂,G₀,G₁⟩ := goodPost (C.δ 1 e) a s t h
  obtain ⟨w,w₀,w₁,w₂⟩ := Reflect.paste F (f ≫ d) b
    (by rw [F₁,Category.assoc,u]) (by rw [F₂,r]) (by rw [Category.assoc,k,comp_const,l])
  rw [← Tests.weak,← Tests.cancelLeft f q hf,Tests.weak]
  apply Reflect.weakRelated (b := p ≫ g) _ ((Tests.weak _).mp
    ((Tests.cancelRight _ _ hg).mpr ((Tests.weak _).mpr hp)))
  apply Reflect.same w (p ≫ G)
  · rw [w₁,Category.assoc,v,Category.assoc]
  · rw [Category.assoc,G₁,Category.assoc]
  · rw [w₀,F₀,Category.assoc,G₀,← Category.assoc,
      show p ≫ toUnit _ = toUnit _ from SemiCartesianMonoidalCategory.toUnit_unique _ _]
  · rw [w₂,m,Category.assoc,G₂]

/-- Restrict a compatible adjunction by lifting the unit and reflecting
initiality along the induced full inclusion of comma categories. -/
lemma strictAdj (hi : Full i) (hj : Full j)
    (F : B ⟶ D) (G : D ⟶ B) (f : A ⟶ C) (g : C ⟶ A)
    (h : Adj F G) (hf : i ≫ F = f ≫ j) (hg : j ≫ G = g ≫ i) :
    Adj f g := by
  obtain ⟨η,l,r,u⟩ := h
  obtain ⟨b,hb,hs,ht⟩ := hi.arrow (i ≫ η) (𝟙 A) (f ≫ g)
    (by rw [src,Category.assoc,l,Category.comp_id,Category.id_comp])
    (by rw [tgt,Category.assoc,r,← Category.assoc,hf,Category.assoc,hg,Category.assoc])
  refine ⟨b,hs,ht,fun x => ?_⟩
  let v : pt ⟶ paths (SSet.const x) g := pack (SSet.const (f.app _ x)) (SSet.const x ≫ b)
    (by rw [Category.assoc,hs,Category.comp_id,comp_const])
    (by rw [Category.assoc,ht,← Category.assoc,const_comp])
  let c := v.app (Opposite.op ⦋0⦌) PUnit.unit
  have hc : c.val.1 = f.app _ x := constVertex (A := pt) _ PUnit.unit
  have hk : c.val.2 = b.app _ x := congrArg (b.app (Opposite.op ⦋0⦌)) (constVertex (A := pt) x PUnit.unit)
  refine ⟨c,hc,hk,?_⟩
  obtain ⟨d,hd,hd',hd₀⟩ := u (i.app _ x)
  have eq : j ≫ SSet.const (i.app _ x) = SSet.const x ≫ i := by rw [comp_const,const_comp]
  apply (hj.pathsMap hi eq hg).initial
  suffices (mapPaths j i eq hg).app _ c = d by rw [this]; exact hd₀
  apply Subtype.ext
  apply Prod.ext
  · change j.app _ c.val.1 = _
    rw [hc,hd]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hf.symm _) x
  · change (act i).app _ c.val.2 = _
    rw [hk,hd']
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hb _) x

def atEdge {F G : A ⟶ B} (η : A ⟶ Arr B)
    (s : η ≫ src B = F) (t : η ≫ tgt B = G) (x : Vertex A) :
    Edge (F.app _ x) (G.app _ x) :=
  edgeOf (SSet.const x ≫ η) (by rw [Category.assoc,s,const_comp])
    (by rw [Category.assoc,t,const_comp])

lemma natEdge {F G : A ⟶ B} (η : A ⟶ Arr B)
    (s : η ≫ src B = F) (t : η ≫ tgt B = G) {x y : Vertex A} (e : Edge x y) :
    homMk (e.map F) ≫ homMk (atEdge η s t y) =
    homMk (atEdge η s t x) ≫ homMk (e.map G) := by
  let d := SSet.const (X := pt) (Named (SSet.yonedaEquiv.symm e.edge))
  let w := d ≫ act η
  have l : d ≫ src A = SSet.const x := (namedEnds _ 0).trans (congrArg SSet.const e.src_eq)
  have r : d ≫ tgt A = SSet.const y := (namedEnds _ 1).trans (congrArg SSet.const e.tgt_eq)
  have u : Square.tri w 0 ≫ edgeRestriction _ 2 = SSet.const x ≫ η := by
    rw [Square.bottom,show w ≫ src _ = (d ≫ src _) ≫ η from ev _ _ _,l]
  have v : Square.tri w 1 ≫ edgeRestriction _ 0 = SSet.const y ≫ η := by
    rw [Square.top,show w ≫ tgt _ = (d ≫ tgt _) ≫ η from ev _ _ _,r]
  have k : Square.tri w 1 ≫ edgeRestriction _ 2 = d ≫ act F := by
    rw [Square.left,← s,act,act,Functor.map_comp]; rfl
  have m : Square.tri w 0 ≫ edgeRestriction _ 0 = d ≫ act G := by
    rw [Square.right,← t,act,act,Functor.map_comp]; rfl
  let a := Square.tri w 1 ≫ edgeRestriction B 1
  let b : Edge (F.app _ x) (G.app _ y) := edgeOf a
    (by unfold a; rw [(faceEnds _).1,k,src,ev,show d ≫ evalAt A 1 0 = _ from l,const_comp])
    (by unfold a; rw [(faceEnds _).2.1,v,Category.assoc,t,const_comp])
  apply Eq.trans (b := homMk b)
  · apply homMk_comp_homMk
    exact ⟨readSimplex (Square.tri w 1),by change B.δ 2 _ = _; rw [readFace,k,readAct]; exact congrArg (F.app _) (readNamed _),
      by change B.δ 0 _ = _; rw [readFace,v]; rfl, readFace _ _⟩
  · symm
    apply homMk_comp_homMk
    exact ⟨readSimplex (Square.tri w 0),by change B.δ 2 _ = _; rw [readFace,u]; rfl,
      by change B.δ 0 _ = _; rw [readFace,m,readAct]; exact congrArg (G.app _) (readNamed _),
      by change B.δ 1 _ = _; rw [readFace,Square.seam]; rfl⟩

lemma adjCounit [A.Quasicategory] [C.Quasicategory]
    (f : A ⟶ C) (g : C ⟶ A) (η : A ⟶ Arr A)
    (s : η ≫ src A = 𝟙 A) (t : η ≫ tgt A = f ≫ g)
    (y : Vertex C) (c : Vertex (paths (SSet.const (g.app _ y)) g))
    (hc : Initial c) (l : foot c = f.app _ (g.app _ y))
    (k : bar c = η.app _ (g.app _ y)) :
    ∃ a : Edge (f.app _ (g.app _ y)) y,
      homMk (atEdge η s t (g.app _ y)) ≫ homMk (a.map g) = 𝟙 _ := by
  let x := g.app (Opposite.op ⦋0⦌) y
  let z : pt ⟶ fiberAt (SSet.const x) g y := restrictTo (ident x)
    (by rw [constVertex]; exact identEnd x 0) (identEnd x 1)
  obtain ⟨d,v,_,_,h₂,h₀,h₁⟩ := triangleCol (Limits.initial.to pt.{u+1}) x g c hc y
    (Limits.initial.to _) (Limits.initial.to _) (Limits.initial.hom_ext _ _)
    (Limits.initial.hom_ext _ _) z (Limits.initial.hom_ext _ _)
  let a : Edge (f.app _ x) y := edgeOf (d ≫ forgetEndpoints _ _)
    ((mem d).1.trans (congrArg SSet.const l)) (mem d).2
  refine ⟨a,?_⟩
  refine Eq.trans ?_ (homMk_id x)
  apply homMk_comp_homMk
  refine ⟨readSimplex v,?_,?_,?_⟩
  · change A.δ 2 _ = _; rw [readFace,h₂,k,← const_comp]; rfl
  · change A.δ 0 _ = _; rw [readFace,h₀,readAct]; rfl
  · change A.δ 1 _ = _; rw [readFace,h₁]; exact readIdent x

abbrev diag (C : SSet.{u+1}) := lift (𝟙 C) (𝟙 C)

lemma pairExtend [C.Quasicategory] {z w : Vertex C} (e : Edge z w)
    (x y : Vertex C) (a : Edge ((diag C).app _ z) (x,y))
    (hx : Function.Surjective (fun f : mk w ⟶ mk x => homMk e ≫ f))
    (hy : Function.Surjective (fun f : mk w ⟶ mk y => homMk e ≫ f)) :
    ∃ b : Edge ((diag C).app _ w) (x,y), homMk (e.map (diag C)) ≫ homMk b = homMk a := by
  let l : Edge z x := a.map (fst C C)
  let r : Edge z y := a.map (snd C C)
  obtain ⟨f,hf⟩ := hx (homMk l)
  obtain ⟨g,hg⟩ := hy (homMk r)
  obtain ⟨p,hp⟩ := representative f
  obtain ⟨q,hq⟩ := representative g
  obtain ⟨b⟩ := triangle e p l (by erw [hp]; exact hf)
  obtain ⟨c⟩ := triangle e q r (by erw [hq]; exact hg)
  let d : Edge ((diag C).app _ w) (x,y) :=
    ⟨(p.edge,q.edge),Prod.ext p.src_eq q.src_eq,Prod.ext p.tgt_eq q.tgt_eq⟩
  exact ⟨d,homMk_comp_homMk (Edge.CompStruct.mk (b.simplex,c.simplex)
    (Prod.ext b.d₂ c.d₂) (Prod.ext b.d₀ c.d₀) (Prod.ext b.d₁ c.d₁))⟩

/-- To split an arrow out of a product it suffices to extend both projections
along the arrow. Pair the two triangles and use naturality of the unit. -/
lemma productRetract [C.Quasicategory] (m : C ⊗ C ⟶ C) (h : Adj (diag C) m)
    (x y w : Vertex C) (e : Edge (m.app _ (x,y)) w)
    (hx : Function.Surjective (fun f : mk w ⟶ mk x => homMk e ≫ f))
    (hy : Function.Surjective (fun f : mk w ⟶ mk y => homMk e ≫ f)) :
    ∃ r : mk w ⟶ mk (m.app _ (x,y)), homMk e ≫ r = 𝟙 _ := by
  have : (C ⊗ C).Quasicategory := productQuasi
  obtain ⟨η,s,t,u⟩ := h
  obtain ⟨c,l,k,hc⟩ := u (m.app _ (x,y))
  obtain ⟨a,ha⟩ := adjCounit (diag C) m η s t (x,y) c hc l k
  obtain ⟨b,hb⟩ := pairExtend e x y a hx hy
  have n := natEdge η s t e
  have v := congrArg ((mapHomotopyCategory m).map) hb
  erw [Functor.map_comp,mapHomotopyCategory_map_homMk,mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk] at v
  refine ⟨homMk (atEdge η s t w) ≫ homMk (b.map m),?_⟩
  change homMk (e.map (𝟙 C)) ≫ _ = _
  rw [← Category.assoc,n,Category.assoc]
  exact (congrArg (homMk (atEdge η s t _) ≫ ·) v).trans ha

structure Reflection {S : Set (Arrow C)} (L : C ⟶ D) (R : D ⟶ C)
    (localImage : LocalImage S R) where
  η : C ⟶ Arr C
  s : η ≫ src C = 𝟙 _
  t : η ≫ tgt C = L ≫ R
  pre : ∀ x z, Local S z → Sections.PreEquiv x ((L ≫ R).app _ x) z (η.app _ x)
  bij : ∀ x z, Local S z → Function.Bijective
    (fun f : mk ((L ≫ R).app _ x) ⟶ mk z => homMk (atEdge η s t x) ≫ f)

namespace Reflection
variable {S : Set (Arrow C)} {L : C ⟶ D} {R : D ⟶ C} {hi : LocalImage S R}
    (ρ : Reflection L R hi)
abbrev unit (x : Vertex C) : Edge x ((L ≫ R).app _ x) := atEdge ρ.η ρ.s ρ.t x

lemma splitIso {K : Type*} [Category* K] {x y : K} (f : x ⟶ y) (r : y ⟶ x)
    (e : f ≫ r = 𝟙 _) (h : Function.Injective (fun g : y ⟶ y => f ≫ g)) : IsIso f := by
  refine ⟨⟨r,e,h ?_⟩⟩
  simp only [← Category.assoc,e,Category.id_comp,Category.comp_id]

lemma unitIso (x : Vertex C) (r : HomotopyCategory.mk ((L ≫ R).app _ x) ⟶ HomotopyCategory.mk x)
    (e : homMk (ρ.unit x) ≫ r = 𝟙 _) : IsIso (homMk (ρ.unit x)) :=
  splitIso (homMk (ρ.unit x)) r e (ρ.bij x _ (hi.1 (L.app _ x))).injective

lemma localIso (x : Vertex C) (h : Local S x) : IsIso (homMk (ρ.unit x)) := by
  obtain ⟨r,e⟩ := (ρ.bij x x h).surjective (𝟙 _)
  exact ρ.unitIso x r e

include ρ in
lemma localProduct [C.Quasicategory] (m : C ⊗ C ⟶ C) (hm : Adj (diag C) m)
    (x y : Vertex C) (hx : Local S x) (hy : Local S y) :
    Local S (m.app _ (x,y)) := by
  let z := m.app (Opposite.op ⦋0⦌) (x,y)
  obtain ⟨r,e⟩ := productRetract m hm x y _ (ρ.unit z) (ρ.bij z x hx).surjective
    (ρ.bij z y hy).surjective
  have := ρ.unitIso z r e
  obtain ⟨a,ha⟩ := representative (inv (homMk (ρ.unit z)))
  have hv : IsIso (inv (homMk (ρ.unit z))) := inferInstance
  have g : Good a.edge := (good_iff a).mpr (by rw [ha]; exact hv)
  apply localMove (x := (L ≫ R).app _ z)
    (SSet.const (X := pt) (Named (SSet.yonedaEquiv.symm a.edge)))
    ((namedEnds _ 0).trans (congrArg SSet.const a.src_eq))
    ((namedEnds _ 1).trans (congrArg SSet.const a.tgt_eq)) _ (hi.1 (L.app _ z))
  rwa [readNamed]

include ρ in
lemma restrictProduct [C.Quasicategory] (m : C ⊗ C ⟶ C) (hm : Adj (diag C) m) :
    ∃ n : D ⊗ D ⟶ D, Adj (diag D) n ∧ n ≫ R = (R ⊗ₘ R) ≫ m := by
  obtain ⟨n,e⟩ := (hi.2 _ ((R ⊗ₘ R) ≫ m)
    (fun x => ρ.localProduct m hm _ _ (hi.1 x.1) (hi.1 x.2))).exists
  have h := ofLocalImage hi
  exact ⟨n,strictAdj h h.square _ _ _ _ hm rfl e.symm,e⟩
end Reflection

variable {S : Set (Arrow C)} {L : C ⟶ D} {R : D ⟶ C} {hi : LocalImage S R}

lemma edgePre {x y z : Vertex C} (a : pt ⟶ Arr C)
    (s : a ≫ src C = SSet.const x) (t : a ≫ tgt C = SSet.const y)
    (h : Relations.Orthogonal (readSimplex a) z) :
    Sections.PreEquiv x y z (a.app _ PUnit.unit) := by
  have l : C.δ 1 (readSimplex a) = x := readEnd a x 0 s
  have r : C.δ 0 (readSimplex a) = y := readEnd a y 1 t
  obtain ⟨p,⟨b,h₂,h₀,h₁⟩,hp⟩ := h
  subst x y
  refine ⟨p,b,hp,?_,h₀,h₁⟩
  rw [h₂]
  have e := readInjective (readNamed (readSimplex a))
  have k := ConcreteCategory.congr_hom (NatTrans.congr_app e (Opposite.op ⦋0⦌)) PUnit.unit
  rw [constVertex] at k
  rw [k]

lemma reflected [C.Quasicategory] (h : UnitProperty S L R) (hi : LocalImage S R) :
    Nonempty (Reflection L R hi) := by
  obtain ⟨η,s,t,u⟩ := h
  have pre (x z : Vertex C) (hz : Local S z) :
      Sections.PreEquiv x ((L ≫ R).app _ x) z (η.app _ x) := by
    have v := edgePre (x := x) (y := (L ≫ R).app _ x) (z := z)
      (SSet.const x ≫ η) (by rw [src,Category.assoc,s,Category.comp_id])
      (by rw [tgt,Category.assoc,t,const_comp]) (by rw [const_comp]; exact u x z hz)
    rw [const_comp,constVertex] at v
    exact v
  refine ⟨η,s,t,pre,fun x z hz => ?_⟩
  apply precomposeBijective _ (η.app _ x) _ (pre x z hz)
  change readSimplex (SSet.const x ≫ η) = _
  rw [const_comp]; rfl

lemma fullDetect [C.Quasicategory] [D.Quasicategory] (h : Full R)
    {x y : Vertex D} (e : Edge x y) (g : IsIso (homMk (e.map R))) :
    IsIso (homMk e) := by
  let F := mapHomotopyCategory R
  have v : IsIso (F.map (homMk e)) := g
  obtain ⟨b,hb⟩ := (inducedBijection h.faithful y x).surjective (inv (F.map (homMk e)))
  refine ⟨⟨b,(inducedBijection h.faithful x x).injective ?_,
    (inducedBijection h.faithful y y).injective ?_⟩⟩
  · change F.map _ = F.map _
    rw [Functor.map_comp,CategoryTheory.Functor.map_id,show F.map b = _ from hb,IsIso.hom_inv_id]
  · change F.map _ = F.map _
    rw [Functor.map_comp,CategoryTheory.Functor.map_id,show F.map b = _ from hb,IsIso.inv_hom_id]

variable (ρ : Reflection L R hi)

lemma unitInverted [C.Quasicategory] [D.Quasicategory] (x : Vertex C) :
    IsIso (homMk ((ρ.unit x).map L)) := by
  apply fullDetect (ofLocalImage hi)
  let y := (L ≫ R).app (Opposite.op ⦋0⦌) x
  have h := natEdge ρ.η ρ.s ρ.t (ρ.unit x)
  have w : homMk (ρ.unit y) = homMk (((ρ.unit x).map L).map R) :=
    (ρ.bij x _ (hi.1 (L.app _ y))).injective h
  rw [← w]
  exact ρ.localIso y (hi.1 _)

include ρ in
lemma localUnit [C.Quasicategory] [D.Quasicategory] :
    ∃ (a : D ⟶ Arr D) (s : a ≫ src D = 𝟙 D) (t : a ≫ tgt D = R ≫ L),
      ∀ x, IsIso (homMk (atEdge a s t x)) := by
  have h := ofLocalImage hi
  obtain ⟨a,w,s,t⟩ := h.arrow (R ≫ ρ.η) (𝟙 D) (R ≫ L)
    (by rw [Category.assoc,ρ.s,Category.comp_id,Category.id_comp])
    (by rw [Category.assoc,ρ.t,Category.assoc])
  refine ⟨a,s,t,fun x => fullDetect h _ ?_⟩
  have k : ((atEdge a s t x).map R).edge = (ρ.unit (R.app _ x)).edge := by
    change R.app _ (readSimplex (SSet.const x ≫ a)) = readSimplex (SSet.const (R.app _ x) ≫ ρ.η)
    rw [← readAct,Category.assoc,w,← Category.assoc,const_comp]
  rw [← good_iff,k,good_iff]
  exact ρ.localIso _ (hi.1 x)

include ρ in
lemma localUnitMap [C.Quasicategory] [D.Quasicategory] (F : D ⟶ B) {x y : Vertex D}
    (e : Edge x y) :
    IsIso (homMk (e.map ((R ≫ L) ≫ F))) ↔ IsIso (homMk (e.map F)) := by
  obtain ⟨a,s,t,h⟩ := localUnit ρ
  have u := natEdge a s t e
  let G := mapHomotopyCategory F
  have hx := h x
  have hy := h y
  have k := congrArg G.map u
  rw [Functor.map_comp,Functor.map_comp] at k
  change IsIso (G.map (homMk (e.map (R ≫ L)))) ↔ IsIso (G.map (homMk (e.map (𝟙 D))))
  constructor
  · intro h'
    exact IsIso.of_isIso_fac_right k
  · intro h'
    exact IsIso.of_isIso_fac_left k.symm

lemma presComp {F : A ⟶ B} {G : B ⟶ C} (h : Preserves.{u+1,u} F)
    (k : Preserves.{u+1,u} G) : Preserves.{u+1,u} (F ≫ G) := by
  intro J hj f c hc
  obtain ⟨d,⟨s,t⟩,hd⟩ := h J hj f c hc
  obtain ⟨e,⟨l,r⟩,he⟩ := k J hj _ d hd
  refine ⟨e,⟨by rw [l,s]; rfl,?_⟩,he⟩
  rw [r,t,Functor.map_comp,Functor.map_comp]; rfl

lemma mapColimit [B.Quasicategory] {J : SSet.{u+1}} (F : A ⟶ B)
    (f : J ⟶ A) (c d : Vertex (Mot.cocones f))
    (h : IsColimit (f ≫ F) ((mapCocone f F).app _ c))
    (a : pt ⟶ Arr (Mot.cocones f)) (s : a ≫ src _ = SSet.const c)
    (t : a ≫ tgt _ = SSet.const d)
    (g : Good (F.app _ (readSimplex a).val.1)) :
    IsColimit (f ≫ F) ((mapCocone f F).app _ d) := by
  have : (Mot.cocones (f ≫ F)).Quasicategory := pathsQuasi _ _
  apply moveInitial (a ≫ act (mapCocone f F)) _ _ _ h
  · rw [src,ev,show a ≫ evalAt _ 1 0 = _ from s,const_comp]
  · rw [tgt,ev,show a ≫ evalAt _ 1 1 = _ from t,const_comp]
  · rw [readAct]; exact pathsGood _ g

lemma presDetect [B.Quasicategory] [C.Quasicategory] (hb : HasSmallColimits.{u+1,u} B)
    (F : A ⟶ B) (G : B ⟶ C) (hg : Preserves.{u+1,u} G)
    (hr : ∀ e : Arrow B, Good (G.app _ e) → Good e)
    (h : Preserves.{u+1,u} (F ≫ G)) : Preserves.{u+1,u} F := by
  intro J hj f c hc
  obtain ⟨d,hd⟩ := hb J hj (f ≫ F)
  let b := (mapCocone f F).app (Opposite.op ⦋0⦌) c
  have v : IsColimit ((f ≫ F) ≫ G) ((mapCocone (f ≫ F) G).app _ b) := by
    have k := (imageCocone_iff _ _ _).mp (h J hj f c hc)
    suffices (mapCocone (f ≫ F) G).app _ b = (mapCocone f (F ≫ G)).app _ c from by rw [this]; exact k
    apply Subtype.ext
    apply Prod.ext rfl
    change _ = ((ihom Δ[1]).map ((ihom J).map (F ≫ G))).app _ c.val.2
    rw [Functor.map_comp,Functor.map_comp]; rfl
  have : (Mot.cocones (f ≫ F)).Quasicategory := pathsQuasi _ _
  have : (Mot.cocones ((f ≫ F) ≫ G)).Quasicategory := pathsQuasi _ _
  obtain ⟨a,_⟩ := obtainArrow (hd b)
  obtain ⟨s,t⟩ := endPair 0 d b a
  let l := a ≫ Mot.MappingUniversal.incl 0 d b
  let p := mapCocone (f ≫ F) G
  have w := goodBetween 0 ((imageCocone_iff _ _ _).mp (hg J hj _ d hd)) v (l ≫ act p)
    (by change _ ≫ evalAt _ 1 0 = _; rw [ev]; exact (congrArg (· ≫ p) s).trans (const_comp _ _))
    (by change _ ≫ evalAt _ 1 1 = _; rw [ev]; exact (congrArg (· ≫ p) t).trans (const_comp _ _))
  rw [readAct] at w
  apply (imageCocone_iff _ _ _).mpr
  exact moveInitial l s t (pathsGood _ (hr _ (good_map (first _ _) w))) hd

/-- Realize a triangle of coherent cocones by an edge over its apex map. -/
lemma coneStep {J : SSet.{u+1}} (f : J ⟶ C) (c : Vertex (Mot.cocones f))
    (y : Vertex C) (a : pt ⟶ Arr C)
    (s : a ≫ src C = SSet.const (apex f c)) (t : a ≫ tgt C = SSet.const y)
    (b : pt ⟶ Tri (Mapping J C))
    (l : b ≫ edgeRestriction _ 2 = SSet.const c.val.2)
    (r : b ≫ edgeRestriction _ 0 = a ≫ act (diagonal J C)) :
    ∃ (d : Vertex (Mot.cocones f)) (e : pt ⟶ Arr (Mot.cocones f)),
      apex f d = y ∧ b ≫ edgeRestriction _ 1 = SSet.const d.val.2 ∧
      e ≫ src _ = SSet.const c ∧ e ≫ tgt _ = SSet.const d ∧
      (readSimplex e).val.1 = readSimplex a := by
  let z := b ≫ edgeRestriction _ 1
  have k : z ≫ src _ = SSet.const (Named f) := by
    unfold z; rw [(faceEnds b).1,l,Reflect.barS]
  obtain ⟨w,h₀,h₁⟩ := Square.glue b (deg 0 z)
    (degId 0 z 1 (.inr rfl)).symm
  obtain ⟨e,u,v⟩ := bundle (f := fixedDiagram f) (g := diagonal J C) a w
    (by rw [← Square.left,h₁,show fixedDiagram f = SSet.const (Named f) from (constName _ f).symm]
        exact degConst 0 z a (Named f) 2 k (.inl ⟨rfl,rfl⟩))
    (by rw [← Square.right,h₀,r])
  let d := (e ≫ tgt _).app (Opposite.op ⦋0⦌) PUnit.unit
  have hd : e ≫ tgt _ = SSet.const d := Reflect.constPt _
  refine ⟨d,e,?_,?_,?_,hd,?_⟩
  · have h : (e ≫ tgt _) ≫ base (fixedDiagram f) (diagonal J C) = SSet.const y := by
      rw [tgt,← ev,u]; exact t
    change ((e ≫ tgt _) ≫ base (fixedDiagram f) (diagonal J C)).app _ PUnit.unit = y
    rw [h,constVertex]
  · have h : (e ≫ tgt _) ≫ leg (fixedDiagram f) (diagonal J C) = z := by
      rw [tgt,← ev,v]
      exact (Square.top w).symm.trans (by rw [h₁,degId 0 z 0 (.inl rfl)])
    rw [hd,const_comp] at h
    exact h.symm
  · apply over_ext
    · change (e ≫ evalAt _ 1 0) ≫ base (fixedDiagram f) (diagonal J C) = SSet.const c ≫ base _ _
      erw [← ev,u,const_comp]; exact s
    · change (e ≫ evalAt _ 1 0) ≫ leg (fixedDiagram f) (diagonal J C) = SSet.const c ≫ leg _ _
      erw [← ev,v,const_comp]
      exact (Square.bottom w).symm.trans (by rw [h₀,l]; rfl)
  · exact (readAct e (base (fixedDiagram f) (diagonal J C))).symm.trans (congrArg readSimplex u)

lemma liftCocone (h : Full R) {J : SSet.{u+1}} (f : J ⟶ D)
    (c : Vertex (Mot.cocones (f ≫ R))) (y : Vertex D) (hy : apex _ c = R.app _ y) :
    ∃ d, (mapCocone f R).app _ d = c := by
  obtain ⟨a,ha,l,r⟩ := (h.mapping J).arrow (SSet.const (X := pt) c.val.2)
    (SSet.const y ≫ fixedDiagram f) (SSet.const y ≫ diagonal J D)
    (by rw [Category.assoc,← fixedNat,← Category.assoc,const_comp y R,← hy]
        exact (barEnds c _).1)
    (by rw [Category.assoc,← diagNat,← Category.assoc,const_comp y R,← hy]
        exact (barEnds c _).2)
  let d : pt ⟶ Mot.cocones f := pack (SSet.const y) a l r
  have k : d ≫ mapCocone f R = SSet.const c := by
    apply over_ext
    · erw [const_comp c]; change SSet.const y ≫ R = SSet.const (apex _ c)
      rw [const_comp,hy]
    · erw [const_comp]; exact ha
  exact ⟨d.app _ PUnit.unit,(ConcreteCategory.congr_hom (NatTrans.congr_app k
    (Opposite.op ⦋0⦌)) PUnit.unit).trans (constVertex _ _)⟩

set_option maxHeartbeats 600000 in
/-- Compute a colimit in the full image by composing the ambient cocone
with the unit at its apex. A functor inverting that unit sends the
comparison to an equivalence in the category of cocones. -/
lemma descendPreserves [C.Quasicategory] [D.Quasicategory] [B.Quasicategory]
    (col : HasSmallColimits.{u+1,u} C) (F : C ⟶ B)
    (h : Preserves.{u+1,u} F) (inv : ∀ x, IsIso (homMk ((ρ.unit x).map F))) :
    Preserves.{u+1,u} (R ≫ F) := by
  intro J hj f b hb
  obtain ⟨c,hc⟩ := col J hj (f ≫ R)
  let x := apex (f ≫ R) c
  let y := L.app (Opposite.op ⦋0⦌) x
  let a := SSet.const (X := pt) (ρ.η.app _ x)
  have s : a ≫ src C = SSet.const x := by
    unfold a; rw [← const_comp,Category.assoc,ρ.s,Category.comp_id]
  have t : a ≫ tgt C = SSet.const (R.app _ y) := by
    unfold a; rw [← const_comp,Category.assoc,ρ.t,const_comp]; rfl
  obtain ⟨v,l,r⟩ := Comparison.compose (SSet.const (X := pt) c.val.2)
    (a ≫ act (diagonal J C))
    (by rw [Reflect.barT,src,ev,show a ≫ evalAt C 1 0 = _ from s,const_comp])
  obtain ⟨d,e,k,m,es,et,eq⟩ := coneStep _ c _ a s t v l r
  obtain ⟨z,hz⟩ := liftCocone (ofLocalImage hi) f d y k
  subst d
  have hz : IsColimit f z := by
    apply (Reflect.bestIff _ _).mpr
    intro w
    apply Reflect.descend R (ofLocalImage hi).faithful
    change Reflect.Best (f ≫ R) (apex _ ((mapCocone f R).app _ z)) (R.app _ w)
      ((mapCocone f R).app _ z).val.2
    rw [k]
    exact Reflect.push ((Reflect.bestIff _ _).mp hc (R.app _ w)) (ρ.pre x _ (hi.1 w)) v l r m
  have hf := (imageCocone_iff _ _ _).mp (h J hj _ c hc)
  have he := mapColimit F _ _ _ hf e es et (by
    rw [eq,show readSimplex a = (ρ.unit x).edge by
      change _ = readSimplex (SSet.const x ≫ ρ.η)
      rw [const_comp]]
    exact (good_iff ((ρ.unit x).map F)).mpr (inv x))
  have h₁ : IsColimit (f ≫ R ≫ F) ((mapCocone f (R ≫ F)).app _ z) := by
    suffices (mapCocone f (R ≫ F)).app _ z =
        (mapCocone (f ≫ R) F).app _ ((mapCocone f R).app _ z) from by rw [this]; exact he
    apply Subtype.ext
    apply Prod.ext rfl
    change ((ihom Δ[1]).map ((ihom J).map (R ≫ F))).app _ z.val.2 = _
    rw [Functor.map_comp,Functor.map_comp]; rfl
  have : (Mot.cocones f).Quasicategory := pathsQuasi _ _
  have : (Mot.cocones (f ≫ R ≫ F)).Quasicategory := pathsQuasi _ _
  exact (imageCocone_iff _ _ _).mpr (Reflect.allInitial (mapCocone f (R ≫ F)) z b hz hb h₁)

section TwoStages
variable {U : Set (Arrow D)} {K : D ⟶ B} {I : B ⟶ D} {hj : LocalImage U I}
    (σ : Reflection K I hj) [C.Quasicategory] [D.Quasicategory] [B.Quasicategory]

def Respects (F : C ⟶ C) (L : C ⟶ B) : Prop :=
  ∀ a : Arrow C, Inverts {a} L → Inverts {a} (F ≫ L)

omit [C.Quasicategory] [B.Quasicategory] in
lemma Respects.apply {F : C ⟶ C} {P : C ⟶ B} (h : Respects F P)
    {x y : Vertex C} (a : Edge x y) (v : IsIso (homMk (a.map P))) :
    IsIso (homMk (a.map (F ≫ P))) := by
  rw [← good_iff] at v ⊢
  exact h a.edge (by rintro e rfl; exact v) _ rfl

include ρ σ in
lemma twoStagePreserves (cc : HasSmallColimits.{u+1,u} C) (cd : HasSmallColimits.{u+1,u} D)
    (hl : Preserves.{u+1,u} L) (hk : Preserves.{u+1,u} K)
    (F : C ⟶ C) (h : Preserves.{u+1,u} F) (w : Respects F (L ≫ K)) :
    Preserves.{u+1,u} ((I ≫ R) ≫ F ≫ L ≫ K) := by
  have h₁ := descendPreserves ρ cc (F ≫ L ≫ K) (presComp h (presComp hl hk)) (fun x =>
    w.apply (ρ.unit x) ((good_iff ((ρ.unit x).map (L ≫ K))).mp
      (good_map K ((good_iff ((ρ.unit x).map L)).mpr (unitInverted ρ x)))))
  exact descendPreserves σ cd (R ≫ F ≫ L ≫ K) h₁ (fun y =>
    w.apply ((σ.unit y).map R) ((localUnitMap ρ K (σ.unit y)).mpr (unitInverted σ y)))

omit [C.Quasicategory] in
lemma presId (X : SSet.{u+1}) : Preserves.{u+1,u} (𝟙 X) := by
  intro J hj f c hc
  have a : (ihom Δ[1]).map ((ihom J).map (𝟙 X)) = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
  refine ⟨c,⟨rfl,?_⟩,hc⟩
  rw [a]; rfl

include ρ σ in
lemma roundPres (cc : HasSmallColimits.{u+1,u} C) (cd : HasSmallColimits.{u+1,u} D)
    (hl : Preserves.{u+1,u} L) (hk : Preserves.{u+1,u} K) :
    Preserves.{u+1,u} ((I ≫ R) ≫ L ≫ K) := by
  have idR : Respects (𝟙 C) (L ≫ K) := by
    intro a ha
    rw [Category.id_comp]; exact ha
  have h := twoStagePreserves ρ σ cc cd hl hk (𝟙 C) (presId C) idR
  rw [Category.id_comp] at h
  exact h

include ρ σ in
lemma roundDetect (a : Arrow B) (ha : Good (((I ≫ R) ≫ L ≫ K).app _ a)) : Good a := by
  let b := Edge.mk' a
  have t := localUnitMap ρ K (b.map I)
  rw [← good_iff,← good_iff] at t
  have v := localUnitMap σ (𝟙 B) b
  rw [← good_iff,← good_iff,Category.comp_id] at v
  exact v.mp (t.mp ha)

include ρ σ in
lemma restrictPreserves (cc : HasSmallColimits.{u+1,u} C) (cd : HasSmallColimits.{u+1,u} D)
    (cb : HasSmallColimits.{u+1,u} B)
    (hl : Preserves.{u+1,u} L) (hk : Preserves.{u+1,u} K)
    (F : C ⟶ C) (G : B ⟶ B) (e : G ≫ I ≫ R = (I ≫ R) ≫ F)
    (h : Preserves.{u+1,u} F) (w : Respects F (L ≫ K)) :
    Preserves.{u+1,u} G := by
  apply presDetect cb G _ (roundPres ρ σ cc cd hl hk) (roundDetect ρ σ)
  rw [← Category.assoc G,e,Category.assoc]
  exact twoStagePreserves ρ σ cc cd hl hk F h w

include ρ σ in
lemma twoStageCartesian (cc : HasSmallColimits.{u+1,u} C) (cd : HasSmallColimits.{u+1,u} D)
    (cb : HasSmallColimits.{u+1,u} B)
    (hl : Preserves.{u+1,u} L) (hk : Preserves.{u+1,u} K)
    (m : C ⊗ C ⟶ C) (hm : Adj (diag C) m) (hs : Separate m)
    (hw : Stable (L ≫ K) m) : Cartesian B := by
  obtain ⟨n,hn,en⟩ := Reflection.restrictProduct ρ m hm
  obtain ⟨p,hp,ep⟩ := Reflection.restrictProduct σ n hn
  let J := I ≫ R
  have e : p ≫ J = (J ⊗ₘ J) ≫ m := by
    unfold J
    rw [← Category.assoc,ep,Category.assoc,en,← Category.assoc,MonoidalCategory.tensorHom_comp_tensorHom]
  have sep : Separate p := by
    intro x
    let y := J.app (Opposite.op ⦋0⦌) x
    constructor
    · apply restrictPreserves ρ σ cc cd cb hl hk (lift (SSet.const y) (𝟙 C) ≫ m) _ _
        (hs y).1 (fun a ha => (hw y a ha).1)
      rw [Category.assoc,show p ≫ I ≫ R = _ from e,← Category.assoc,← Category.assoc J]
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> simp [J,y]
    · apply restrictPreserves ρ σ cc cd cb hl hk (lift (𝟙 C) (SSet.const y) ≫ m) _ _
        (hs y).2 (fun a ha => (hw y a ha).2)
      rw [Category.assoc,show p ≫ I ≫ R = _ from e,← Category.assoc,← Category.assoc J]
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> simp [J,y]
  exact ⟨p,hp,sep,fun x => ⟨distributesOfPreserves (sep x).1,distributesOfPreserves (sep x).2⟩⟩
end TwoStages

theorem cartesian_conditional : Expected.cartesian.{u} := by
  intro k _ M p
  obtain ⟨_,q, _⟩ := M.ambient.1.1
  obtain ⟨_,r, _⟩ := M.nis.generated.1.1
  obtain ⟨_,s, _⟩ := M.line.generated.1.1
  obtain ⟨ρ⟩ := reflected M.nis.unit M.nis.full
  obtain ⟨σ⟩ := reflected M.line.unit M.line.full
  exact twoStageCartesian ρ σ M.ambient.1.2 M.nis.generated.1.2 M.line.generated.1.2
    M.nis.preserves M.line.preserves p.prod p.product p.separate p.stable

end GeoVolumeTwo.MotSmashDistribute

universe v8_closure_0bc4f030068fc117_u0
theorem _root_.«GeoVolumeTwo».«MotSmashDistribute».«cartesian» : _root_.«GeoVolumeTwo».«MotSmashDistribute».«Expected».«cartesian».{v8_closure_0bc4f030068fc117_u0} :=
  @_root_.«GeoVolumeTwo».«MotSmashDistribute».«cartesian_conditional».{v8_closure_0bc4f030068fc117_u0}
