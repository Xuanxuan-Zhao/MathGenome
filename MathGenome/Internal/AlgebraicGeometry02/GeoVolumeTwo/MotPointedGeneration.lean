import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedGeneration
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedSpanExpansion
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedProducts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedFreeCofiber
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedLoopRemoval
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompact
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSite
import Mathlib.CategoryTheory.Limits.Types.Pushouts

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedSpanExpansion
/-!
# Generation by free pointed representables

A section of a presheaf induces a map between its two diagrams of elements.
After localization and free pointing, the two colimit cocones still form
a triangle with the image of the section. To present the pointed object,
attach a cylinder along both ends of the smaller diagram. Its action factors
through zero. This leaves every vertex in the image of the free generators.

`Relation.Diagram.colimit` uses span expansion to identify the colimit of
this diagram with the cofiber of the free section. For presentability,
`Fat.colimits` constructs small colimits under a vertex and `Fat.preserves`
with `FilteredShape.extendSection` gives preservation of filtered colimits
by the forgetful functor. Thus free pointing preserves compact objects,
and finite subcomplexes of the presentations give compact generation.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
open GeoVolumeTwo.Mot.Based.FreeCofiber
  (arrowInitial identityInitial sectionEnds sectionExt degPre degStart degEnd monoLeft triple tripleEq)
open GeoVolumeTwo.MotYoneda.Pointed (trivialUnit)
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.Based.Generation
open GeoVolumeTwo Mot Motivic Relations MotSite SSet.HomotopyCategory
open MotMappingCore MotMappingCore.Pointwise Comparison MotKan Mot.MappingCore
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000


/- The full simplicial subset condition lifts families of edges with both
endpoints in the image. -/
section
variable {A C D : SSet.{v}}
lemma localMono {S : Set (Arrow C)} {R : D ⟶ C} (h : LocalImage S R) : Mono R := by
  constructor
  intro T a b eq
  exact (h.2 T (a ≫ R) (fun t => h.1 (a.app _ t))).unique rfl eq.symm

lemma pathEnds {x y : Vertex C} (a : A ⟶ mappingSpace x y) :
    atEnd 0 A ≫ uncurry (a ≫ forgetEndpoints _ _) = SSet.const x ∧
    atEnd 1 A ≫ uncurry (a ≫ forgetEndpoints _ _) = SSet.const y := by
  simpa only [SSet.comp_const, forgetEndpoints] using condition a

open Mot.MappingUniversal
def onMaps (R : D ⟶ C) (x y : Vertex D) :
    mappingSpace x y ⟶ mappingSpace (R.app _ x) (R.app _ y) :=
  restrictTo (forgetEndpoints x y ≫ act R)
    (by rw [src, ev, show forgetEndpoints x y ≫ evalAt D 1 0 = SSet.const x from
          by simpa only [Category.id_comp] using (mem (𝟙 (mappingSpace x y))).1,
        SSet.const_comp])
    (by rw [tgt, ev, show forgetEndpoints x y ≫ evalAt D 1 1 = SSet.const y from
          by simpa only [Category.id_comp] using (mem (𝟙 (mappingSpace x y))).2,
        SSet.const_comp])

lemma onMapsLeg (R : D ⟶ C) (x y : Vertex D) :
    onMaps R x y ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act R := rfl

lemma onMapsMono (R : D ⟶ C) [Mono R] (x y : Vertex D) : Mono (onMaps R x y) := by
  constructor
  intro T a b e
  apply mapExt
  apply uncurry_injective
  apply (cancel_mono R).mp
  have h := congrArg (· ≫ forgetEndpoints _ _) e
  rw [Category.assoc, Category.assoc, onMapsLeg, ← Category.assoc, ← Category.assoc b] at h
  rw [← uncurry_natural_right, ← uncurry_natural_right]
  exact congrArg uncurry h

lemma fullMaps {S : Set (Arrow C)} {R : D ⟶ C} (h : LocalImage S R)
    (x y : Vertex D) : IsIso (onMaps R x y) := by
  have := localMono h
  have := onMapsMono R x y
  let T := mappingSpace (R.app _ x) (R.app _ y)
  let g := uncurry (forgetEndpoints (R.app _ x) (R.app _ y))
  have ends := pathEnds (𝟙 T)
  rw [Category.id_comp] at ends
  have hg : ∀ z : Vertex (Δ[1] ⊗ T), Local S (g.app _ z) := by
    rintro ⟨i,t⟩
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases i
    · change Local S ((atEnd 0 T ≫ g).app _ t)
      rw [show atEnd 0 _ ≫ g = _ from ends.1, constVertex]
      exact h.1 _
    · change Local S ((atEnd 1 T ≫ g).app _ t)
      rw [show atEnd 1 _ ≫ g = _ from ends.2, constVertex]
      exact h.1 _
  obtain ⟨l, hl, _⟩ := h.2 _ g hg
  have w : atEnd 0 _ ≫ l = SSet.const x ∧ atEnd 1 _ ≫ l = SSet.const y := by
    constructor <;> apply (cancel_mono R).mp <;> rw [Category.assoc, hl, SSet.const_comp]
    · exact ends.1
    · exact ends.2
  let p : T ⟶ mappingSpace x y :=
    makePath (toUnit _) l (by rw [SSet.comp_const, SSet.comp_const]; exact w)
  have hp : p ≫ onMaps R x y = 𝟙 T := by
    apply mapExt
    rw [Category.assoc, onMapsLeg, ← Category.assoc, Category.id_comp]
    apply uncurry_injective
    change uncurry (curry l ≫ (ihom Δ[1]).map R) = g
    rw [uncurry_natural_right, uncurry_curry, hl]
  exact ⟨p, by rw [← cancel_mono (onMaps R x y), Category.assoc, hp, Category.comp_id,
    Category.id_comp], hp⟩

lemma weakIsoMap [A.KanComplex] [C.KanComplex] (e : A ⟶ C) [IsIso e] :
    WeakEquivalence e :=
  (weakIso _).mpr (anodyneIso _ (SSet.anodyneExtensions.of_isIso _))

lemma fullFaithful [D.Quasicategory] [C.Quasicategory] {S : Set (Arrow C)} {R : D ⟶ C}
    (h : LocalImage S R) : Mot.Yoneda.fullyFaithful R := by
  intro x y
  have := fullMaps h x y
  have := mappingKan x y
  have := mappingKan (R.app _ x) (R.app _ y)
  exact ⟨onMaps R x y, rfl, weakIsoMap _⟩

end

section
open MotMappingExistence Opposite
variable {A C D K : SSet.{u+1}}

def SmallDiagrams (C : SSet.{u+1}) : Prop :=
  ∀ (K : SSet.{u+1}), FunctorToTypes.Small.{u} K → ∀ x : Vertex K → Vertex C,
    Small.{u} {p : K ⟶ C // ∀ v : Vertex K, p.app _ v = x v}

lemma presheavesSmall {A : SSet.{u+1}} (ha : Small.{u} A.N) :
    SmallDiagrams (Yoneda.presheaves A) := by
  intro K hk x
  have h := smallLevels (K := A.op) (small_of_injective (SSet.N.opEquiv (X := A)).injective)
  have hs : FunctorToTypes.Small.{u} (A.op ⊗ K) := by
    intro m
    change Small.{u} (A.op.obj m × K.obj m)
    have := h m
    have := hk m
    infer_instance
  let o (v : Vertex (A.op ⊗ K)) := ((uncurry (𝟙 (Yoneda.presheaves A))).app _
    (v.1,x v.2)).ob 0
  have := smallMaps hs o
  let E := {p : A.op ⊗ K ⟶ Spaces.{u} // ∀ v : Vertex (A.op ⊗ K), (p.app _ v).ob 0 = o v}
  apply small_of_injective (f := fun p => (⟨uncurry p.val,?_⟩ : E))
  · intro a b e
    exact Subtype.ext (uncurry_injective (congrArg Subtype.val e))
  intro v
  change ((uncurry (𝟙 (Yoneda.presheaves A))).app _ (v.1,p.val.app _ v.2)).ob 0 = _
  rw [p.property]

lemma SmallDiagrams.ofMono (h : SmallDiagrams C) (i : D ⟶ C) [Mono i] :
    SmallDiagrams D := by
  intro K hk x
  have := h K hk (fun v => i.app _ (x v))
  apply small_of_injective (f := fun p => (⟨p.val ≫ i,fun v => congrArg (i.app _ ·)
    (p.property v)⟩ : {p : K ⟶ C // ∀ v : Vertex K, p.app _ v = i.app _ (x v)}))
  exact fun a b e => Subtype.ext ((cancel_mono i).mp (congrArg Subtype.val e))

lemma smallInterval (hk : FunctorToTypes.Small.{u} K) :
    FunctorToTypes.Small.{u} (Δ[1] ⊗ K) := by
  intro m
  change Small.{u} ((Δ[1] : SSet.{u+1}).obj m × K.obj m)
  have : Small.{u} ((Δ[1] : SSet.{u+1}).obj m) :=
    small_of_injective SSet.stdSimplex.objEquiv.injective
  have := hk m
  infer_instance

lemma arrowSmall (h : SmallDiagrams C) (hk : FunctorToTypes.Small.{u} K)
    (x y : Vertex K → Vertex C) :
    Small.{u} {p : K ⟶ Arr C // (∀ v : Vertex K, (p ≫ src _).app _ v = x v) ∧
      (∀ v : Vertex K, (p ≫ tgt _).app _ v = y v)} := by
  let o (v : Vertex (Δ[1] ⊗ K)) := if SSet.stdSimplex.obj₀Equiv v.1 = 0 then x v.2 else y v.2
  have := h _ (smallInterval hk) o
  apply small_of_injective (f := fun p => (⟨uncurry p.val,?_⟩ :
    {q : Δ[1] ⊗ K ⟶ C // ∀ v : Vertex (Δ[1] ⊗ K), q.app _ v = o v}))
  · intro a b e
    exact Subtype.ext (uncurry_injective (congrArg Subtype.val e))
  rintro ⟨i,v⟩
  obtain ⟨i,rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective i
  fin_cases i
  · change (atEnd 0 K ≫ uncurry p.val).app _ v = x v
    rw [end_uncurry]; exact p.property.1 v
  · change (atEnd 1 K ≫ uncurry p.val).app _ v = y v
    rw [end_uncurry]; exact p.property.2 v

open Mot.MappingUniversal

lemma SmallDiagrams.under (h : SmallDiagrams C) (t : Vertex C) :
    SmallDiagrams (Under t) := by
  intro K hk x
  let y (v : Vertex K) := (forget t).app _ (x v)
  have := arrowSmall h hk (fun _ => t) y
  let E := {p : K ⟶ Arr C // (∀ v : Vertex K, (p ≫ src _).app _ v = t) ∧
      (∀ v : Vertex K, (p ≫ tgt _).app _ v = y v)}
  apply small_of_injective (f := fun p => (⟨p.val ≫ sectionMap t,?_⟩ : E))
  · intro a b e
    have w : a.val ≫ sectionMap t = b.val ≫ sectionMap t := congrArg Subtype.val e
    apply Subtype.ext
    refine over_ext ?_ w
    have g := (endsOf a.val).2
    have k := (endsOf b.val).2
    rw [Category.comp_id] at g k
    exact g.symm.trans ((congrArg (· ≫ tgt C) w).trans k)
  have e := endsOf p.val
  rw [SSet.comp_const,Category.comp_id] at e
  constructor
  · intro v
    change ((p.val ≫ leg _ _) ≫ src _).app _ v = _
    rw [e.1,constVertex]
  · intro v
    change ((p.val ≫ leg _ _) ≫ tgt _).app _ v = _
    rw [e.2]
    exact congrArg ((forget t).app _ ·) (p.property v)

lemma SmallDiagrams.mappingLevels (h : SmallDiagrams C) (x y : Vertex C) :
    FunctorToTypes.Small.{u} (mappingSpace x y) := by
  intro n
  let J := SSet.stdSimplex.{u+1}.obj n.unop
  have hj : FunctorToTypes.Small.{u} J := fun m =>
    small_of_injective SSet.stdSimplex.objEquiv.injective
  have := arrowSmall h hj (fun _ => x) (fun _ => y)
  let E := {p : J ⟶ Arr C // (∀ v : Vertex J, (p ≫ src _).app _ v = x) ∧
      (∀ v : Vertex J, (p ≫ tgt _).app _ v = y)}
  suffices Small.{u} (J ⟶ mappingSpace x y) from
    small_of_injective SSet.yonedaEquiv.symm.injective
  apply small_of_injective (f := fun p => (⟨p ≫ forgetEndpoints x y,?_⟩ : E))
  · exact fun a b e => mapExt (congrArg Subtype.val e)
  constructor
  · intro v
    rw [(mem p).1,constVertex]
  · intro v
    rw [(mem p).2,constVertex]

lemma SmallDiagrams.mapping (h : SmallDiagrams C) (x y : Vertex C) :
    SmallMapping.{u+1,u} x y := by
  have hs := h.mappingLevels x y
  constructor
  · have := hs (op ⦋0⦌)
    exact small_of_surjective SSet.π₀.mk_surjective
  intro n p
  have := hs (op ⦋n+1⦌)
  have : Small.{u} (sphereRep (n+1) p) :=
    small_of_injective (f := fun z : sphereRep (n+1) p => SSet.yonedaEquiv z.val)
      (fun _ _ e => Subtype.ext (SSet.yonedaEquiv.injective e))
  exact small_of_surjective Quot.mk_surjective

end
lemma siteSmall (k : Type u) [Field k] : Small.{u} (B k).N := by
  have := (MotSite.smallSite k).2.1
  apply MotYoneda.smallN
  intro n
  change Small.{u} (Fin (n.unop.len + 1) ⥤ Site k)
  infer_instance

open MotYonedaFree MotMappingExistence Opposite

lemma motivicSmall {k : Type u} [Field k] (M : Model k) : SmallDiagrams (H M) := by
  have := localMono M.nis.full
  have := localMono M.line.full
  exact ((presheavesSmall (siteSmall k)).ofMono M.nis.R).ofMono M.line.R

lemma SmallDiagrams.image {A C : SSet.{u+1}} (h : SmallDiagrams C)
    (j : A ⟶ C) (ha : Small.{u} A.N) : Small.{u} (fullImage j : SSet).N := by
  have : Small.{u} (Vertex A) := smallLevels ha _
  apply MotYoneda.smallN
  intro n
  let J := SSet.stdSimplex.{u+1}.obj n.unop
  have hj := MotYoneda.smallDelta.{u} n.unop
  have : Small.{u} (Vertex J) := hj _
  let G := Set.range (j.app (op ⦋0⦌))
  have : Small.{u} G := by unfold G; infer_instance
  let E (v : Vertex J → G) := {p : J ⟶ C // ∀ t : Vertex J, p.app _ t = (v t).val}
  have : ∀ v, Small.{u} (E v) := fun v => h J hj _
  suffices Small.{u} (J ⟶ (fullImage j : SSet)) from
    small_of_injective SSet.yonedaEquiv.symm.injective
  have memG (x : Vertex (fullImage j : SSet)) : x.val ∈ G := by
    have e := x.property (𝟙 _)
    rwa [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at e
  let enc (p : J ⟶ (fullImage j : SSet)) : Σ v, E v :=
    ⟨fun t => ⟨(p.app _ t).val,memG _⟩,p ≫ (fullImage j).ι,fun _ => rfl⟩
  apply small_of_injective (f := enc)
  intro p q e
  apply (cancel_mono (fullImage j).ι).mp
  exact congrArg (fun z : Σ v, E v => z.2.val) e

section
variable {A C : SSet.{u+1}}
lemma imageDiagram {j : A ⟶ C} {K : SSet.{u+1}} (f : K ⟶ C)
    (hf : ∀ b : Vertex K, ∃ a : Vertex A, f.app _ b = j.app _ a) :
    ∃ g : K ⟶ (fullImage j : SSet), g ≫ (fullImage j).ι = f := by
  suffices s : SSet.Subcomplex.range f ≤ fullImage j from
    ⟨SSet.Subcomplex.lift f s,rfl⟩
  intro n x hx
  obtain ⟨z,rfl⟩ := hx
  intro a
  rw [← NatTrans.naturality_apply]
  obtain ⟨b,hb⟩ := hf (K.map a z)
  exact ⟨b,hb.symm⟩

lemma imageVertex (j : A ⟶ C) (x : Vertex (fullImage j : SSet)) :
    ∃ a : Vertex A, j.app _ a = x.val := by
  have e := x.property (𝟙 _)
  rwa [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at e
end
section
variable {A C D : SSet.{u+1}}
def Presented (j : A ⟶ C) (x : Vertex C) : Prop :=
  ∃ J : SSet.{u+1}, Small.{u} J.N ∧
    ∃ f : J ⟶ C, (∀ b : Vertex J, ∃ a : Vertex A, f.app _ b = j.app _ a) ∧
      ∃ c, IsColimit f c ∧ apex f c = x

lemma Presented.map {j : A ⟶ C} {x : Vertex C} (h : Presented j x)
    (p : C ⟶ D) (hp : Preserves.{u+1,u} p) : Presented (j ≫ p) (p.app _ x) := by
  obtain ⟨J,hJ,f,hf,c,hc,rfl⟩ := h
  obtain ⟨d,hd,hu⟩ := hp J hJ f c hc
  refine ⟨J,hJ,f ≫ p,?_,d,hu,hd.1⟩
  intro b
  obtain ⟨a,ha⟩ := hf b
  exact ⟨a,congrArg (p.app _ ·) ha⟩

open Mot.MappingUniversal Transport

/-- A pointed section determines a map between the two indexing
simplicial sets of elements over the same site. The triangle records
compatibility of the colimit legs, including higher simplices. -/
lemma elementsSection [C.Quasicategory] (j : A ⟶ C) {t : Vertex C}
    (p : Vertex (Under t)) :
    ∃ (i : elements j t ⟶ elements j p.val.1)
      (w : elements j t ⟶ Tri C),
      i ≫ objects j p.val.1 = objects j t ∧
      w ≫ edgeRestriction C 2 = arrows j t ∧
      w ≫ edgeRestriction C 0 = SSet.const p.val.2 ∧
      w ≫ edgeRestriction C 1 = i ≫ arrows j p.val.1 := by
  have e := endsOf (𝟙 (elements j t))
  rw [Category.id_comp,Category.id_comp,SSet.comp_const] at e
  have b := endsOf (SSet.const (X := elements j t) p)
  rw [SSet.const_comp,SSet.comp_const,Category.comp_id,SSet.const_comp p] at b
  obtain ⟨w,l,r⟩ := Comparison.compose (arrows j t) (SSet.const p.val.2) (e.2.trans b.1.symm)
  have s : (w ≫ edgeRestriction C 1) ≫ src C = objects j t ≫ j := by
    rw [(faceEnds w).1,l]; exact e.1
  have u : (w ≫ edgeRestriction C 1) ≫ tgt C = objects j t ≫ SSet.const p.val.1 := by
    rw [(faceEnds w).2.1,r,SSet.comp_const]; exact b.2
  exact ⟨pack _ _ s u,w,rfl,l,r,rfl⟩

lemma imagePresentation {j : A ⟶ C} {x : Vertex C} (h : Yoneda.dense.{u,u+1} j)
    [C.Quasicategory] (hs : Small.{u} (elements j x).N)
    {p : C ⟶ D} (hp : Preserves.{u+1,u} p) :
    ∃ c : Vertex (cocones ((objects j x ≫ j) ≫ p)),
      IsColimit _ c ∧ apex _ c = p.app _ x ∧ legs _ c = arrows j x ≫ act p := by
  obtain ⟨c,hx,hl,hc⟩ := Transport.canonicalDensity h x
  obtain ⟨d,hd,hu⟩ := hp _ hs _ c hc
  refine ⟨d,hu,hd.1.trans (congrArg (p.app _ ·) hx),?_⟩
  rw [Transport.legsImage hd,hl]

lemma preservesComp {p : A ⟶ C} {q : C ⟶ D}
    (hp : Preserves.{u+1,u} p) (hq : Preserves.{u+1,u} q) :
    Preserves.{u+1,u} (p ≫ q) := by
  intro J hJ f c hc
  obtain ⟨d,hd,hu⟩ := hp J hJ f c hc
  obtain ⟨e,he,hv⟩ := hq J hJ _ d hu
  refine ⟨e,⟨?_,?_⟩,hv⟩
  · rw [he.1,hd.1]; rfl
  · rw [he.2,hd.2,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]; rfl
end

open Mot.MappingUniversal Transport

lemma pointedExtension (pres : Expected.adjointPreserves.{u}) {k : Type u} [Field k]
    (M : Model k) {y : Vertex (H M)} {F : H M ⟶ Under y} (h : Adj F (forget y)) :
    PointwiseExtension M.j (localization M ≫ F) := by
  obtain ⟨_,qp,_⟩ := M.ambient.1.1
  obtain ⟨_,qh,_⟩ := M.line.generated.1.1
  have : (Under y).Quasicategory := pathsQuasi _ _
  have hp : Preserves.{u+1,u} (localization M ≫ F) :=
    preservesComp (preservesComp M.nis.preserves M.line.preserves) (pres h)
  have hd : Yoneda.dense.{u,u+1} M.j :=
    MotYoneda.density (B k) (siteSmall k) M.j M.yoneda M.faithful
  intro x
  obtain ⟨c,hc,hx,hl⟩ := imagePresentation hd (MotYoneda.smallComma (siteSmall k) M.j x) hp
  exact ⟨c,hx,hl,hc⟩

section
open MotMappingPointwise
variable {A C D : SSet.{u+1}}
-- Universal arrows for the two full local images.
lemma weakComp [A.KanComplex] [C.KanComplex] [D.KanComplex] {f : A ⟶ C} {g : C ⟶ D}
    (hf : WeakEquivalence f) (hg : WeakEquivalence g) : WeakEquivalence (f ≫ g) :=
  (weakIso _).mpr (((weakIso _).mp hf).comp ((weakIso _).mp hg))


open MotMappingPointwise

lemma nameComponent (η : A ⟶ Arr C) (x : Vertex A) :
    Named (SSet.yonedaEquiv.symm (component η x)) = η.app _ x := by
  let a := SSet.const (X := pt) (η.app _ x)
  change Named (SSet.yonedaEquiv.symm (readSimplex a)) = _
  rw [readSimplex, Equiv.symm_apply_apply, Named, name, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp, curry_uncurry]
  exact constVertex _ _

lemma comparison [C.Quasicategory] [D.Quasicategory] {R : D ⟶ C}
    (full : Mot.Yoneda.fullyFaithful R) {x : Vertex C} {y z : Vertex D}
    {a : Arrow C} (s : C.δ 1 a = x) (t : C.δ 0 a = R.app _ y)
    (h : Orthogonal a (R.app _ z)) :
    ∃ (e : mappingSpace y z ⟶ mappingSpace x (R.app _ z))
      (b : mappingSpace y z ⟶ Tri C),
      WeakEquivalence e ∧ b ≫ edgeRestriction C 2 = SSet.const (Named (SSet.yonedaEquiv.symm a)) ∧
      b ≫ edgeRestriction C 0 = forgetEndpoints _ _ ≫ act R ∧
      b ≫ edgeRestriction C 1 = e ≫ forgetEndpoints _ _ := by
  unfold Orthogonal CellTests.Orthogonal at h
  rw [s,t] at h
  obtain ⟨p, ⟨u, l, m, r⟩, hp⟩ := h
  obtain ⟨q, hq, hw⟩ := full y z
  have := mappingKan y z
  have := mappingKan (R.app _ y) (R.app _ z)
  have := mappingKan x (R.app _ z)
  exact ⟨q ≫ p, q ≫ u, weakComp hw hp, by rw [Category.assoc,l,SSet.comp_const],
    by rw [Category.assoc,m]; exact hq, by rw [Category.assoc,r,Category.assoc]⟩

lemma componentEnds (η : A ⟶ Arr C) (x : Vertex A) :
    C.δ 1 (component η x) = (src C).app _ (η.app _ x) ∧
    C.δ 0 (component η x) = (tgt C).app _ (η.app _ x) :=
  ⟨readEnd (SSet.const (η.app _ x)) _ 0 (SSet.const_comp _ _),
   readEnd (SSet.const (η.app _ x)) _ 1 (SSet.const_comp _ _)⟩

set_option maxHeartbeats 200000 in
lemma unitInitial [C.Quasicategory] [D.Quasicategory] {R : D ⟶ C}
    (full : Mot.Yoneda.fullyFaithful R) (x : Vertex C) (c : Vertex (paths (SSet.const x) R))
    (a : Arrow C) (l : C.δ 1 a = x) (r : C.δ 0 a = R.app _ (foot c))
    (e : Named (SSet.yonedaEquiv.symm a) = bar c)
    (ho : ∀ z : Vertex D, Orthogonal a (R.app _ z)) :
    ∀ d, Contractible (mappingSpace c d) := by
  apply arrowInitial R x c
  intro z
  have w := comparison (R := R) (x := x) (y := foot c) (z := z) (a := a) full l r (ho z)
  rw [e] at w
  exact w

set_option maxHeartbeats 200000 in
lemma unitVertex {C D : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory] {S : Set (Arrow C)}
    {R : D ⟶ C} (h : LocalImage S R) (η : C ⟶ Arr C) (x : Vertex C) (y : Vertex D)
    (s : (src C).app _ (η.app _ x) = x) (t : (tgt C).app _ (η.app _ x) = R.app _ y)
    (hu : ∀ z, Local S z → Orthogonal (component η x) z) :
    ∃ c : Vertex (paths (SSet.const x) R), c.val.1 = y ∧ c.val.2 = η.app _ x ∧ Initial c := by
  let c : Vertex (paths (SSet.const x) R) :=
    ⟨(y, η.app _ x), Prod.ext ((constVertex x y).trans s.symm) t.symm⟩
  exact ⟨c, rfl, rfl, unitInitial (fullFaithful h) x c (component η x)
    ((componentEnds η x).1.trans s) ((componentEnds η x).2.trans t)
    (nameComponent η x) (fun z => hu _ (h.1 z))⟩

lemma compAt (f : A ⟶ C) (g : C ⟶ D) (x : Vertex A) :
    (f ≫ g).app _ x = g.app _ (f.app _ x) := rfl

lemma unitEnds {L : C ⟶ D} {R : D ⟶ C} (η : C ⟶ Arr C)
    (hs : η ≫ evalAt C 1 0 = 𝟙 C) (ht : η ≫ evalAt C 1 1 = L ≫ R) (x : Vertex C) :
    (src C).app _ (η.app _ x) = x ∧ (tgt C).app _ (η.app _ x) = R.app _ (L.app _ x) := by
  unfold src tgt
  rw [← compAt,hs,← compAt η,ht,compAt L]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 200000 in
lemma adjunction {C D : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory] {S : Set (Arrow C)} {L : C ⟶ D}
    {R : D ⟶ C} (h : LocalImage S R) (u : UnitProperty S L R) : Adj L R := by
  obtain ⟨η, hs, ht, hu⟩ := u
  refine ⟨η, hs, ht, fun x => ?_⟩
  have w := unitEnds (L := L) (R := R) η hs ht x
  exact unitVertex h η x (L.app _ x) w.1 w.2 (hu x)

lemma counit [C.Quasicategory] [D.Quasicategory]
    {R : D ⟶ C} {L : C ⟶ D} (full : Mot.Yoneda.fullyFaithful R)
    (adj : Adj L R) (y : Vertex D) : Nonempty (mk (L.app _ (R.app _ y)) ≅ mk y) := by
  obtain ⟨_,_,_,u⟩ := adj
  obtain ⟨c,hc,_,ic⟩ := u (R.app _ y)
  obtain ⟨d,hd,id'⟩ := identityInitial full y
  have : (paths (SSet.const (R.app _ y)) R).Quasicategory := pathsQuasi _ _
  obtain ⟨p,_⟩ := obtainArrow (ic d)
  let e := p ≫ forgetEndpoints _ _
  have he := goodBetween 0 (x := c) (y := d) ic id' e (mem p).1 (mem p).2
  let a : SSet.Edge c d := ⟨readSimplex e,readEnd e c 0 (mem p).1,readEnd e d 1 (mem p).2⟩
  have : IsIso (homMk a) := (good_iff a).mp he
  let f := base (SSet.const (R.app _ y)) R
  have i : mk c.val.1 ≅ mk d.val.1 := (SSet.mapHomotopyCategory f).mapIso (asIso (homMk a))
  change d.val.1 = y at hd
  rw [hc,hd] at i
  exact ⟨i⟩
end

lemma stageCounit {C : SSet.{u+1}} [C.Quasicategory] {S : Set (Arrow C)}
    {G : Vertex C → Prop} (s : Stage C S G) (y : Vertex s.D) :
    Nonempty (mk (s.L.app _ (s.R.app _ y)) ≅ mk y) := by
  obtain ⟨_,q,_⟩ := s.generated.1.1
  exact counit (fullFaithful s.full) (adjunction s.full s.unit) y

section
variable {A C D : SSet.{u+1}}

/-- A presentation of an arrow by restricting a single diagram along a
map of indexing simplicial sets. Both cocones and their compatibility
are part of the data. -/
def PresentedArrow (j : A ⟶ D) (a b : Vertex D) (v : Vertex (Arr D)) : Prop :=
  ∃ (J K : SSet.{u+1}), Small.{u} J.N ∧ Small.{u} K.N ∧
    ∃ (i : J ⟶ K) (f : K ⟶ D),
      (∀ z : Vertex K, ∃ x : Vertex A, f.app _ z = j.app _ x) ∧
      ∃ (c : Vertex (cocones (i ≫ f))) (d : Vertex (cocones f)) (w : J ⟶ Tri D),
        IsColimit _ c ∧ IsColimit _ d ∧ apex _ c = a ∧ apex _ d = b ∧
        w ≫ edgeRestriction D 2 = legs _ c ∧
        w ≫ edgeRestriction D 0 = SSet.const v ∧
        w ≫ edgeRestriction D 1 = i ≫ legs _ d

lemma presentArrow [C.Quasicategory] {j : A ⟶ C} {G : C ⟶ D}
    (h : PointwiseExtension j G) (hs : ∀ x, Small.{u} (elements j x).N)
    {t : Vertex C} (p : Vertex (Under t)) :
    PresentedArrow (j ≫ G) (G.app _ t) (G.app _ p.val.1) ((act G).app _ p.val.2) := by
  obtain ⟨i,w,hi,hw,hu,hv⟩ := elementsSection j p
  obtain ⟨d,hd,ld,ud⟩ := h p.val.1
  let f := (objects j p.val.1 ≫ j) ≫ G
  have other : ∃ c : Vertex (cocones (i ≫ f)), IsColimit _ c ∧
      apex _ c = G.app _ t ∧ legs _ c = arrows j t ≫ act G := by
    unfold f
    rw [← Category.assoc,← Category.assoc,hi]
    obtain ⟨c,hc,lc,uc⟩ := h t
    exact ⟨c,uc,hc,lc⟩
  obtain ⟨c,uc,hc,lc⟩ := other
  refine ⟨_,_,hs t,hs _,i,f,fun z => ⟨(objects j p.val.1).app _ z,rfl⟩,
    c,d,w ≫ (ihom Δ[2]).map G,uc,ud,hc,hd,?_,?_,?_⟩
  · rw [Transport.postFace,hw,lc]
  · rw [Transport.postFace,hu,SSet.const_comp]
  · rw [Transport.postFace,hv,Category.assoc,ld]
end

lemma freeSection (pres : Expected.adjointPreserves.{u}) {k : Type u} [Field k]
    (M : Model k) {y : Vertex (H M)} {F : H M ⟶ Under y} (h : Adj F (forget y))
    {t : Vertex (P k)} (p : Vertex (Under t)) :
    let G := localization M ≫ F
    PresentedArrow (M.j ≫ G) (G.app _ t) (G.app _ p.val.1) ((act G).app _ p.val.2) := by
  obtain ⟨_,qp,_⟩ := M.ambient.1.1
  exact presentArrow (pointedExtension pres M h) (MotYoneda.smallComma (siteSmall k) M.j) p

section
open MotCompact
variable {A C D : SSet.{u+1}}

lemma Presented.transport [C.Quasicategory] {j : A ⟶ C} {x y : Vertex C}
    (h : Presented j x) (e : mk x ≅ mk y) : Presented j y := by
  obtain ⟨J,hJ,f,hf,c,hc,rfl⟩ := h
  exact ⟨J,hJ,f,hf,moveColimit f c hc y e⟩

lemma stageGenerates [C.Quasicategory] {S : Set (Arrow C)} {G : Vertex C → Prop}
    (s : Stage C S G) {j : A ⟶ C} (h : Generates j) : Generates (j ≫ s.L) := by
  obtain ⟨_,q,_⟩ := s.generated.1.1
  intro y
  obtain ⟨e⟩ := stageCounit s y
  exact Presented.transport (Presented.map (j := j) (x := s.R.app _ y)
    (h _) s.L s.preserves) e

end

section
open MotCompact CompactGeneration
variable {A C D : SSet.{u+1}}

/-- The finite subcomplex construction works in any quasicategory once
the indicated colimits exist. The vertices of the assembled diagram are
exactly the prescribed colimit apices. -/
lemma assembles [C.Quasicategory] : Assembles C := by
  intro K _ f c hc d hd
  obtain ⟨r,x,hx,hr,k⟩ := MotCompactAssembly.Assembly.optimal f d hd
  exact ⟨r,k,MotCompactAssembly.Compose.assembled f c hc r x hx hr⟩

lemma accessibleGenerators [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C)
    (hl : SmallDiagrams C) (ha : Small.{u} A.N) {j : A ⟶ C} (hj : Generates j) :
    Generated C (FiniteColimitOf (fullImage j).ι) := by
  let i := (fullImage j).ι
  obtain ⟨G,hs,hg,h⟩ := generatorsOnOriginalShapes (hl.image j ha) hc i
  refine ⟨G,hs,fun x _ y _ => hl.mapping x y,hg,?_⟩
  intro y
  obtain ⟨K,hK,f,hf,c,hu,rfl⟩ := hj y
  obtain ⟨g,rfl⟩ := imageDiagram f hf
  have localCol (a : Pieces K) :
      ∃ d : Vertex (cocones (a.val.ι ≫ g ≫ i)), IsColimit _ d ∧ apex _ d ∈ G := by
    have := a.property
    rw [← Category.assoc]
    exact h _ (a.val.ι ≫ g)
  choose d hd hm using localCol
  obtain ⟨r,hr,t,ht,he⟩ := assembles K hK (g ≫ i) c hu d hd
  refine ⟨_,nerveSmall (piecesSmall hK),piecesFiltered K,r,?_,t,ht,he⟩
  intro b
  rw [hr]
  exact hm _

lemma presentableOfGeneration [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C)
    (hl : SmallDiagrams C) (ha : Small.{u} A.N) {j : A ⟶ C} (hj : Generates j)
    (hk : ∀ a : Vertex A, Compact.{u+1,u} (j.app _ a)) : Presentable.{u+1,u} C := by
  have hg := accessibleGenerators hc hl ha hj
  refine (conclusionOfGenerated hc hg ?_).1
  apply finiteCompact MotFiltered.compactClosure hc
  intro b
  obtain ⟨a,e⟩ := imageVertex j b
  change Compact.{u+1,u} b.val
  rw [← e]
  exact hk a

lemma adjCompact [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} {U : D ⟶ C}
    (h : Adj F U) (hu : CompactGeneration.PreservesFiltered U)
    (x : Vertex C) (hx : Compact.{u+1,u} x) : Compact.{u+1,u} (F.app _ x) := by
  obtain ⟨η,_,_,he⟩ := h
  obtain ⟨c,hc,_,hi⟩ := he x
  rw [← hc]
  exact compactOfUniversal U c.val.1 x c.val.2
    (MotCompactAssembly.Compose.initialRep U x c hi) hu hx
end

variable {k : Type u} [Field k]

lemma localizedGenerates (M : Model k) : Generates (M.j ≫ localization M) := by
  obtain ⟨_,hp,_⟩ := M.ambient.1.1
  obtain ⟨_,hn,_⟩ := M.nis.generated.1.1
  have h : Generates M.j := by
    intro x
    obtain ⟨J,hJ,_,t,_,c,hx,_,hc⟩ :=
      MotYoneda.density (B k) (siteSmall k) M.j M.yoneda M.faithful x
    exact ⟨J,hJ,t ≫ first _ _ ≫ M.j,fun b => ⟨(t.app _ b).val.1,rfl⟩,c,hc,hx⟩
  unfold localization
  rw [← Category.assoc]
  exact stageGenerates M.line (stageGenerates M.nis h)

lemma freePresentation (pres : Expected.adjointPreserves.{u}) (M : Model k)
    {y : Vertex (H M)} {F : H M ⟶ Under y} (h : Adj F (forget y))
    (x : Vertex (H M)) :
    Presented (M.j ≫ localization M ≫ F) (F.app _ x) := by
  obtain ⟨_,q,_⟩ := M.line.generated.1.1
  have : (Under y).Quasicategory := pathsQuasi _ _
  rw [← Category.assoc]
  exact Presented.map (j := M.j ≫ localization M) (x := x) (localizedGenerates M x)
    F (pres h)

lemma pointedPresentable (M : Model k) {y : Vertex (H M)}
    {F : H M ⟶ Under y} (h : Adj F (forget y))
    (hc : HasSmallColimits.{u+1,u} (Under y))
    (hu : CompactGeneration.PreservesFiltered (forget y))
    (hg : Generates (M.j ≫ localization M ≫ F)) : Presentable.{u+1,u} (Under y) := by
  obtain ⟨_,q,_⟩ := M.line.generated.1.1
  have : (Under y).Quasicategory := pathsQuasi _ _
  apply presentableOfGeneration hc ((motivicSmall M).under y) (siteSmall k) hg
  intro a
  exact adjCompact h hu _ (M.line.compact _ (M.nis.compact _
    (MotCompact.compactByEvaluation CompactPoint.compactPoint (siteSmall k) M.j M.yoneda a)))


/-- To present all objects it suffices to present the reflections of
actual sections. Transport only the apex, keeping all diagram vertices. -/
lemma reflectPresentations {A C D : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory]
    {L : C ⟶ D} {R : D ⟶ C} (adj : Adj L R) (full : Yoneda.fullyFaithful R)
    {j : A ⟶ D} (h : ∀ x : Vertex C, Presented j (L.app _ x)) : Generates j := by
  intro y
  obtain ⟨e⟩ := counit full adj y
  exact (h (R.app _ y)).transport e

lemma pointedReduction (M : Model k) {t : Vertex (P k)} {y : Vertex (H M)}
    {L : Under t ⟶ Under y} {R : Under y ⟶ Under t} (adj : Adj L R)
    (full : Yoneda.fullyFaithful R)
    {F : H M ⟶ Under y} (h : Adj F (forget y))
    (hc : HasSmallColimits.{u+1,u} (Under y))
    (hu : CompactGeneration.PreservesFiltered (forget y))
    (hp : ∀ p : Vertex (Under t), Presented (M.j ≫ localization M ≫ F) (L.app _ p)) :
    Presentable.{u+1,u} (Under y) ∧ Generates (M.j ≫ localization M ≫ F) := by
  obtain ⟨_,qp,_⟩ := M.ambient.1.1
  obtain ⟨_,qh,_⟩ := M.line.generated.1.1
  have : (Under t).Quasicategory := pathsQuasi _ _
  have : (Under y).Quasicategory := pathsQuasi _ _
  have hg := reflectPresentations adj full hp
  exact ⟨pointedPresentable M h hc hu hg,hg⟩

end GeoVolumeTwo.Mot.Based.Generation

open scoped SSet.modelCategoryQuillen
namespace GeoVolumeTwo.Mot.Based.Generation
open GeoVolumeTwo Mot Mot.MappingCore Mot.MappingUniversal MotMappingCore MotMappingCore.Pointwise Comparison MotKan MotMappingPointwise
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
section
variable {A C : SSet.{v}}
lemma weakOfContractible [A.KanComplex] [C.KanComplex] (p : A ⟶ C)
    (ha : Contractible A) (hc : Contractible C) : WeakEquivalence p := by
  apply (weakIso _).mpr
  have l := trivialIso _ (trivialUnit ha)
  have r := trivialIso _ (trivialUnit hc)
  rw [show toUnit A = p ≫ toUnit C from SemiCartesianMonoidalCategory.toUnit_unique _ _] at l
  constructor
  · have h := l.1
    rwa [compZero, Function.Bijective.of_comp_iff' r.1] at h
  · intro n x
    have h := l.2 n x
    rwa [groupComp, Function.Bijective.of_comp_iff' (r.2 _ _)] at h

lemma contractibleMaps [C.KanComplex] (h : Contractible C) (x y : Vertex C) :
    Contractible (mappingSpace x y) := by
  have ha : Contractible (Arr C) := by
    intro n a
    obtain ⟨d, hd⟩ := h n (a ≫ src C)
    have := (MotKan.boundary _).mpr (endTrivial C 0) n
    let sq : CommSq a ∂Δ[n].ι (src C) d := ⟨hd.symm⟩
    exact ⟨sq.lift,sq.fac_left⟩
  have hp : Contractible (C ⊗ C) := by
    intro n a
    obtain ⟨b, hb⟩ := h n (a ≫ fst _ _)
    obtain ⟨d, hd⟩ := h n (a ≫ snd _ _)
    exact ⟨lift b d, CartesianMonoidalCategory.hom_ext _ _ hb hd⟩
  have : (C ⊗ C).KanComplex := productKan
  have : (Arr C).KanComplex := (exponentials.1 _ _)
  let p := ends (src C) (tgt C)
  have ht : Kan.Trivial p := (MotKan.equivalence _).mpr
    ⟨endsFibration C,weakOfContractible p ha hp⟩
  intro n a
  let b := ends (SSet.const (X := pt) x) (SSet.const y)
  have := (MotKan.boundary p).mpr ht n
  have sq : CommSq (a ≫ forgetEndpoints _ _) ∂Δ[n].ι p (toUnit _ ≫ b) := by
    constructor
    rw [← Category.assoc ∂Δ[n].ι]
    symm
    apply end_condition.mpr
    rw [SSet.comp_const,SSet.comp_const]
    exact pathEnds a
  exact ⟨pairOver (toUnit _) sq.lift sq.fac_right.symm,mapExt sq.fac_left⟩

section Zero
variable {C : SSet.{u+1}} [C.Quasicategory] {t : Vertex C}

def asMap (a : Vertex (Under t)) : Vertex (mappingSpace t (foot a)) :=
  ⟨(PUnit.unit, bar a), Prod.ext
    ((constVertex (A := pt) t PUnit.unit).trans
      ((constVertex t (foot a)).symm.trans (congrArg Prod.fst a.property)))
    ((constVertex (A := pt) (foot a) PUnit.unit).trans (congrArg Prod.snd a.property))⟩

lemma underTerminal (ht : Terminal t) (c : Vertex (Under t)) (hc : foot c = t) :
    Terminal c := by
  have := unitKan.{u+1}
  intro b n a
  let i := ∂Δ[n].ι
  let d := a ≫ forgetEndpoints b c
  let w := d ≫ act (sectionMap t)
  have l : w ≫ src (Arr C) = SSet.const (bar b) := by
    unfold w d
    rw [src,ev,(mem a).1,SSet.const_comp]; rfl
  have r : w ≫ tgt (Arr C) = SSet.const (bar c) := by
    unfold w d
    rw [tgt,ev,(mem a).2,SSet.const_comp]; rfl
  have tf : Terminal (foot c) := hc.symm ▸ ht
  obtain ⟨e,es,et,he⟩ := extendFixed (tf (foot b)) (d ≫ act (forget t))
    (by unfold d; rw [src,ev,(mem a).1,SSet.const_comp]; rfl)
    (by unfold d; rw [tgt,ev,(mem a).2,SSet.const_comp]; rfl)
  have := mappingKan t (foot c)
  have u : MotMappingPointwise.Universal 1 (asMap c) :=
    fun y => contractibleMaps (tf t) y _
  let p : (∂Δ[n] : SSet) ⟶ mappingSpace (foot (asMap b)) (foot (asMap c)) :=
    restrictTo (curry (toUnit _)) (by rw [src,← end_uncurry,uncurry_curry]
                                      exact SemiCartesianMonoidalCategory.toUnit_unique _ _)
      (by rw [tgt,← end_uncurry,uncurry_curry]
          exact SemiCartesianMonoidalCategory.toUnit_unique _ _)
  have L : w ≫ act (src C) = (p ≫ forgetEndpoints _ _) ≫ act (SSet.const t) := by
    refine (arrSides d).1.trans ?_
    apply uncurry_injective
    simp only [act,uncurry_natural_right,SSet.comp_const]
  have R : w ≫ act (tgt C) = i ≫ e := by
    refine (arrSides d).2.trans ?_
    exact he.symm
  obtain ⟨p',w',_,hw,hl,hr,hs,ht'⟩ :=
    edgeLim i (SSet.const (X := pt) t) (asMap c) u (asMap b) e es et p w L R l r
  have L' : w' ≫ act (src C) = e ≫ act (SSet.const (X := C) t) := by
    rw [hl]
    apply uncurry_injective
    simp only [act,uncurry_natural_right,SSet.comp_const]
  obtain ⟨v,hv,hw'⟩ := bundle (g := 𝟙 C) e w' L'
    (hr)
  have s : v ≫ src _ = SSet.const b := by
    apply over_ext
    · erw [src,← ev,hv,es,SSet.const_comp]; rfl
    · erw [src,← ev,hw',hs,SSet.const_comp]; rfl
  have z : v ≫ tgt _ = SSet.const c := by
    apply over_ext
    · erw [tgt,← ev,hv,et,SSet.const_comp]; rfl
    · erw [tgt,← ev,hw',ht',SSet.const_comp]; rfl
  refine ⟨restrictTo v s z,mapExt ?_⟩
  change i ≫ v = d
  apply arrExt
  · rw [Category.assoc,hv]; exact he
  · rw [Category.assoc,hw']; exact hw


theorem zeroObject (ht : Terminal t) :
    ∃ z : Vertex (Under t), Initial z ∧ Terminal z := by
  have h : Mot.Yoneda.fullyFaithful (𝟙 C) := by
    intro x y
    have := mappingKan x y
    refine ⟨𝟙 _, ?_, weakIsoMap (𝟙 _)⟩
    rw [(ihom Δ[1]).map_id C,Category.comp_id,Category.id_comp]
    rfl
  obtain ⟨c,hc,hi⟩ := identityInitial h t
  exact ⟨c,hi,underTerminal ht c hc⟩

end Zero
end

namespace Relation
open Limits
variable {J K C : SSet.{u+1}}

lemma arrowOfContractible [C.Quasicategory] (f g : J ⟶ C)
    (h : ∀ a b : Vertex J, Contractible (mappingSpace (f.app _ a) (g.app _ b))) :
    ∃ e : J ⟶ Arr C, e ≫ src _ = f ∧ e ≫ tgt _ = g := by
  have := unitKan.{u+1}
  have : SSet.InnerFibration (toUnit C) :=
    (SSet.quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).mp inferInstance
  have hl (a b : Vertex J) : Border.Local (toUnit C) (f.app _ a) (g.app _ b) := by
    intro T U e d s t _ _ _
    have : HasLiftingProperty U.ι (toUnit (mappingSpace (f.app _ a) (g.app _ b))) :=
      trivialUnit (h a b) _ (MorphismProperty.monomorphisms.infer_property _)
    have sq : CommSq (restrictTo e s t) U.ι (toUnit _) (toUnit T) :=
      ⟨SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
    refine ⟨_,(mem sq.lift).1,(mem sq.lift).2,?_,?_⟩
    · rw [← Category.assoc,sq.fac_left]; rfl
    · exact uncurry_injective (SemiCartesianMonoidalCategory.toUnit_unique _ _)
  obtain ⟨e,s,t,_⟩ := Border.relArrow (toUnit C) f g
    (SemiCartesianMonoidalCategory.toUnit_unique _ _) hl (initial.to J) (initial.to _)
    (initial.hom_ext _ _) (initial.hom_ext _ _) (initial.hom_ext _ _)
  exact ⟨e,s,t⟩

def ZeroAction (f : J ⟶ C) (e : J ⟶ Arr C) : Prop :=
  e ≫ src _ = f ∧ e ≫ tgt _ = f ∧
  ∃ (z : Vertex C) (w : J ⟶ Tri C), Initial z ∧ Terminal z ∧
    (w ≫ edgeRestriction C 2) ≫ tgt C = SSet.const z ∧ w ≫ edgeRestriction C 1 = e

lemma action [C.Quasicategory] {z : Vertex C} (hi : Initial z) (ht : Terminal z) (f : J ⟶ C) :
    ∃ e, ZeroAction f e := by
  obtain ⟨a,sa,ta⟩ := arrowOfContractible f (SSet.const z)
    (by intro x y; rw [constVertex]; exact ht _)
  obtain ⟨b,sb,tb⟩ := arrowOfContractible (SSet.const z) f
    (by intro x y; rw [constVertex]; exact hi _)
  obtain ⟨w,l,r⟩ := Comparison.compose a b (ta.trans sb.symm)
  exact ⟨_,by rw [(faceEnds w).1,l,sa],by rw [(faceEnds w).2.1,r,tb],
    z,w,hi,ht,by rw [l,ta],rfl⟩

abbrev rim (J : SSet.{u+1}) := ∂Δ[1].ι ▷ J
abbrev endsMap (i : J ⟶ K) := snd (∂Δ[1] : SSet) J ≫ i
abbrev shape (i : J ⟶ K) := pushout (endsMap i) (rim J)
abbrev includeBase (i : J ⟶ K) : K ⟶ shape i := pushout.inl _ _
abbrev loop (i : J ⟶ K) : Δ[1] ⊗ J ⟶ shape i := pushout.inr _ _

lemma casesShape (i : J ⟶ K) {m} (x : (shape i).obj m) :
    (∃ a, (includeBase i).app _ a = x) ∨ ∃ b, (loop i).app _ b = x :=
  Types.eq_or_eq_of_isPushout
    ((IsPushout.of_hasPushout (endsMap i) (rim J)).map
      ((evaluation _ (Type (u+1))).obj m)) x

lemma smallShape (i : J ⟶ K) (hj : Small.{u} J.N) (hk : Small.{u} K.N) :
    Small.{u} (shape i).N := by
  apply MotYoneda.smallN
  intro m
  have := MotMappingExistence.smallLevels hk m
  have := smallInterval (MotMappingExistence.smallLevels hj) m
  apply small_of_surjective (f := Sum.elim ((includeBase i).app m) ((loop i).app m))
  intro x
  rcases casesShape i x with ⟨a,rfl⟩ | ⟨b,rfl⟩
  · exact ⟨Sum.inl a,rfl⟩
  · exact ⟨Sum.inr b,rfl⟩

lemma glue (i : J ⟶ K) (f : K ⟶ C) (e : J ⟶ Arr C)
    (s : e ≫ src _ = i ≫ f) (t : e ≫ tgt _ = i ≫ f) :
    ∃ d : shape i ⟶ C, includeBase i ≫ d = f ∧ loop i ≫ d = uncurry e := by
  have h : endsMap i ≫ f = rim J ≫ uncurry e := by
    apply (cancel_epi (β_ J (∂Δ[1] : SSet)).hom).mp
    apply both_ext
    · exact ((end_uncurry e 0).trans s).symm
    · exact ((end_uncurry e 1).trans t).symm
  exact ⟨pushout.desc f (uncurry e) h,pushout.inl_desc _ _ _,pushout.inr_desc _ _ _⟩

lemma vertices (i : J ⟶ K) (x : Vertex (shape i)) :
    ∃ a : Vertex K, (includeBase i).app _ a = x := by
  rcases casesShape i x with h | ⟨⟨r,b⟩,rfl⟩
  · exact h
  obtain ⟨r,rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective r
  let v := ((ins J r ≫ (β_ _ _).hom).app _ b)
  exact ⟨i.app _ b,ConcreteCategory.congr_hom (NatTrans.congr_app
    ((IsPushout.of_hasPushout (endsMap i) (rim J)).w) (Opposite.op ⦋0⦌)) v⟩

variable {A : SSet.{u+1}}

/-- A diagram on the base K with a loop for every point in J and all
its higher coherences. The loop acts by a map through the zero object.
The pushout of indices has no new vertices. -/
structure Diagram (j : A ⟶ C) (a b : Vertex C) (v : Vertex (Arr C)) where
  J : SSet.{u+1}
  K : SSet.{u+1}
  smallJ : Small.{u} J.N
  smallK : Small.{u} K.N
  i : J ⟶ K
  f : K ⟶ C
  values : ∀ z : Vertex K, ∃ x : Vertex A, f.app _ z = j.app _ x
  c : Vertex (cocones (i ≫ f))
  d : Vertex (cocones f)
  w : J ⟶ Tri C
  firstColimit : IsColimit _ c
  secondColimit : IsColimit _ d
  firstApex : apex _ c = a
  secondApex : apex _ d = b
  triangle : w ≫ edgeRestriction C 2 = legs _ c ∧
    w ≫ edgeRestriction C 0 = SSet.const v ∧ w ≫ edgeRestriction C 1 = i ≫ legs _ d
  e : J ⟶ Arr C
  zero : ZeroAction (i ≫ f) e
  diagram : shape i ⟶ C
  baseEq : includeBase i ≫ diagram = f
  loopEq : loop i ≫ diagram = uncurry e

variable {j : A ⟶ C} {a b : Vertex C} {v : Vertex (Arr C)}

lemma construct [C.Quasicategory] {z : Vertex C} (hi : Initial z) (ht : Terminal z)
    (h : PresentedArrow j a b v) : Nonempty (Diagram j a b v) := by
  obtain ⟨J,K,hj,hk,i,f,hf,c,d,w,hc,hd,ha,hb,hw⟩ := h
  obtain ⟨e,he⟩ := action hi ht (i ≫ f)
  obtain ⟨g,hg,hl⟩ := glue i f e he.1 he.2.1
  exact ⟨⟨J,K,hj,hk,i,f,hf,c,d,w,hc,hd,ha,hb,hw,e,he,g,hg,hl⟩⟩

lemma Diagram.presents (r : Diagram j a b v) (x : Vertex C)
    (h : ∃ c, IsColimit r.diagram c ∧ apex _ c = x) : Presented j x := by
  refine ⟨_,smallShape r.i r.smallJ r.smallK,r.diagram,?_,h⟩
  intro t
  obtain ⟨s,rfl⟩ := vertices r.i t
  change ∃ a, (includeBase r.i ≫ r.diagram).app _ s = _
  rw [r.baseEq]
  exact r.values s
end Relation

open Motivic

lemma sectionDiagram (pres : Expected.adjointPreserves.{u}) {k : Type u} [Field k]
    (M : Model k) {y : Vertex (H M)} (hy : Terminal y)
    {F : H M ⟶ Under y} (h : Adj F (forget y))
    {t : Vertex (P k)} (p : Vertex (Under t)) :
    let G := localization M ≫ F
    Nonempty (Relation.Diagram (M.j ≫ G) (G.app _ t) (G.app _ p.val.1)
      ((act G).app _ p.val.2)) := by
  obtain ⟨_,qh,_⟩ := M.line.generated.1.1
  have : (Under y).Quasicategory := pathsQuasi _ _
  obtain ⟨z,hi,ht⟩ := zeroObject hy
  exact Relation.construct hi ht (freeSection pres M h p)


end GeoVolumeTwo.Mot.Based.Generation

namespace GeoVolumeTwo.Mot.Based.Generation.Fat
open GeoVolumeTwo Mot MappingCore MappingUniversal MotMappingCore MotMappingCore.Pointwise Comparison SSet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open MotMappingPointwise
variable {A B C D T U J K : SSet.{u+1}}

open MotMappingPointwise Border
/-- The fat cone on J collapses only the zero end. -/
abbrev cone (J : SSet.{u+1}) := Limits.pushout (toUnit J) (atEnd 0 J)
abbrev origin (J : SSet.{u+1}) : pt ⟶ cone J := Limits.pushout.inl _ _
abbrev barrel (J : SSet.{u+1}) : Δ[1] ⊗ J ⟶ cone J := Limits.pushout.inr _ _

lemma corner (J : SSet.{u+1}) :
    atEnd 0 J ≫ barrel J = toUnit J ≫ origin J := Limits.pushout.condition.symm

variable {t : Vertex C}
def spread (f : J ⟶ Under t) : cone J ⟶ C :=
  Limits.pushout.desc (SSet.const t) (uncurry (f ≫ sectionMap t))
    (by rw [comp_const,end_uncurry]; exact (sectionEnds f).1.symm)

lemma spreadOrigin (f : J ⟶ Under t) : origin J ≫ spread f = SSet.const t :=
  Limits.pushout.inl_desc _ _ _
lemma spreadBarrel (f : J ⟶ Under t) : barrel J ≫ spread f = uncurry (f ≫ sectionMap t) :=
  Limits.pushout.inr_desc _ _ _

lemma pushTensor (J T : SSet.{u+1}) :
    IsPushout (toUnit J ▷ T) (atEnd 0 J ▷ T) (origin J ▷ T) (barrel J ▷ T) :=
  (IsPushout.of_hasPushout (toUnit J) (atEnd 0 J)).map (tensorRight T)

lemma smallCone (h : Small.{u} J.N) : Small.{u} (cone J).N := by
  apply MotYoneda.smallN
  intro m
  have := MotMappingExistence.smallLevels h m
  have : Small.{u} ((Δ[1] ⊗ J : SSet).obj m) := by
    change Small.{u} ((Δ[1] : SSet.{u+1}).obj m × J.obj m)
    have := MotYoneda.smallDelta.{u} ⦋1⦌ m
    infer_instance
  have : Small.{u} (pt.{u+1}.obj m) := by change Small.{u} PUnit.{u+2}; infer_instance
  apply small_of_surjective (f := Sum.elim ((origin J).app m) ((barrel J).app m))
  intro x
  rcases Limits.Types.eq_or_eq_of_isPushout
    ((IsPushout.of_hasPushout (toUnit J) (atEnd 0 J)).map
    ((evaluation _ (Type (u+1))).obj m)) x with ⟨a,rfl⟩ | ⟨b,rfl⟩
  · exact ⟨Sum.inl a,rfl⟩
  · exact ⟨Sum.inr b,rfl⟩

variable {f : J ⟶ Under t}

abbrev pointing (f : J ⟶ Under t) (T : SSet.{u+1}) :=
  fst J T ≫ f ≫ sectionMap t
abbrev value (v : T ⟶ Arr C) (J : SSet.{u+1}) := snd J T ≫ v

def pin (a : T ⟶ cocones f) := (a ≫ tip f) ≫ sectionMap t
def boxP (a : T ⟶ cocones f) := arm a ≫ act (sectionMap t)

lemma pinPre (a : T ⟶ cocones f) (i : U ⟶ T) :
    pin (i ≫ a) = i ≫ pin a := by simp only [pin,Category.assoc]

lemma boxPPre (a : T ⟶ cocones f) (i : U ⟶ T) :
    boxP (i ≫ a) = (J ◁ i) ≫ boxP a := by rw [boxP,armPre,Category.assoc]; rfl

lemma pinSrc (a : T ⟶ cocones f) : pin a ≫ src C = SSet.const t :=
  (sectionEnds _).1

lemma pointedSides (a : T ⟶ cocones f) :
    boxP a ≫ src _ = pointing f T ∧
    boxP a ≫ tgt _ = value (pin a) J ∧
    boxP a ≫ act (src C) = still (SSet.const t) := by
  unfold boxP
  refine ⟨?_,?_,?_⟩
  · rw [src,ev,(armEnds a).1,Category.assoc]
  · rw [tgt,ev,(armEnds a).2,Category.assoc]; rfl
  · refine (arrSides (arm a)).1.trans ?_
    apply uncurry_injective
    rw [act,uncurry_natural_right,still,uncurry_curry,comp_const,comp_const]

lemma pointedExt {a b : T ⟶ cocones f} (v : pin a = pin b) (w : boxP a = boxP b) : a = b := by
  apply coneExt (sectionExt v)
  apply uncurry_injective
  apply sectionExt
  rw [← uncurry_natural_right,← uncurry_natural_right]
  exact congrArg uncurry w

lemma makePointed (v : T ⟶ Arr C) (vs : v ≫ src _ = SSet.const t)
    (w : J ⊗ T ⟶ Arr (Arr C)) (l : w ≫ src _ = pointing f T)
    (r : w ≫ tgt _ = value v J) (k : w ≫ act (src C) = still (SSet.const t)) :
    ∃ a : T ⟶ cocones f, pin a = v ∧ boxP a = w := by
  let z : T ⟶ Under t := pack (v ≫ tgt C) v (by rw [vs,comp_const]) (Category.comp_id _).symm
  let d := w ≫ act (tgt C)
  have s : w ≫ act (src C) = d ≫ act (SSet.const (X := C) t) := by
    rw [k]
    apply uncurry_injective
    rw [act,uncurry_natural_right,still,uncurry_curry,comp_const,comp_const]
  obtain ⟨e,_,he⟩ := bundle (g := 𝟙 C) d w s (by unfold act; rw [(ihom Δ[1]).map_id,Category.comp_id])
  obtain ⟨a,ha,hb⟩ := realize f z e
    (sectionExt (by erw [src,← ev,he,l,Category.assoc]))
    (sectionExt (by erw [tgt,← ev,he,r,Category.assoc]; rfl))
  exact ⟨a,by rw [pin,ha]; rfl,by rw [boxP,hb]; exact he⟩

abbrev root (J T : SSet.{u+1}) : T ⟶ cone J ⊗ T :=
  (λ_ T).inv ≫ (origin J ▷ T)

def pinF (a : T ⟶ cocones (spread f)) := root J T ≫ arm a

lemma getBox (a : T ⟶ cocones (spread f)) :
    ∃ w : J ⊗ T ⟶ Arr (Arr C), strip w = (barrel J ▷ T) ≫ arm a := by
  obtain ⟨w,h⟩ := swapSurj ((α_ _ _ _).inv ≫ (barrel J ▷ T) ≫ arm a)
  exact ⟨w,by rw [strip,h,Iso.hom_inv_id_assoc]⟩

def boxF (a : T ⟶ cocones (spread f)) := (getBox a).choose
lemma stripF (a : T ⟶ cocones (spread f)) :
    strip (boxF a) = (barrel J ▷ T) ≫ arm a := (getBox a).choose_spec

lemma boxFPre (a : T ⟶ cocones (spread f)) (i : U ⟶ T) :
    boxF (i ≫ a) = (J ◁ i) ≫ boxF a := by
  apply stripInj
  rw [stripF,armPre,stripPre,stripF]; rfl

lemma pinFPre (a : T ⟶ cocones (spread f)) (i : U ⟶ T) :
    pinF (i ≫ a) = i ≫ pinF a := by rw [pinF,armPre,pinF]; rfl

lemma pinFEnds (a : T ⟶ cocones (spread f)) :
    pinF a ≫ src _ = SSet.const t ∧ pinF a ≫ tgt _ = a ≫ tip (spread f) := by
  unfold pinF
  constructor
  · rw [Category.assoc,(armEnds a).1,← Category.assoc,
      show root J T ≫ fst _ _ = toUnit T ≫ origin J from rfl,Category.assoc,spreadOrigin,comp_const]
  · rw [Category.assoc,(armEnds a).2]; rfl

lemma fatSides (a : T ⟶ cocones (spread f)) :
    boxF a ≫ src _ = pointing f T ∧
    boxF a ≫ tgt _ = still (value (pinF a) J ≫ tgt C) ∧
    boxF a ≫ act (src C) = value (pinF a) J := by
  refine ⟨?_,?_,?_⟩
  · apply uncurry_injective
    apply (cancel_epi (α_ Δ[1] J T).hom).mp
    rw [src,← stripEnd,stripF,Category.assoc,(armEnds a).1,← Category.assoc,
      show (barrel J ▷ T) ≫ fst _ _ = fst _ _ ≫ barrel J from rfl,
      Category.assoc,spreadBarrel,pointing,uncurry_natural_left]; rfl
  · apply uncurry_injective
    apply (cancel_epi (α_ Δ[1] J T).hom).mp
    rw [tgt,← stripEnd,stripF,Category.assoc,(armEnds a).2,still,uncurry_curry,
      value,Category.assoc (snd J T),(pinFEnds a).2]; rfl
  · rw [src,← stripSide,stripF,← Category.assoc,← comp_whiskerRight,corner,comp_whiskerRight]
    rfl

lemma fatExt {a b : T ⟶ cocones (spread f)} (v : pinF a = pinF b) (w : boxF a = boxF b) :
    a = b := by
  apply coneExt
  · rw [← (pinFEnds a).2,← (pinFEnds b).2,v]
  apply (pushTensor J T).hom_ext
  · apply (cancel_epi (λ_ T).inv).mp
    exact v
  · rw [← stripF,← stripF,w]

lemma makeFat (v : T ⟶ Arr C) (vs : v ≫ src _ = SSet.const t)
    (w : J ⊗ T ⟶ Arr (Arr C)) (l : w ≫ src _ = pointing f T)
    (r : w ≫ tgt _ = still (value v J ≫ tgt C)) (k : w ≫ act (src C) = value v J) :
    ∃ a : T ⟶ cocones (spread f), pinF a = v ∧ boxF a = w := by
  have h : (toUnit J ▷ T) ≫ snd pt T ≫ v = (atEnd 0 J ▷ T) ≫ strip w := by
    rw [stripSide]; exact k.symm
  obtain ⟨e,he,hb⟩ := (pushTensor J T).exists_desc _ _ h
  have s : e ≫ src _ = fst _ _ ≫ spread f := by
    apply (pushTensor J T).hom_ext
    · rw [← Category.assoc,he,Category.assoc,vs,comp_const,← Category.assoc,
        show (origin J ▷ T) ≫ fst _ _ = fst _ _ ≫ origin J from rfl,
        Category.assoc,spreadOrigin,comp_const]
    · rw [← Category.assoc,hb,src,stripEnd,l,← Category.assoc ((barrel J) ▷ T),
        show (barrel J ▷ T) ≫ fst _ _ = fst _ _ ≫ barrel J from rfl,
        Category.assoc,spreadBarrel,pointing,uncurry_natural_left]; rfl
  have d : e ≫ tgt _ = snd _ _ ≫ v ≫ tgt C := by
    apply (pushTensor J T).hom_ext
    · rw [← Category.assoc,he]; rfl
    · rw [← Category.assoc,hb,tgt,stripEnd,r,still,uncurry_curry]; rfl
  obtain ⟨a,ha,ea⟩ := realize _ _ _ s d
  refine ⟨a,?_,stripInj ?_⟩
  · rw [pinF,ea,root,Category.assoc,he]; rfl
  · rw [stripF,ea,hb]

open MotYoneda.Pointed.Classifier.Transport
/- The faces opposite vertices 0 and 3 are degeneracies of the
pointing of the apex. The middle faces implement the two conventions
for the unused triangle of the square. -/
open Square
def FatData (a : T ⟶ cocones (spread f)) (w : J ⊗ T ⟶ Tet C) : Prop :=
  w ≫ side C 0 = deg 1 (value (pinF a) J) ∧
  w ≫ side C 1 = tri (boxF a) 1 ∧
  w ≫ side C 3 = deg 0 (value (pinF a) J)

def PointedData (b : T ⟶ cocones f) (w : J ⊗ T ⟶ Tet C) : Prop :=
  w ≫ side C 0 = deg 1 (value (pin b) J) ∧
  w ≫ side C 2 = tri (boxP b) 1 ∧
  w ≫ side C 3 = deg 0 (value (pin b) J)

def Match (a : T ⟶ cocones (spread f)) (b : T ⟶ cocones f) (w : J ⊗ T ⟶ Tet C) : Prop :=
  FatData a w ∧ PointedData b w ∧ pinF a = pin b ∧ tri (boxF a) 0 = tri (boxP b) 0

lemma valuePre (v : T ⟶ Arr C) (i : U ⟶ T) (J : SSet.{u+1}) :
    value (i ≫ v) J = (J ◁ i) ≫ value v J := rfl

lemma FatData.pre {a : T ⟶ cocones (spread f)} {w : J ⊗ T ⟶ Tet C}
    (h : FatData a w) (i : U ⟶ T) : FatData (i ≫ a) ((J ◁ i) ≫ w) := by
  unfold FatData
  rw [pinFPre,valuePre,degPre _ 1,degPre _ 0,boxFPre,triPre,Category.assoc,Category.assoc,
    Category.assoc,h.1,h.2.1,h.2.2]
  exact ⟨rfl,rfl,rfl⟩

lemma Match.pre {a : T ⟶ cocones (spread f)} {b : T ⟶ cocones f} {w : J ⊗ T ⟶ Tet C}
    (h : Match a b w) (i : U ⟶ T) : Match (i ≫ a) (i ≫ b) ((J ◁ i) ≫ w) := by
  obtain ⟨p,⟨s,r,t⟩,k,e⟩ := h
  refine ⟨p.pre i,?_,?_,?_⟩
  · unfold PointedData
    rw [pinPre,valuePre,degPre _ 1,degPre _ 0,boxPPre,triPre,Category.assoc,Category.assoc,
      Category.assoc,s,r,t]
    exact ⟨rfl,rfl,rfl⟩
  · rw [pinPre,pinFPre,k]
  · rw [boxPPre,boxFPre,triPre,triPre,e]

lemma Match.rightUnique {a : T ⟶ cocones (spread f)} {b b' : T ⟶ cocones f}
    {w : J ⊗ T ⟶ Tet C} (h : Match a b w) (k : Match a b' w) : b = b' :=
  pointedExt (h.2.2.1.symm.trans k.2.2.1) (Square.ext
    (h.2.2.2.symm.trans k.2.2.2) (h.2.1.2.1.symm.trans k.2.1.2.1))

lemma Match.leftUnique {a a' : T ⟶ cocones (spread f)} {b : T ⟶ cocones f}
    {w : J ⊗ T ⟶ Tet C} (h : Match a b w) (k : Match a' b w) : a = a' :=
  fatExt (h.2.2.1.trans k.2.2.1.symm) (Square.ext
    (h.2.2.2.trans k.2.2.2.symm) (h.1.2.1.symm.trans k.1.2.1))

lemma pointedOfFat {a : T ⟶ cocones (spread f)} {w : J ⊗ T ⟶ Tet C}
    (h : FatData a w) : ∃ b, Match a b w := by
  let d := w ≫ side C 2
  have h1 : (w ≫ side C 1) ≫ edgeRestriction C 1 = d ≫ edgeRestriction C 1 :=
    overlapSide w 1 2 (by decide)
  rw [h.2.1] at h1
  obtain ⟨m,hm,hn⟩ := Square.glue _ d ((seam (boxF a)).trans h1)
  have h0 : (w ≫ side C 0) ≫ edgeRestriction C 1 = d ≫ edgeRestriction C 0 :=
    overlapSide w 0 2 (by decide)
  have h2 : d ≫ edgeRestriction C 2 = (w ≫ side C 3) ≫ edgeRestriction C 2 :=
    overlapSide w 2 3 (by decide)
  have s : value (pinF a) J ≫ src C = SSet.const t := by
    rw [value,Category.assoc,(pinFEnds a).1,comp_const]
  obtain ⟨b,hb,eb⟩ := makePointed (f := f) _ (pinFEnds a).1 m
    (by rw [← bottom,hm,bottom,(fatSides a).1])
    (by rw [← Square.top,hn,← h0,h.1,degId 1 _ 1 (.inl rfl)])
    (by rw [← Square.left,hn,h2,h.2.2,degStart s])
  refine ⟨b,h,?_,hb.symm,by rw [eb,hm]⟩
  unfold PointedData
  rw [hb,eb,hn]
  exact ⟨h.1,rfl,h.2.2⟩

lemma fatOfPointed {b : T ⟶ cocones f} {w : J ⊗ T ⟶ Tet C}
    (h : PointedData b w) : ∃ a, Match a b w := by
  let d := w ≫ side C 1
  have h1 : d ≫ edgeRestriction C 1 = (w ≫ side C 2) ≫ edgeRestriction C 1 :=
    overlapSide w 1 2 (by decide)
  rw [h.2.1] at h1
  obtain ⟨m,hm,hn⟩ := Square.glue _ d ((seam (boxP b)).trans h1.symm)
  have h0 : (w ≫ side C 0) ≫ edgeRestriction C 0 = d ≫ edgeRestriction C 0 :=
    overlapSide w 0 1 (by decide)
  have h2 : d ≫ edgeRestriction C 2 = (w ≫ side C 3) ≫ edgeRestriction C 1 :=
    overlapSide w 1 3 (by decide)
  obtain ⟨a,ha,ea⟩ := makeFat (f := f) _ (pinSrc b) m
    (by rw [← bottom,hm,bottom,(pointedSides b).1])
    (by rw [← Square.top,hn,← h0,h.1,degEnd])
    (by rw [← Square.left,hn,h2,h.2.2,degId 0 _ 1 (.inr rfl)])
  refine ⟨a,?_,h,ha,by rw [ea,hm]⟩
  unfold FatData
  rw [ha,ea,hn]
  exact ⟨h.1,rfl,h.2.2⟩

lemma liftFat [C.Quasicategory] (i : U ⟶ T) [Mono i] (a : T ⟶ cocones (spread f))
    (w : J ⊗ U ⟶ Tet C) (h : FatData (i ≫ a) w) :
    ∃ z, FatData a z ∧ (J ◁ i) ≫ z = w := by
  unfold FatData at h
  rw [pinFPre,valuePre,degPre _ 1,degPre _ 0,boxFPre,triPre] at h
  have := monoLeft J i
  obtain ⟨z,u,v,r,k⟩ := liftMiddle (J ◁ i) w (deg 1 (value (pinF a) J))
    (tri (boxF a) 1) (deg 0 (value (pinF a) J))
    (by rw [degEnd,Square.top,(fatSides a).2.1])
    (by rw [degId 1 _ 2 (.inr rfl),degId 0 _ 0 (.inl rfl)])
    (by rw [Square.left,(fatSides a).2.2,degId 0 _ 1 (.inr rfl)]) h.1 h.2.1 h.2.2
  exact ⟨z,⟨u,v,r⟩,k⟩

lemma liftPointed [C.Quasicategory] (i : U ⟶ T) [Mono i] (b : T ⟶ cocones f)
    (w : J ⊗ U ⟶ Tet C) (h : PointedData (i ≫ b) w) :
    ∃ z, PointedData b z ∧ (J ◁ i) ≫ z = w := by
  unfold PointedData at h
  rw [pinPre,valuePre,degPre _ 1,degPre _ 0,boxPPre,triPre] at h
  have s : value (pin b) J ≫ src C = SSet.const t := by
    rw [value,Category.assoc,pinSrc,comp_const]
  have := monoLeft J i
  obtain ⟨z,u,v,r,k⟩ := liftOther (J ◁ i) w (deg 1 (value (pin b) J))
    (tri (boxP b) 1) (deg 0 (value (pin b) J))
    (by rw [degId 1 _ 1 (.inl rfl),Square.top,(pointedSides b).2.1])
    (by rw [degId 1 _ 2 (.inr rfl),degId 0 _ 0 (.inl rfl)])
    (by rw [Square.left,(pointedSides b).2.2,degStart s]) h.1 h.2.1 h.2.2
  exact ⟨z,⟨u,v,r⟩,k⟩

def horn (f : J ⟶ Under t) :=
  curry (triple (deg 1 (value (pinF (𝟙 (cocones (spread f)))) J))
    (tri (boxF (𝟙 (cocones (spread f)))) 1)
    (deg 0 (value (pinF (𝟙 (cocones (spread f)))) J)))

def restriction (J C : SSet.{u+1}) :=
  (ihom J).map (triple (side C 0) (side C 1) (side C 3))

lemma matchIff (a : T ⟶ cocones (spread f)) (w : T ⟶ Mapping J (Tet C)) :
    a ≫ horn f = w ≫ restriction J C ↔ FatData a (uncurry w) := by
  rw [← uncurry_injective.eq_iff,horn,restriction,uncurry_natural_left,uncurry_curry,
    uncurry_natural_right,eq_comm]
  have hv : (J ◁ a) ≫ value (pinF (𝟙 (cocones (spread f)))) J = value (pinF a) J := by
    rw [← valuePre,← pinFPre,Category.comp_id]
  have he : (J ◁ a) ≫ boxF (𝟙 (cocones (spread f))) = boxF a := by
    rw [← boxFPre,Category.comp_id]
  simp only [triple,comp_lift,← degPre,← triPre,hv,he]
  exact tripleEq

abbrev W (f : J ⟶ Under t) := fiberProduct (horn f) (restriction J C)
abbrev proj (f : J ⟶ Under t) : W f ⟶ cocones (spread f) := first _ _
abbrev tet (f : J ⟶ Under t) : W f ⟶ Mapping J (Tet C) := second _ _

lemma universalFat (f : J ⟶ Under t) : FatData (proj f) (uncurry (tet f)) := by
  apply (matchIff _ _).mp
  ext n x
  exact x.property

def toPointed (f : J ⟶ Under t) : W f ⟶ cocones f :=
  (pointedOfFat (universalFat f)).choose

lemma compatible (p : T ⟶ W f) :
    Match (p ≫ proj f) (p ≫ toPointed f) (uncurry (p ≫ tet f)) := by
  rw [uncurry_natural_left]
  exact (pointedOfFat (universalFat f)).choose_spec.pre p

lemma build {a : T ⟶ cocones (spread f)} {w : J ⊗ T ⟶ Tet C} (h : FatData a w) :
    ∃ p : T ⟶ W f, p ≫ proj f = a ∧ uncurry (p ≫ tet f) = w := by
  have m := (matchIff a (curry w)).mpr (by rw [uncurry_curry]; exact h)
  exact ⟨pairOver a (curry w) m,rfl,uncurry_curry w⟩

lemma Wext {p q : T ⟶ W f} (e : p ≫ proj f = q ≫ proj f)
    (w : uncurry (p ≫ tet f) = uncurry (q ≫ tet f)) : p = q :=
  over_ext e (uncurry_injective w)

lemma projTrivial [C.Quasicategory] (f : J ⟶ Under t) : Kan.Trivial (proj f) := by
  intro U T i hi
  have : Mono i := hi
  refine ⟨fun {p a} sq => ?_⟩
  have h := (compatible p).1
  rw [sq.w] at h
  obtain ⟨z,hz,k⟩ := liftFat i a _ h
  obtain ⟨g,hg,r⟩ := build hz
  refine ⟨⟨g,Wext ?_ ?_,hg⟩⟩
  · rw [Category.assoc,hg,sq.w]
  · rw [Category.assoc,uncurry_natural_left,r,k]

lemma pointedTrivial [C.Quasicategory] (f : J ⟶ Under t) : Kan.Trivial (toPointed f) := by
  intro U T i hi
  have : Mono i := hi
  refine ⟨fun {p b} sq => ?_⟩
  have h := (compatible p).2.1
  rw [sq.w] at h
  obtain ⟨z,hz,k⟩ := liftPointed i b _ h
  obtain ⟨a,ha⟩ := fatOfPointed hz
  obtain ⟨g,hg,r⟩ := build ha.1
  have eg : g ≫ toPointed f = b := by
    have q := compatible g
    rw [hg,r] at q
    exact q.rightUnique ha
  refine ⟨⟨g,?_,eg⟩⟩
  have ew : uncurry ((i ≫ g) ≫ tet f) = uncurry (p ≫ tet f) := by
    rw [Category.assoc,uncurry_natural_left,r,k]
  have q := compatible (i ≫ g)
  rw [ew,Category.assoc i g (toPointed f),eg,← sq.w] at q
  exact Wext (q.leftUnique (compatible p)) ew

theorem colimits [C.Quasicategory] (h : HasSmallColimits.{u+1,u} C)
    (t : Vertex C) : HasSmallColimits.{u+1,u} (Under t) := by
  intro J hj f
  obtain ⟨a,ha⟩ := h (cone J) (smallCone hj) (spread f)
  have : HasLiftingProperty (Limits.initial.to pt.{u+1}) (proj f) :=
    projTrivial f _ (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Limits.initial.to _) (Limits.initial.to pt.{u+1}) (proj f) (SSet.const a) :=
    ⟨Limits.initial.hom_ext _ _⟩
  let x : Vertex (W f) := sq.lift.app _ PUnit.unit
  have ex : (proj f).app _ x = a := by
    change (sq.lift ≫ proj f).app _ PUnit.unit = _
    rw [sq.fac_right,MappingUniversal.constVertex]
  have hx : Initial x := initialLift (proj f) (projTrivial f) (by rw [ex]; exact ha)
  exact ⟨_,initialDown (toPointed f) (pointedTrivial f) hx⟩

end GeoVolumeTwo.Mot.Based.Generation.Fat

namespace GeoVolumeTwo.Mot.Based.Generation.Fat
open GeoVolumeTwo Mot MappingCore MappingUniversal MotMappingCore MotMappingCore.Pointwise Comparison SSet
open MotMappingPointwise Border Square
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {C T U J : SSet.{u+1}} {t : Vertex C} {f : J ⟶ Under t}

lemma forgetArm (a : T ⟶ cocones f) :
    arm (a ≫ mapCocone f (forget t)) = boxP a ≫ act (tgt C) := by
  have e : (a ≫ mapCocone f (forget t)) ≫ leg _ _ =
      (a ≫ leg _ _) ≫ act ((ihom J).map (forget t)) := rfl
  rw [arm,e,swapRight,boxP,(arrSides (arm a)).2]
  unfold act
  rw [(ihom Δ[1]).map_id,Category.comp_id]
  rfl

def ExtendSection (J : SSet.{u+1}) (t : Vertex C) : Prop :=
  ∀ {U T : SSet.{u+1}} (i : U ⟶ T) [Mono i] (z : T ⟶ C)
    (e : J ⊗ T ⟶ Arr C) (v : U ⟶ Arr C) (w : J ⊗ U ⟶ Tri C),
    e ≫ src _ = SSet.const t → e ≫ tgt _ = snd J T ≫ z →
    v ≫ src _ = SSet.const t → v ≫ tgt _ = i ≫ z →
    w ≫ edgeRestriction C 2 = still (SSet.const t) →
    w ≫ edgeRestriction C 1 = (J ◁ i) ≫ e →
    w ≫ edgeRestriction C 0 = value v J →
    ∃ (b : T ⟶ Arr C) (r : J ⊗ T ⟶ Tri C),
      b ≫ src _ = SSet.const t ∧ b ≫ tgt _ = z ∧
      r ≫ edgeRestriction C 2 = still (SSet.const t) ∧
      r ≫ edgeRestriction C 1 = e ∧ r ≫ edgeRestriction C 0 = value b J ∧
      i ≫ b = v ∧ (J ◁ i) ≫ r = w

lemma forgetTrivial [C.Quasicategory] (h : ExtendSection J t) (f : J ⟶ Under t) :
    Kan.Trivial (mapCocone f (forget t)) := by
  intro U T i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  have := monoLeft J i
  obtain ⟨q,l,r,k⟩ := liftSpine (J ◁ i) (pointing f T) (arm b) (tri (boxP a) 0)
    (by rw [pointing,Category.assoc,(sectionEnds f).2,(armEnds b).1])
    (by rw [bottom,(pointedSides a).1]; rfl)
    (by rw [Square.right,← forgetArm,sq.w,armPre])
  obtain ⟨v,w,s,d,m,n,o,p,g⟩ := h i (b ≫ tip _) (q ≫ edgeRestriction C 1) (pin a)
    (tri (boxP a) 1)
    (by rw [(faceEnds q).1,l,pointing,Category.assoc,(sectionEnds f).1,comp_const])
    (by rw [(faceEnds q).2.1,r,(armEnds b).2])
    (pinSrc a)
    (by rw [pin,(sectionEnds _).2,← Category.assoc i b,sq.w.symm]; rfl)
    (by rw [Square.left,(pointedSides a).2.2])
    (by rw [← Category.assoc,k,seam])
    (by rw [Square.top,(pointedSides a).2.1])
  obtain ⟨x,hx,hy⟩ := Square.glue q w n.symm
  obtain ⟨c,hc,hd⟩ := makePointed (f := f) v s x
    (by rw [← bottom,hx,l]) (by rw [← Square.top,hy,o]) (by rw [← Square.left,hy,m])
  refine ⟨⟨c,pointedExt ?_ ?_,coneExt ?_ ?_⟩⟩
  · rw [pinPre,hc,p]
  · rw [boxPPre,hd]
    exact Square.ext (by rw [triPre,hx,k]) (by rw [triPre,hy,g])
  · rw [← hc,pin,(sectionEnds _).2] at d
    exact d
  · rw [forgetArm,hd,← Square.right,hx,r]

lemma preserves [C.Quasicategory]
    (h : ∀ J : SSet.{u+1}, Small.{u} J.N → FilteredAt Cardinal.aleph0.{u} J → ExtendSection J t) :
    CompactGeneration.PreservesFiltered (forget t) := by
  intro J hj hJ f c hc
  exact (imageCocone_iff _ _ _).mpr (initialDown _ (forgetTrivial (h J hj hJ) f) hc)

end GeoVolumeTwo.Mot.Based.Generation.Fat

namespace GeoVolumeTwo.Mot.Based.Generation.FilteredShape
open GeoVolumeTwo Mot MotKan MotMappingCore Mot.MappingUniversal SSet
open Limits HomotopicalAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {J A B E Y : SSet.{v}}

abbrev Parts (J : SSet.{v}) := {S : J.Subcomplex // SSet.Finite S}

def emptyPart (J : SSet.{v}) : Parts J :=
  ⟨⊥,by
    have h := (finite_iSup_iff (fun _ : Empty => (⊥ : J.Subcomplex))).mpr (by intro i; cases i)
    simpa using h⟩

def bothParts (a b : Parts J) : Parts J :=
  ⟨a.val ⊔ b.val,by
    rw [sup_eq_iSup,finite_iSup_iff]
    rintro (_|_)
    · exact b.property
    · exact a.property⟩

lemma directed (J : SSet.{v}) : IsFiltered (Parts J) := by
  let : Nonempty (Parts J) := ⟨emptyPart J⟩
  let : IsDirectedOrder (Parts J) := ⟨fun a b => ⟨bothParts a b,
    show a.val ≤ a.val ⊔ b.val from le_sup_left,
    show b.val ≤ a.val ⊔ b.val from le_sup_right⟩⟩
  infer_instance

def system (J : SSet.{v}) : Parts J ⥤ SSet.{v} where
  obj i := i.val
  map f := Subcomplex.homOfLE (leOfHom f)

def unionCocone (J : SSet.{v}) : Cocone (system J) where
  pt := J
  ι := { app := fun i => i.val.ι }

lemma cover {m} (x : J.obj m) : ∃ i : Parts J, x ∈ i.val.obj m := by
  obtain ⟨n⟩ := m
  obtain ⟨n⟩ := n
  exact ⟨⟨Subcomplex.ofSimplex x,inferInstance⟩,Subcomplex.mem_ofSimplex_obj _⟩

def unionColimit (J : SSet.{v}) : Limits.IsColimit (unionCocone J) := by
  have glue (d : Cocone (system J)) :
      ∃ g : J ⟶ d.pt, ∀ i : Parts J, i.val.ι ≫ g = d.ι.app i := by
    let a (m) (x : J.obj m) := (d.ι.app (cover x).choose).app m ⟨x,(cover x).choose_spec⟩
    have eq (i : Parts J) (m) (x : J.obj m) (hx : x ∈ i.val.obj m) :
        a m x = (d.ι.app i).app m ⟨x,hx⟩ := by
      let j := (cover x).choose
      let k := bothParts i j
      let f : i ⟶ k := homOfLE (show i.val ≤ i.val ⊔ j.val from le_sup_left)
      let g : j ⟶ k := homOfLE (show j.val ≤ i.val ⊔ j.val from le_sup_right)
      unfold a
      rw [← d.w f,← d.w g]; rfl
    refine ⟨{app := fun m => ↾(a m), naturality := ?_},?_⟩
    · intro m n f
      apply ConcreteCategory.hom_ext
      intro x
      change a n (J.map f x) = d.pt.map f (a m x)
      let i := (cover x).choose
      have hx := (cover x).choose_spec
      rw [eq i _ x hx,eq i _ _ (i.val.map f hx)]
      exact ConcreteCategory.congr_hom ((d.ι.app i).naturality f) ⟨x,hx⟩
    · intro i
      ext m x
      exact eq i m x.val x.property
  refine ⟨fun d => (glue d).choose,fun d => (glue d).choose_spec,?_⟩
  intro d g e
  ext m x
  obtain ⟨i,hx⟩ := cover x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app ((e i).trans
    ((glue d).choose_spec i).symm) m) ⟨x,hx⟩

lemma slide [Y.KanComplex] {n : ℕ} (H : (∂Δ[n] : SSet) ⊗ Δ[1] ⟶ Y)
    (a : Δ[n] ⟶ Y) (ha : ι₁ ≫ H = ∂Δ[n].ι ≫ a) :
    ∃ b : Δ[n] ⟶ Y, ∂Δ[n].ι ≫ b = ι₀ ≫ H := by
  obtain ⟨K,_,e⟩ := extendHomotopy ∂Δ[n].ι a H ha
  exact ⟨ι₀ ≫ K,by rw [← ι₀_comp_assoc,e]⟩

lemma compareOver [Y.KanComplex] (q : J ⟶ Y) (hq : anodyneExtensions q)
    (ht : Kan.Trivial (toUnit Y)) (j : (𝟙_ SSet.{v}) ⟶ J)
    (p : E ⟶ B) [Fibration p] [B.KanComplex]
    (a b : J ⟶ E) (w : a ≫ p = b ≫ p) (e : j ≫ a = j ≫ b) :
    ∃ H : J ⊗ Δ[1] ⟶ E, ι₀ ≫ H = a ∧ ι₁ ≫ H = b ∧
      H ≫ p = fst _ _ ≫ a ≫ p := by
  obtain ⟨z,hz⟩ := extendKan q hq (a ≫ p)
  have : HasLiftingProperty q p := hq _ ((HomotopicalAlgebra.fibration_iff _).mp inferInstance)
  have sa : CommSq a q p z := ⟨hz.symm⟩
  have sb : CommSq b q p z := ⟨w.symm.trans hz.symm⟩
  have hi := MotMappingExistence.sectionAnodyne _ ht (j ≫ q)
    (SemiCartesianMonoidalCategory.toUnit_unique _ _)
  let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) (j ≫ q) ∂Δ[1].ι
  have : HasLiftingProperty t.ι p :=
    anodyneExtensions_pushoutObjObjι' t hi _ ((HomotopicalAlgebra.fibration_iff _).mp inferInstance)
  obtain ⟨K,l,r,_,k⟩ := relativePath (j ≫ q) p t sa.lift sb.lift (j ≫ a)
    (fst _ _ ≫ z) (by rw [Category.assoc,sa.fac_left]) (by rw [Category.assoc,sb.fac_left,e])
    (by rw [sa.fac_right]; rfl) (by rw [sb.fac_right]; rfl)
    (by rw [Category.assoc,← hz]; rfl)
  exact ⟨(q ▷ _) ≫ K,by rw [ι₀_comp_assoc,l,sa.fac_left],by rw [ι₁_comp_assoc,r,sb.fac_left],
    by rw [Category.assoc,k,← hz]; rfl⟩

lemma descendNull [Y.KanComplex] (i : A ⟶ B) (hi : anodyneExtensions i)
    (d : B ⟶ Y) (x : Vertex Y) (H : A ⊗ Δ[1] ⟶ Y)
    (h₀ : ι₀ ≫ H = i ≫ d) (h₁ : ι₁ ≫ H = SSet.const x) :
    ∃ K : B ⊗ Δ[1] ⟶ Y, ι₀ ≫ K = d ∧ ι₁ ≫ K = SSet.const x := by
  let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i ∂Δ[1].ι
  have w : (i ▷ (∂Δ[1] : SSet)) ≫ both d (SSet.const x) = A ◁ ∂Δ[1].ι ≫ H := by
    apply both_ext
    · exact h₀.symm
    · exact (SSet.comp_const i x).trans h₁.symm
  obtain ⟨K,hK⟩ := extendKan t.ι (anodyneExtensions_pushoutObjObjι' t hi)
    (t.isPushout.desc _ _ w)
  have l : B ◁ ∂Δ[1].ι ≫ K = both d (SSet.const x) := by
    change ((curriedTensor SSet).obj B).map _ ≫ _ = _
    rw [← t.inl_ι,Category.assoc,hK,t.isPushout.inl_desc]
  exact ⟨K,congrArg (ins B 0 ≫ ·) l,congrArg (ins B 1 ≫ ·) l⟩

lemma filteredPoint {J : SSet.{u+1}} (h : FilteredAt Cardinal.aleph0.{u} J)
    (i : Parts J) : Nonempty (Vertex (cocones i.val.ι)) := by
  have := i.property
  exact h.2 _ (hasCardinalLT_of_finite _ _ le_rfl) _

/-- A finite boundary in a Kan replacement can be moved into the replacement of a finite subcomplex. A cone contracts its image in the ambient replacement. -/
lemma trivialReplacement {J Y : SSet.{u+1}} [Y.KanComplex]
    (h : FilteredAt Cardinal.aleph0.{u} J) (q : J ⟶ Y) (hq : anodyneExtensions q) :
    Kan.Trivial (toUnit Y) := by
  have := directed J
  obtain ⟨R,η,hr⟩ := replacement.{u+1}
  obtain ⟨a,b,H,_,l,h₀,h₁,_⟩ := MotFiltered.Strict.comparison (unionColimit J) q hq R η
    (fun X => ⟨(hr X).1,(hr X).2.1⟩)
  apply (MotKan.boundary _).mp
  intro n
  refine ⟨fun {d _} _ => ?_⟩
  obtain ⟨i,x,hx⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (colimit.isColimit (system J ⋙ R)) (d ≫ a)
  obtain ⟨c⟩ := filteredPoint h i
  have h0 := MotFiltered.legSide c 0 i.val.ι (congrArg Prod.fst c.property).symm
  have h1 := MotFiltered.legSide c 1 (SSet.const (X := i.val.toSSet) (apex i.val.ι c))
    ((show (evalAt _ 1 1).app _ c.val.2 = (diagonal _ _).app _ c.val.1 from
      (congrArg Prod.snd c.property).symm).trans (diagonalNamed _ _))
  let F := (β_ i.val.toSSet (Δ[1] : SSet.{u+1})).hom ≫ uncurry (legs i.val.ι c) ≫ q
  obtain ⟨K,k₀,k₁⟩ := descendNull (η.app ((system J).obj i)) (hr _).1
    (colimit.ι (system J ⋙ R) i ≫ b) (q.app _ (apex i.val.ι c)) F
    (by rw [l]; exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) h0))
    (by exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) h1).trans (const_comp _ _)))
  obtain ⟨e,he⟩ := slide ((x ▷ _) ≫ K) (SSet.const (q.app _ (apex i.val.ι c)))
    (by rw [ι₁_comp_assoc,k₁,comp_const,comp_const])
  change x ≫ colimit.ι (system J ⋙ R) i = d ≫ a at hx
  rw [ι₀_comp_assoc,k₀,← Category.assoc,hx,Category.assoc] at he
  obtain ⟨g,hg⟩ := slide ((d ▷ _) ≫ H) e (by rw [ι₁_comp_assoc,h₁,he])
  rw [ι₀_comp_assoc,h₀,Category.comp_id] at hg
  exact ⟨⟨g,hg,SemiCartesianMonoidalCategory.toUnit_unique _ _⟩⟩

open MotMappingPointwise Border MotMappingCore.Pointwise Comparison Mot.MappingCore
variable {C T U K : SSet.{v}} {x y : T ⟶ C}

def view (a : J ⟶ mappingSpace (Named x) (Named y)) : J ⊗ T ⟶ Arr C :=
  (β_ J T).hom ≫ Border.swap (a ≫ forgetEndpoints _ _)

lemma viewPre (a : J ⟶ mappingSpace (Named x) (Named y)) (i : K ⟶ J) :
    view (i ≫ a) = (i ▷ T) ≫ view a := by
  rw [view,Category.assoc,swapLeft,view]; rfl

lemma viewEnd (a : J ⟶ mappingSpace (Named x) (Named y)) :
    view a ≫ src _ = snd J T ≫ x ∧ view a ≫ tgt _ = snd J T ≫ y := by
  constructor
  · rw [view,Category.assoc,src,swapEnd,(mem a).1,constName,Mot.name,uncurry_natural_left,uncurry_curry]; rfl
  · rw [view,Category.assoc,tgt,swapEnd,(mem a).2,constName,Mot.name,uncurry_natural_left,uncurry_curry]; rfl

lemma viewSurj (e : J ⊗ T ⟶ Arr C) (s : e ≫ src _ = snd J T ≫ x)
    (d : e ≫ tgt _ = snd J T ≫ y) :
    ∃ a : J ⟶ mappingSpace (Named x) (Named y), view a = e := by
  obtain ⟨g,hg⟩ := swapSurj ((β_ J T).inv ≫ e)
  have l : g ≫ src _ = SSet.const (Named x) := by
    apply uncurry_injective
    rw [src,← swapEnd,hg,Category.assoc,← show src C = evalAt C 1 0 from rfl,s,
      constName,Mot.name,uncurry_natural_left,uncurry_curry]; rfl
  have r : g ≫ tgt _ = SSet.const (Named y) := by
    apply uncurry_injective
    rw [tgt,← swapEnd,hg,Category.assoc,← show tgt C = evalAt C 1 1 from rfl,d,
      constName,Mot.name,uncurry_natural_left,uncurry_curry]; rfl
  exact ⟨restrictTo g l r,by change (β_ J T).hom ≫ Border.swap g = _; rw [hg,Iso.hom_inv_id_assoc]⟩

lemma viewInj {a b : J ⟶ mappingSpace (Named x) (Named y)} (h : view a = view b) : a = b :=
  mapExt (swapInj ((cancel_epi (β_ J T).hom).mp h))

open MotYonedaFree.Transport in
lemma viewRestrict (i : U ⟶ T) (a b : J ⟶ mappingSpace (Named x) (Named y)) :
    a ≫ MotYonedaFree.Transport.onMaps ((pre i).app C) _ _ = b ≫ MotYonedaFree.Transport.onMaps ((pre i).app C) _ _ ↔
      (J ◁ i) ≫ view a = (J ◁ i) ≫ view b := by
  have eq (c : J ⟶ mappingSpace (Named x) (Named y)) :
      (β_ J U).hom ≫ Border.swap ((c ≫ MotYonedaFree.Transport.onMaps ((pre i).app C) _ _) ≫ forgetEndpoints _ _) =
        (J ◁ i) ≫ view c := by
    rw [Category.assoc,onMaps_eq,← Category.assoc c,swapPre,view]; rfl
  rw [← eq,← eq]
  exact ⟨fun h => by rw [h],fun h => mapExt (swapInj ((cancel_epi _).mp h))⟩

abbrev I := (Δ[1] : SSet.{v})
def reorder (J T : SSet.{v}) : I ⊗ (J ⊗ T) ⟶ (J ⊗ I) ⊗ T :=
  (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ T)

lemma homotopy [C.Quasicategory] (q : J ⟶ Y) [Y.KanComplex] (hq : anodyneExtensions q)
    (ht : Kan.Trivial (toUnit Y)) (j : (𝟙_ SSet.{v}) ⟶ J) (i : U ⟶ T) [Mono i]
    (a b : J ⟶ mappingSpace (Named x) (Named y))
    (w : (J ◁ i) ≫ view a = (J ◁ i) ≫ view b) (e : (j ▷ T) ≫ view a = (j ▷ T) ≫ view b) :
    ∃ H : I ⊗ (J ⊗ T) ⟶ Arr C, atEnd 0 _ ≫ H = view a ∧ atEnd 1 _ ≫ H = view b ∧
      H ≫ src _ = snd _ _ ≫ snd _ _ ≫ x ∧ H ≫ tgt _ = snd _ _ ≫ snd _ _ ≫ y ∧
      (I ◁ (J ◁ i)) ≫ H = snd _ _ ≫ (J ◁ i) ≫ view b := by
  let p := (pre i).app C
  have := MotYonedaFree.Interchange.MappingFibration.fibration p (Named x) (Named y)
  have := mappingKan (p.app _ (Named x)) (p.app _ (Named y))
  obtain ⟨K,l,r,k⟩ := compareOver q hq ht j (MotYonedaFree.Transport.onMaps p _ _) a b
    ((viewRestrict i a b).mpr w) (viewInj (by rw [viewPre,viewPre,e]))
  have g := (viewRestrict i K (fst J I ≫ a)).mp (by rw [Category.assoc]; exact k)
  rw [viewPre] at g
  refine ⟨reorder J T ≫ view K,?_,?_,?_,?_,?_⟩
  · rw [← Category.assoc,← l,viewPre]; rfl
  · rw [← Category.assoc,← r,viewPre]; rfl
  · rw [Category.assoc,(viewEnd K).1]; rfl
  · rw [Category.assoc,(viewEnd K).2]; rfl
  · change reorder J U ≫ ((J ⊗ I) ◁ i) ≫ view K = _
    rw [g,← w]; rfl

lemma gluePartial (j : K ⟶ J) (i : U ⟶ T) [Mono j] [Mono i]
    (a : K ⊗ T ⟶ C) (b : J ⊗ U ⟶ C) (e : (K ◁ i) ≫ a = (j ▷ U) ≫ b) :
    ∃ c : (((Subcomplex.range j).unionProd (Subcomplex.range i)) : SSet) ⟶ C,
      ∀ {D : SSet.{v}} (f : C ⟶ D) (g : J ⊗ T ⟶ D),
      c ≫ f = ((Subcomplex.range j).unionProd (Subcomplex.range i)).ι ≫ g ↔
        a ≫ f = (j ▷ T) ≫ g ∧ b ≫ f = (J ◁ i) ≫ g := by
  let P := Subcomplex.range j
  let Q := Subcomplex.range i
  let l := asIso (Subcomplex.toRange j)
  let r := asIso (Subcomplex.toRange i)
  have hl : l.inv ≫ j = P.ι := by rw [← cancel_epi l.hom,Iso.hom_inv_id_assoc]; rfl
  have hr : r.inv ≫ i = Q.ι := by rw [← cancel_epi r.hom,Iso.hom_inv_id_assoc]; rfl
  let s := Subcomplex.unionProd.isPushout P Q
  have eq : (P.ι ▷ Q.toSSet) ≫ (J ◁ r.inv) ≫ b =
      (P.toSSet ◁ Q.ι) ≫ (l.inv ▷ T) ≫ a := by
    rw [← hl,← hr]
    change (l.inv ⊗ₘ r.inv) ≫ (j ▷ U) ≫ b = (l.inv ⊗ₘ r.inv) ≫ (K ◁ i) ≫ a
    rw [e]
  refine ⟨s.desc _ _ eq,?_⟩
  intro D f g
  have key {u v : (P.unionProd Q : SSet) ⟶ D} :
      u = v ↔ Subcomplex.unionProd.ι₁ P Q ≫ u = Subcomplex.unionProd.ι₁ P Q ≫ v ∧
        Subcomplex.unionProd.ι₂ P Q ≫ u = Subcomplex.unionProd.ι₂ P Q ≫ v :=
    ⟨fun h => by rw [h]; exact ⟨rfl,rfl⟩,fun h => s.hom_ext h.1 h.2⟩
  rw [key,← Category.assoc,← Category.assoc,← Category.assoc,← Category.assoc,
    s.inl_desc,s.inr_desc,Subcomplex.unionProd.ι₁_ι,Subcomplex.unionProd.ι₂_ι,
    ← hl,← hr,comp_whiskerRight,MonoidalCategory.whiskerLeft_comp,
    Category.assoc,Category.assoc,Category.assoc,Category.assoc,
    cancel_epi,cancel_epi,and_comm]

abbrev atPoint (j : Vertex J) (T : SSet.{v}) := lift (SSet.const j) (𝟙 T)

lemma firstTriangle [C.Quasicategory] (j : Vertex J) (i : U ⟶ T) [Mono i]
    (t : Vertex C) (z : T ⟶ C) (e : J ⊗ T ⟶ Arr C) (v : U ⟶ Arr C) (w : J ⊗ U ⟶ Tri C)
    (s : e ≫ src _ = SSet.const t) (d : e ≫ tgt _ = snd J T ≫ z)
    (l : w ≫ edgeRestriction C 2 = still (SSet.const t))
    (m : w ≫ edgeRestriction C 1 = (J ◁ i) ≫ e)
    (r : w ≫ edgeRestriction C 0 = snd J U ≫ v) :
    ∃ (b : T ⟶ Arr C) (a : T ⟶ Tri C),
      b ≫ src _ = SSet.const t ∧ b ≫ tgt _ = z ∧
      a ≫ edgeRestriction C 2 = still (SSet.const t) ∧
      a ≫ edgeRestriction C 1 = atPoint j T ≫ e ∧ a ≫ edgeRestriction C 0 = b ∧
      i ≫ b = v ∧ i ≫ a = atPoint j U ≫ w := by
  obtain ⟨a,u,g,k⟩ := liftLeft i (still (SSet.const t)) (atPoint j T ≫ e)
    (atPoint j U ≫ w)
    (by rw [src,stillEnd,Category.assoc,← show src C = evalAt C 1 0 from rfl,s,comp_const])
    (MotFilteredCompactClosure.EndPoint.stillGood _)
    (by rw [Category.assoc,l,stillPre,stillPre,comp_const,comp_const])
    (by rw [Category.assoc,m]; rfl)
  refine ⟨a ≫ edgeRestriction C 0,a,?_,?_,u,g,rfl,?_,k⟩
  · rw [← (faceEnds a).2.2,u,tgt,stillEnd]
  · rw [← (faceEnds a).2.1,g,Category.assoc,d]; rfl
  · rw [← Category.assoc,k,Category.assoc,r]; rfl

/-- Fill a triangle at a single vertex first. Lift its spine on the whole family, then transport the diagonal relative to the prescribed subfamily. -/
lemma extend {J C T U Y : SSet.{u+1}} [C.Quasicategory] [Y.KanComplex]
    (q : J ⟶ Y) (hq : anodyneExtensions q) (ht : Kan.Trivial (toUnit Y))
    (j : Vertex J) (i : U ⟶ T) [Mono i] (t : Vertex C) (z : T ⟶ C)
    (e : J ⊗ T ⟶ Arr C) (v : U ⟶ Arr C) (w : J ⊗ U ⟶ Tri C)
    (s : e ≫ src _ = SSet.const t) (d : e ≫ tgt _ = snd J T ≫ z)
    (l : w ≫ edgeRestriction C 2 = still (SSet.const t))
    (m : w ≫ edgeRestriction C 1 = (J ◁ i) ≫ e)
    (r : w ≫ edgeRestriction C 0 = snd J U ≫ v) :
    ∃ (b : T ⟶ Arr C) (a : J ⊗ T ⟶ Tri C),
      b ≫ src _ = SSet.const t ∧ b ≫ tgt _ = z ∧
      a ≫ edgeRestriction C 2 = still (SSet.const t) ∧
      a ≫ edgeRestriction C 1 = e ∧ a ≫ edgeRestriction C 0 = snd J T ≫ b ∧
      i ≫ b = v ∧ (J ◁ i) ≫ a = w := by
  obtain ⟨b,a,bs,bt,al,am,ar,bv,aw⟩ := firstTriangle j i t z e v w s d l m r
  let p := SSet.const (X := 𝟙_ SSet) j
  have : Mono p := ⟨fun _ _ _ => SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
  let D := (Subcomplex.range p).unionProd (Subcomplex.range i)
  obtain ⟨c,hc⟩ := gluePartial p i (snd _ T ≫ a) w (by
    rw [whiskerLeft_snd_assoc,aw]; rfl)
  obtain ⟨u,ul,ur,uc⟩ := liftSpine D.ι (still (SSet.const t)) (snd J T ≫ b) c
    (by rw [tgt,stillEnd,Category.assoc,bs,comp_const])
    ((hc _ _).mpr ⟨by rw [Category.assoc,al,stillPre,stillPre,comp_const,comp_const],
      by rw [l,stillPre,comp_const]⟩)
    ((hc _ _).mpr ⟨by rw [Category.assoc,ar]; rfl,by rw [r,whiskerLeft_snd_assoc,bv]⟩)
  have hu := (hc (𝟙 _) u).mp (by rw [Category.comp_id]; exact uc.symm)
  rw [Category.comp_id,Category.comp_id] at hu
  let f := u ≫ edgeRestriction C 1
  have fs : f ≫ src C = SSet.const t := by
    unfold f
    rw [(faceEnds u).1,ul,src,stillEnd]
  have ft : f ≫ tgt C = snd J T ≫ z := by
    unfold f
    rw [(faceEnds u).2.1,ur,Category.assoc,bt]
  obtain ⟨A,hA⟩ := viewSurj (x := SSet.const t) e (by rw [s,comp_const]) d
  obtain ⟨B,hB⟩ := viewSurj (x := SSet.const t) f (by rw [fs,comp_const]) ft
  obtain ⟨H,h0,h1,hs,hd,hk⟩ := homotopy q hq ht p i A B
    (by rw [hA,hB]; unfold f; rw [← Category.assoc _ u,← hu.2,m])
    (by rw [hA,hB]; unfold f; rw [← Category.assoc _ u,← hu.1,Category.assoc,am]; rfl)
  rw [hA] at h0
  rw [hB] at h1 hk
  have := monoLeft J i
  obtain ⟨a',ua,la,ma,ra⟩ := Loop.adjust (J ◁ i) u H
    (by rw [hs,fs,comp_const,comp_const]) (by rw [hd,ft]) h1 hk
  exact ⟨b,a',bs,bt,la.trans ul,ma.trans h0,ra.trans ur,bv,ua.trans hu.2.symm⟩

theorem extendSection {J C : SSet.{u+1}} [C.Quasicategory] (t : Vertex C)
    (h : FilteredAt Cardinal.aleph0.{u} J) : Fat.ExtendSection J t := by
  obtain ⟨R,η,hr⟩ := replacement.{u+1}
  obtain ⟨c⟩ := filteredPoint h (emptyPart J)
  have := (hr J).2.1
  intro U T i _ z e v w s d _ _ l m r
  exact extend (η.app J) (hr J).1 (trivialReplacement h _ (hr J).1)
    c.val.1 i t z e v w s d l m r

end GeoVolumeTwo.Mot.Based.Generation.FilteredShape

namespace GeoVolumeTwo.Mot.Based.Generation
open GeoVolumeTwo Mot Motivic Relations MotSite SSet.HomotopyCategory
open MotMappingCore MotMappingCore.Pointwise Comparison MotKan Mot.MappingCore Mot.MappingUniversal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Relation

/-- Compute the colimit of the loop diagram from the free section of `x`.
The two triangles play different roles. The one in `r.triangle` compares
the presentations, while the one in `r.zero` supplies both the attachment
to zero and the factorization used to remove its extra vertex. -/
lemma Diagram.colimit (expand : Expected.spanExpansion.{u})
    {A C : SSet.{u+1}} [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C)
    {y : Vertex C} (hy : Terminal y) {F : C ⟶ Under y} (adj : Adj F (forget y))
    {j : A ⟶ Under y} {b : Vertex (Under y)} {v : Vertex (Arr (Under y))}
    (r : Diagram j (F.app _ y) b v) (x : Vertex (Under y))
    (sectionEq : (act F).app _ x.val.2 = v) (objectEq : F.app _ x.val.1 = b) :
    ∃ c, IsColimit r.diagram c ∧ apex _ c = x := by
  have hq : (Under y).Quasicategory := pathsQuasi _ _
  have hu := Fat.colimits hc y
  have vs : (src (Under y)).app _ v = F.app _ y := by
    have e : act F ≫ src _ = src C ≫ F := by
      simpa only [Category.id_comp] using ev (𝟙 (Arr C)) F 0
    have s : (src C).app _ x.val.2 = y :=
      (congrArg Prod.fst x.property.symm).trans (constVertex (A := C) y x.val.1)
    rw [← sectionEq]
    change (act F ≫ src _).app _ x.val.2 = _
    rw [e]
    exact congrArg (F.app _ ·) s
  have vt : (tgt (Under y)).app _ v = b := by
    rw [← sectionEq]
    exact FreeCofiber.postTarget F x.val.2 x.val.1 b (congrArg Prod.snd x.property.symm) objectEq
  obtain ⟨es,et,z,w,hi,ht,atZero,diag⟩ := r.zero
  let α := w ≫ edgeRestriction (Under y) 2
  have source : α ≫ src _ = r.i ≫ r.f := by
    unfold α
    rw [← (faceEnds w).1,diag,es]
  obtain ⟨s,h,branchEq,branchZero,hs,ax⟩ := freeCofiber y hy F adj x z hi ht
  obtain ⟨B,W,o,l,k,m,D,pb,pw,dk,do',dl,c,hd,ap⟩ :=
    expand hu r.smallJ r.smallK r.i r.f r.c r.d _ b v r.w
      r.firstColimit r.secondColimit r.firstApex r.secondApex vs vt
      r.triangle.1 r.triangle.2.1 r.triangle.2.2 z s h x hi ht
      (branchEq.trans sectionEq) branchZero hs ax α source atZero
  exact loopRemoval hq hu r.i r.smallJ r.smallK r.f z hi ht o l k m pb pw
    α source atZero D dk do' dl x c hd ap r.e es et w rfl diag
    (includeBase r.i) (loop r.i) (IsPushout.of_hasPushout (endsMap r.i) (rim r.J))
    r.diagram r.baseEq r.loopEq

end Relation

/-- Separate the calculation of the colimit from the construction and
smallness of the single diagram. -/
lemma fromRelation (pres : Expected.adjointPreserves.{u}) {k : Type u} [Field k]
    (M : Model k) {t : Vertex (P k)} {y : Vertex (H M)} (hy : Terminal y)
    {L : Under t ⟶ Under y} {R : Under y ⟶ Under t} (adj : Adj L R)
    (full : Yoneda.fullyFaithful R)
    {F : H M ⟶ Under y} (h : Adj F (forget y))
    (calcColimit : ∀ p : Vertex (Under t),
      let G := localization M ≫ F
      ∀ r : Relation.Diagram (M.j ≫ G) (G.app _ t) (G.app _ p.val.1)
        ((act G).app _ p.val.2),
      ∃ c, IsColimit r.diagram c ∧ apex _ c = L.app _ p) :
    Presentable.{u+1,u} (Under y) ∧ Generates (M.j ≫ localization M ≫ F) := by
  obtain ⟨_,qh,_⟩ := M.line.generated.1.1
  have hc := Fat.colimits M.line.generated.1.2 y
  have hu := Fat.preserves (t := y) (fun _ _ hj => FilteredShape.extendSection y hj)
  apply pointedReduction M adj full h hc hu
  intro p
  obtain ⟨r⟩ := sectionDiagram pres M hy h p
  exact r.presents _ (calcColimit p r)

end GeoVolumeTwo.Mot.Based.Generation

namespace GeoVolumeTwo.Mot.Based
open Motivic MappingUniversal Generation

/-- Presentability and single-diagram generation, conditional on expansion
of a span with compatible presentations of its source and target. -/
theorem generation_conditional (expand : Expected.spanExpansion.{u}) :
    Expected.generation.{u} := by
  intro k _ M t _ _ y hy L R sections objects adj full F hF
  apply fromRelation adjointPreserves M hy adj full hF
  intro p G r
  obtain ⟨_,qh,_⟩ := M.line.generated.1.1
  have hsec : (L.app _ p).val.2 = (act (localization M)).app _ p.val.2 := by
    change (L ≫ sectionMap y).app _ p = (sectionMap t ≫ act (localization M)).app _ p
    rw [sections]
  have hobj : (L.app _ p).val.1 = (localization M).app _ p.val.1 := by
    change (L ≫ forget y).app _ p = (forget t ≫ localization M).app _ p
    rw [objects]
  refine r.colimit expand M.line.generated.1.2 hy hF (L.app _ p) ?_ ?_
  · rw [hsec]
    have eq : act (localization M) ≫ act F = act G :=
      ((ihom Δ[1]).map_comp (localization M) F).symm
    exact ConcreteCategory.congr_hom (NatTrans.congr_app eq _) p.val.2
  · exact congrArg (F.app _ ·) hobj

end GeoVolumeTwo.Mot.Based

universe v8_closure_4a41dd9a2ba7772d_u0
theorem _root_.«GeoVolumeTwo».«Mot».«Based».«generation» : _root_.«GeoVolumeTwo».«Mot».«Based».«Expected».«generation».{v8_closure_4a41dd9a2ba7772d_u0} :=
  @_root_.«GeoVolumeTwo».«Mot».«Based».«generation_conditional».{v8_closure_4a41dd9a2ba7772d_u0} (@_root_.«GeoVolumeTwo».«Mot».«Based».«spanExpansion».{v8_closure_4a41dd9a2ba7772d_u0})
