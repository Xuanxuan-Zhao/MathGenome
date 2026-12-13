import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaInterchange
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeReduction

open CategoryTheory MonoidalCategory Opposite MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotYonedaFree
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.ReductionCompletion
open GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingExistence SSet
open GeoVolumeTwo.MotKan GeoVolumeTwo.MotMappingPointwise
open MappingUniversal Pointwise Pointwise.Comparison Transport Family

namespace Interchange
variable {A B C J E : SSet.{u}}

/-- Restriction need only induce equivalences for transformations into constants. -/
def RestrictionTest (r : B ⟶ A) (f : A ⟶ E) : Prop :=
  ∀ y : Vertex E, WeakEquivalence
    (onMaps ((MonoidalClosed.pre r).app E) (Named f) ((diagonal A E).app _ y))

theorem restrictColimit [E.Quasicategory] (r : B ⟶ A) (f : A ⟶ E)
    (h : RestrictionTest r f) (c : Vertex (Mot.cocones f)) (hc : IsColimit f c) :
    ∃ d : Vertex (Mot.cocones (r ≫ f)), d.val.1 = c.val.1 ∧
      Mot.legs _ d = r ≫ Mot.legs _ c ∧ IsColimit _ d := by
  let q := (MonoidalClosed.pre r).app E
  have w : 𝟙 E ≫ fixedDiagram (r ≫ f) = fixedDiagram f ≫ q := by
    rw [Category.id_comp,fixedDiagram,fixedDiagram,← constName,← constName,const_comp]
    rw [namedPre]
  let d : Vertex (Mot.cocones (r ≫ f)) := (mapPaths (k := diagonal B E) (𝟙 E) q w (by rw [Category.id_comp]; exact (preDiag r E).symm)).app _ c
  have hl : d.val.2 = (act q).app _ c.val.2 := rfl
  refine ⟨d,rfl,?_,?_⟩
  · suffices e : Named (turn (Mot.legs _ d)) = Named (turn (r ≫ Mot.legs _ c)) by
      have k := congrArg (fun z => turn (unname z)) e
      rwa [unnameNamed,unnameNamed,turnTwice,turnTwice] at k
    rw [legsName,hl,turnPre,← namedPost,legsName]
  apply (isColimit_iff _ d).mpr
  intro y
  have hx : apex (r ≫ f) d = apex f c := rfl
  rw [hx,hl,← namedPre r f,← preDiagApp r y]
  obtain ⟨a,t,ha,l,m,n⟩ := (isColimit_iff _ c).mp hc y
  have := mappingKan (apex f c) y
  have := mappingKan (Named f) ((diagonal A E).app _ y)
  have := mappingKan (q.app _ (Named f)) (q.app _ ((diagonal A E).app _ y))
  refine ⟨a ≫ onMaps q _ _,t ≫ (ihom Δ[2]).map q,?_,?_,?_,?_⟩
  · exact (weakIso _).mpr (((weakIso _).mp ha).comp ((weakIso _).mp (h y)))
  · rw [postFace,l,const_comp]
  · rw [postFace,m,Category.assoc,act,act,← CategoryTheory.Functor.map_comp]
    rw [show diagonal A E ≫ q = diagonal B E from preDiag r E]
  · rw [postFace,n,Category.assoc,Category.assoc a,onMaps_eq]

lemma legEnds (f : J ⟶ C) (c : Vertex (Mot.cocones f)) :
    Mot.legs _ c ≫ src C = f ∧ Mot.legs _ c ≫ tgt C = SSet.const c.val.1 := by
  have s : (evalAt _ 1 0).app _ c.val.2 = Named f := (congrArg Prod.fst c.property).symm
  have t : (evalAt _ 1 1).app _ c.val.2 = (diagonal J C).app _ c.val.1 :=
    (congrArg Prod.snd c.property).symm
  rw [← legsName f c,turnEndpoint] at s t
  rw [diagonalNamed] at t
  have inj : Function.Injective (@Named J C) := Function.LeftInverse.injective unnameNamed
  exact ⟨inj s,inj t⟩

variable (i : A ⟶ C) (f : J ⟶ C)
theorem comparison [C.Quasicategory] (c : Vertex (Mot.cocones f)) :
    Nonempty (ComparisonData i f c) := by
  have hs : arrow i f ≫ src C = obj i f ≫ i := (endsOf (𝟙 (TotalElements i f))).1
  have ht : arrow i f ≫ tgt C = index i f ≫ f := (endsOf (𝟙 (TotalElements i f))).2
  obtain ⟨t,l,r⟩ := Comparison.compose (arrow i f) (index i f ≫ Mot.legs _ c)
    (by rw [ht,Category.assoc,(legEnds f c).1])
  have s : (t ≫ edgeRestriction C 1) ≫ src C = obj i f ≫ i := by
    rw [(faceEnds t).1,l,hs]
  have k : (t ≫ edgeRestriction C 1) ≫ tgt C = obj i f ≫ SSet.const c.val.1 := by
    rw [(faceEnds t).2.1,r,Category.assoc,(legEnds f c).2,comp_const,comp_const]
  exact ⟨⟨pack _ _ s k,rfl,t,l,r,rfl⟩⟩

variable {T : SSet.{u}}

lemma paste [C.Quasicategory] (a b d : T ⟶ Tri C)
    (ab : a ≫ edgeRestriction C 1 = b ≫ edgeRestriction C 0)
    (ad : a ≫ edgeRestriction C 2 = d ≫ edgeRestriction C 0)
    (bd : b ≫ edgeRestriction C 2 = d ≫ edgeRestriction C 2) :
    ∃ z : T ⟶ Tri C, z ≫ edgeRestriction C 2 = d ≫ edgeRestriction C 1 ∧
      z ≫ edgeRestriction C 0 = a ≫ edgeRestriction C 0 ∧
      z ≫ edgeRestriction C 1 = b ≫ edgeRestriction C 1 := by
  let X := Mapping T C
  have : X.Quasicategory := exponentials.2 T C
  have : InnerFibration (toUnit X) := (quasicategory_iff_of_isTerminal _ CartesianMonoidalCategory.isTerminalTensorUnit).mp inferInstance
  obtain ⟨w,wa,wb,wd,_⟩ := lift31 (toUnit X) PUnit.unit
    ((Pointwise.flip T C 2).symm a) ((Pointwise.flip T C 2).symm b)
    ((Pointwise.flip T C 2).symm d)
    (by rw [face_flip,face_flip,ab]) (by rw [face_flip,face_flip,ad])
    (by rw [face_flip,face_flip,bd]) rfl rfl rfl
  refine ⟨Pointwise.flip T C 2 (X.δ 1 w),?_,?_,?_⟩ <;>
    apply (Pointwise.flip T C 1).symm.injective <;>
    rw [← face_flip,Equiv.symm_apply_apply,← face_flip]
  · rw [← wd]
    exact (δ_comp_δ_apply (i := 1) (j := 2) (by decide) w).symm
  · rw [← wa]
    exact (δ_comp_δ_apply (i := 0) (j := 0) (by decide) w)
  · rw [← wb]
    exact (δ_comp_δ_apply (i := 1) (j := 1) (by decide) w).symm

/-- Precompose a transformation into a constant by the structure arrow over r. -/
def AssemblyTest (r : A ⟶ J) (g : A ⟶ E) (h : J ⟶ E)
    (e : Vertex (Arr (Mapping A E))) : Prop :=
  ∀ y : Vertex E,
    ∃ (b : mappingSpace (Named h) ((diagonal J E).app _ y) ⟶
        mappingSpace (Named g) ((diagonal A E).app _ y))
      (s : mappingSpace (Named h) ((diagonal J E).app _ y) ⟶ Tri (Mapping A E)),
      WeakEquivalence b ∧ s ≫ edgeRestriction _ 2 = SSet.const e ∧
      s ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act ((MonoidalClosed.pre r).app E) ∧
      s ≫ edgeRestriction _ 1 = b ≫ forgetEndpoints _ _

lemma assemble [E.Quasicategory] (r : A ⟶ J) (g : A ⟶ E) (h : J ⟶ E)
    (e : Vertex (Arr (Mapping A E))) (he : AssemblyTest r g h e)
    (c : Vertex (Mot.cocones h)) (d : Vertex (Mot.cocones g))
    (hx : apex g d = apex h c) (hd : IsColimit g d)
    (z : Vertex (Tri (Mapping A E))) (zl : (edgeRestriction _ 2).app _ z = e)
    (zr : (edgeRestriction _ 0).app _ z = (act ((MonoidalClosed.pre r).app E)).app _ c.val.2)
    (zm : (edgeRestriction _ 1).app _ z = d.val.2) : IsColimit h c := by
  apply (isColimit_iff h c).mpr
  intro y
  obtain ⟨a,t,l,m,n⟩ := compositeCocone h c y
  obtain ⟨b,s,hb,sl,sr,sm⟩ := he y
  let q := (MonoidalClosed.pre r).app E
  obtain ⟨w,wl,wr,wm⟩ := paste (t ≫ (ihom Δ[2]).map q) (a ≫ s)
    (SSet.const z) (by rw [postFace,n,Category.assoc,Category.assoc,sr])
    (by rw [postFace,l,const_comp,const_comp,zr])
    (by rw [Category.assoc,sl,comp_const,const_comp,zl])
  have H := (isColimit_iff g d).mp hd y
  rw [hx] at H
  obtain ⟨k,u,hk,ul,ur,um⟩ := H
  have := mappingKan (apex h c) y
  have := mappingKan (Named h) ((diagonal J E).app _ y)
  have := mappingKan (Named g) ((diagonal A E).app _ y)
  refine ⟨a,t,cancelWeak hb ?_,l,m,n⟩
  apply Transport.comparisonWeak hk u w um
  · rw [wm,Category.assoc,sm,Category.assoc]
  · rw [ul,wl,const_comp,zm]
  · rw [ur,wr,postFace,m,Category.assoc,act,act,← CategoryTheory.Functor.map_comp]
    rw [show diagonal J E ≫ q = diagonal A E from preDiag r E]

lemma transposeFace (t : T ⟶ Tri C) (k : Fin 3) :
    (edgeRestriction (Mapping T C) k).app _ (Named (turn t)) =
      Named (turn (t ≫ edgeRestriction C k)) := by
  unfold edgeRestriction
  rw [namedPre]
  congr 1

abbrev diagram (p : C ⟶ E) := (obj i f ≫ i) ≫ p
abbrev structureEdge (p : C ⟶ E) := Named (turn (arrow i f ≫ act p))

theorem imageOfTests [E.Quasicategory] (p : C ⟶ E) (hp : PointwiseExtension i p)
    (c : Vertex (Mot.cocones f)) (D : ComparisonData i f c)
    (hr : RestrictionTest D.restrict ((objects i c.val.1 ≫ i) ≫ p))
    (ha : AssemblyTest (index i f) (diagram i f p) (f ≫ p) (structureEdge i f p)) :
    ∃ d, Diagram.imageCocone p f c d ∧ IsColimit _ d := by
  obtain ⟨a,ax,al,h⟩ := hp c.val.1
  have H := restrictColimit _ _ hr a h
  have eq : D.restrict ≫ ((objects i c.val.1 ≫ i) ≫ p) = diagram i f p := by
    rw [← Category.assoc,← Category.assoc,D.over]
  rw [eq] at H
  obtain ⟨d,dx,dl,hd⟩ := H
  let b := (mapCocone f p).app _ c
  have hb : Diagram.imageCocone p f c b := ⟨rfl,rfl⟩
  refine ⟨b,hb,assemble _ _ _ _ ha b d (dx.trans (ax.trans hb.1.symm)) hd
    (Named (turn (D.triangle ≫ (ihom Δ[2]).map p))) ?_ ?_ ?_⟩
  · rw [transposeFace,postFace,D.left]
  · rw [transposeFace,postFace,D.right,Category.assoc,← legsImage hb,turnPre,
      ← namedPost,legsName]
  · rw [transposeFace,postFace,D.composite,Category.assoc,← al,← dl,legsName]

theorem preservesOfTests [C.Quasicategory] [E.Quasicategory]
    (p : C ⟶ E) (hp : PointwiseExtension i p)
    (restriction : ∀ (J : SSet.{u}), Small.{v} J.N → ∀ (f : J ⟶ C)
      (c : Vertex (Mot.cocones f)), IsColimit _ c → ∀ D : ComparisonData i f c,
      RestrictionTest D.restrict ((objects i c.val.1 ≫ i) ≫ p))
    (assembly : ∀ (J : SSet.{u}), Small.{v} J.N → ∀ f : J ⟶ C,
      AssemblyTest (index i f) (diagram i f p) (f ≫ p) (structureEdge i f p)) :
    preserves.{v,u} (Named p) := by
  change ∀ J : SSet.{u}, Small.{v} J.N → ∀ (f : J ⟶ C) (c : Vertex (Mot.cocones f)),
    IsColimit f c → ∃ d, Diagram.imageCocone (unname (Named p)) f c d ∧ IsColimit _ d
  rw [unnameNamed]
  intro K hK g c hc
  obtain ⟨D⟩ := comparison i g c
  exact imageOfTests i g p hp c D (restriction K hK g c hc D) (assembly K hK g)

/-- The elements at a vertex are the strict fiber of the total projection,
including all higher simplices. -/
def fiberIn (j : Vertex J) : elements i (f.app _ j) ⟶ TotalElements i f :=
  pack (lift (objects i _) (SSet.const j)) (arrows i (f.app _ j))
    (by
      rw [← Category.assoc,lift_fst]
      exact (endsOf (𝟙 (elements i (f.app _ j)))).1)
    (by
      rw [← Category.assoc,lift_snd,const_comp]
      exact (endsOf (𝟙 (elements i (f.app _ j)))).2.trans (comp_const _ _))

lemma fiberIndex (j : Vertex J) : fiberIn i f j ≫ index i f = SSet.const j := rfl
lemma fiberObject (j : Vertex J) : fiberIn i f j ≫ obj i f = objects i (f.app _ j) := rfl
lemma fiberArrow (j : Vertex J) : fiberIn i f j ≫ arrow i f = arrows i (f.app _ j) := rfl

theorem fiberUniversal (j : Vertex J) (a : T ⟶ TotalElements i f)
    (h : a ≫ index i f = SSet.const j) :
    ∃! b : T ⟶ elements i (f.app _ j), b ≫ fiberIn i f j = a := by
  have s : (a ≫ arrow i f) ≫ src C = (a ≫ obj i f) ≫ i := (endsOf a).1
  have t : (a ≫ arrow i f) ≫ tgt C = (a ≫ obj i f) ≫ SSet.const (f.app _ j) := by
    rw [comp_const]
    have w : (a ≫ arrow i f) ≫ tgt C = (a ≫ index i f) ≫ f := (endsOf a).2
    rw [w,h,const_comp]
  let b : T ⟶ elements i (f.app _ j) := pack _ _ s t
  have e : b ≫ fiberIn i f j = a := by
    apply over_ext
    · apply CartesianMonoidalCategory.hom_ext
      · rfl
      · change b ≫ SSet.const j = a ≫ index i f
        rw [comp_const,h]
    · rfl
  refine ⟨b,e,fun d hd => ?_⟩
  apply over_ext
  · exact congrArg (· ≫ obj i f) hd
  · exact congrArg (· ≫ arrow i f) hd

theorem fiberColimit (p : C ⟶ E) (hp : PointwiseExtension i p) (j : Vertex J) :
    ∃ d : Vertex (Mot.cocones (fiberIn i f j ≫ diagram i f p)),
      d.val.1 = (f ≫ p).app _ j ∧
      Mot.legs _ d = fiberIn i f j ≫ arrow i f ≫ act p ∧ IsColimit _ d := by
  unfold diagram
  rw [← Category.assoc,← Category.assoc,fiberObject,← Category.assoc,fiberArrow]
  exact hp (f.app _ j)

/-- Fixing a representable leaves the family of maps into the diagram. -/
abbrev Evaluated (x : Vertex C) (f : J ⟶ C) := paths (SSet.const x) f

def atObject (a : Vertex A) : Evaluated (i.app _ a) f ⟶ TotalElements i f :=
  pack (lift (SSet.const a) (base (SSet.const (i.app _ a)) f)) (leg _ f)
    (by
      rw [← Category.assoc,lift_fst,const_comp]
      exact (endsOf (𝟙 (Evaluated (i.app _ a) f))).1.trans (comp_const _ _))
    (by
      rw [← Category.assoc,lift_snd]
      exact (endsOf (𝟙 (Evaluated (i.app _ a) f))).2)

lemma atObjectObj (a : Vertex A) : atObject i f a ≫ obj i f = SSet.const a := rfl

theorem atObjectUniversal (a : Vertex A) (z : T ⟶ TotalElements i f)
    (h : z ≫ obj i f = SSet.const a) :
    ∃! b : T ⟶ Evaluated (i.app _ a) f, b ≫ atObject i f a = z := by
  have s : (z ≫ arrow i f) ≫ src C = (z ≫ index i f) ≫ SSet.const (i.app _ a) := by
    have w : (z ≫ arrow i f) ≫ src C = (z ≫ obj i f) ≫ i := (endsOf z).1
    rw [w,h,const_comp,comp_const]
  have t : (z ≫ arrow i f) ≫ tgt C = (z ≫ index i f) ≫ f := (endsOf z).2
  let b : T ⟶ Evaluated (i.app _ a) f := pack _ _ s t
  have e : b ≫ atObject i f a = z := by
    apply over_ext
    · apply CartesianMonoidalCategory.hom_ext
      · change b ≫ SSet.const a = z ≫ obj i f
        rw [comp_const,h]
      · rfl
    · rfl
  refine ⟨b,e,fun d hd => ?_⟩
  apply over_ext
  · exact congrArg (· ≫ index i f) hd
  · exact congrArg (· ≫ arrow i f) hd

variable {i f} {c : Vertex (Mot.cocones f)}

def ComparisonData.component (D : ComparisonData i f c) (a : Vertex A) :
    Evaluated (i.app _ a) f ⟶ mappingSpace (i.app _ a) c.val.1 :=
  restrictTo ((atObject i f a ≫ D.restrict) ≫ arrows i _)
    (by
      have s := (endsOf (atObject i f a ≫ D.restrict)).1
      change _ = ((atObject i f a ≫ D.restrict) ≫ objects i _) ≫ i at s
      rw [Category.assoc _ D.restrict (objects i c.val.1),D.over,atObjectObj,const_comp] at s
      exact s)
    ((endsOf (atObject i f a ≫ D.restrict)).2.trans (comp_const _ _))

lemma ComparisonData.componentTriangles (D : ComparisonData i f c) (a : Vertex A) :
    ∃ t : Evaluated (i.app _ a) f ⟶ Tri C,
      t ≫ edgeRestriction C 2 = leg (SSet.const (i.app _ a)) f ∧
      t ≫ edgeRestriction C 0 = base (SSet.const (i.app _ a)) f ≫ Mot.legs _ c ∧
      t ≫ edgeRestriction C 1 = D.component a ≫ forgetEndpoints _ _ := by
  refine ⟨atObject i f a ≫ D.triangle,?_,?_,?_⟩
  · rw [Category.assoc,D.left]; rfl
  · rw [Category.assoc,D.right]; rfl
  · rw [Category.assoc,D.composite]; rfl

end Interchange
end GeoVolumeTwo.MotYonedaFree
