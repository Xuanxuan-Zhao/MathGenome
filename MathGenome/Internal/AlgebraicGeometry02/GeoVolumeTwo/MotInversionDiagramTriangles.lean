import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInversionDiagramTriangles
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCellsContract
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotInversionDescent
open Mot Mot.MappingUniversal MotMappingCore MotMappingCore.Pointwise
open MotMappingCore.Pointwise.Comparison
open SSet MotMappingPointwise
namespace DiagramLift
open MotMappingPointwise.Border Mot.MappingUniversal.Square
variable {I C T : SSet.{u}} {F : I ⟶ C}

lemma pairArrow (a : T ⟶ Arr I) (b : T ⟶ Arr (Arr C))
    (h : a ≫ act F = b ≫ act (src C)) :
    ∃ d : T ⟶ Arr (Total F), d ≫ act (index F) = a ∧ d ≫ act (line F) = b := by
  have k : uncurry a ≫ F = uncurry b ≫ src C := by
    rw [← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg uncurry h
  refine ⟨curry (pairOver _ _ k),?_,?_⟩ <;>
    apply uncurry_injective <;> rw [act,uncurry_natural_right,uncurry_curry] <;> rfl

lemma arrowExt {a b : T ⟶ Arr (Total F)}
    (h : a ≫ act (index F) = b ≫ act (index F))
    (k : a ≫ act (line F) = b ≫ act (line F)) : a = b := by
  apply uncurry_injective
  apply over_ext
  · rw [← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg uncurry h
  · rw [← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg uncurry k

lemma local_of_factors [C.Quasicategory] {x y : Vertex (Total F)} (h : Factors F x y) :
    Border.Local (index F) x y := by
  intro T U a e s t l r w
  let b := a ≫ act (line F)
  have bs : b ≫ src _ = SSet.const ((line F).app _ x) := by
    rw [show b = a ≫ act (line F) from rfl,ev,s,const_comp]
  have bt : b ≫ tgt _ = SSet.const ((line F).app _ y) := by
    rw [show b = a ≫ act (line F) from rfl,tgt,ev,t,const_comp]
  have be : b ≫ act (src C) = U.ι ≫ e ≫ act F := by
    unfold b
    rw [actComp,show line F ≫ src C = index F ≫ F from (fiberProductSquare _ _).w.symm,
      ← actComp,w,Category.assoc]
  obtain ⟨z,hz,kz,uz⟩ := liftSpine U.ι (e ≫ act F) (SSet.const ((line F).app _ y))
    (tri b 1) (by
      rw [tgt,ev,r,const_comp,const_comp]
      exact congrArg (fun v => SSet.const (X := T) v) y.property)
    ((left b).trans be) (by rw [top,bt,comp_const])
  obtain ⟨d,ud,hd,kd⟩ := h U e l r z hz kz (tri b 0) ((bottom b).trans bs)
    (by rw [← Category.assoc,uz,seam])
  obtain ⟨v,hv,kv⟩ := Square.glue d z kd
  have ev' : e ≫ act F = v ≫ act (src C) := by rw [← left,kv,hz]
  obtain ⟨p,hp,kp⟩ := pairArrow e v ev'
  refine ⟨p,over_ext ?_ ?_,over_ext ?_ ?_,arrowExt ?_ ?_,hp⟩
  · rw [← ev,hp,l,const_comp]
  · rw [← ev,kp,← bottom,hv,hd,const_comp]
  · rw [tgt,← ev,hp,r,const_comp]
  · rw [tgt,← ev,kp,← top,kv,kz,const_comp]
  · rw [Category.assoc,hp,w]
  · rw [Category.assoc,kp]
    change U.ι ≫ v = b
    apply Square.ext
    · rw [triPre,hv,ud]
    · rw [triPre,kv,uz]

end DiagramLift
namespace DiagramLift
open MotMappingPointwise MotMappingPointwise.Family MotMappingPointwise.Border
open Mot.MappingUniversal.Square
variable {I C T U : SSet.{u}} {F : I ⟶ C}

lemma sourceLeg (a : T ⟶ Arr (Arr (Mapping I C))) :
    crossLeg a ≫ act (src C) = Border.swap (a ≫ act (src (Mapping I C))) := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,crossLeg,uncurry_curry,Border.swap,uncurry_curry,
    act,uncurry_natural_right,src,← end_uncurry,src,← end_uncurry,uncurry_natural_left,uncurry_natural_left,cross,uncurry_curry]
  rfl

lemma stillSwap (a : T ⟶ Mapping I C) :
    Border.swap (still a) = still (uncurry a) := by
  apply uncurry_injective
  rw [Border.swap,still,still,uncurry_curry,uncurry_curry,uncurry_curry,uncurry_natural_left]
  rfl

lemma uncurryNamed (F : I ⟶ C) :
    uncurry (SSet.const (X := T) (Named F)) = fst I T ≫ F := by
  rw [constName,uncurry_natural_left,name,uncurry_curry]
  rfl

lemma overSource [C.Quasicategory] [I.Quasicategory] [InnerFibration (index F)]
    (a b : T ⟶ Total F) (k : a ≫ index F = b ≫ index F)
    (loc : ∀ x y : Vertex T, Local (index F) (a.app _ x) (b.app _ y))
    (j : U ⟶ T) [Mono j] (v : U ⟶ Arr (Arr C))
    (s : v ≫ src _ = j ≫ a ≫ line F) (t : v ≫ tgt _ = j ≫ b ≫ line F)
    (w : v ≫ act (src C) = j ≫ still (a ≫ index F ≫ F)) :
    ∃ z : T ⟶ Arr (Arr C), z ≫ src _ = a ≫ line F ∧ z ≫ tgt _ = b ≫ line F ∧
      z ≫ act (src C) = still (a ≫ index F ≫ F) ∧ j ≫ z = v := by
  have : (Total F).Quasicategory := quasicategory_of_innerFibration (index F)
  obtain ⟨e,h,r⟩ := pairArrow (F := F) (j ≫ still (a ≫ index F)) v
    (by rw [w,Category.assoc,stillPost,Category.assoc])
  have l : e ≫ src _ = j ≫ a := by
    apply over_ext
    · rw [← ev e (index F) 0,h,Category.assoc,stillEnd,Category.assoc]
    · rw [← ev e (line F) 0,r]; exact s.trans (Category.assoc _ _ _).symm
  have u : e ≫ tgt _ = j ≫ b := by
    apply over_ext
    · rw [tgt,← ev,h,Category.assoc,stillEnd,k,Category.assoc]
    · rw [tgt,← ev,r]; exact t.trans (Category.assoc _ _ _).symm
  obtain ⟨z,o,p,q,m⟩ := relArrow (index F) a b k loc j e l u h
  refine ⟨z ≫ act (line F),?_,?_,?_,?_⟩
  · rw [ev z (line F) 0,show z ≫ evalAt _ 1 0 = _ from o]
  · rw [tgt,ev,show z ≫ evalAt _ 1 1 = _ from p]
  · rw [actComp,show line F ≫ src C = index F ≫ F from (fiberProductSquare _ _).w.symm,
      ← actComp,q,stillPost,Category.assoc]
  · rw [← Category.assoc,m,r]

end DiagramLift
namespace DiagramLift
open MotMappingPointwise MotMappingPointwise.Family MotMappingPointwise.Border
open Mot.MappingUniversal.Square
variable {I C T U : SSet.{u}} {F : I ⟶ C}

lemma sectionLine (a : T ⟶ Arr (Mapping I C)) (s : a ≫ src _ = SSet.const (Named F)) :
    sectionAt a s ≫ line F = cross a := rfl

open MotYonedaFree.Transport
lemma sectionVertex (a : T ⟶ Arr (Mapping I C)) (s : a ≫ src _ = SSet.const (Named F))
    (i : Vertex I) (t : Vertex T) :
    (index F).app _ ((sectionAt a s).app _ (i,t)) = i ∧
    (line F).app _ ((sectionAt a s).app _ (i,t)) =
      Named (unname (a.app _ t) ≫ MappingCore.evaluate C i) := by
  refine ⟨rfl,?_⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (atCross i a) _) t
  change (cross a).app _ (i,t) = _
  change (cross a).app _ ((SSet.const i).app _ t,t) = _ at h
  rw [constVertex] at h
  refine h.trans ?_
  have e : name (unname (a.app _ t) ≫ MappingCore.evaluate C i) =
      SSet.const (a.app _ t) ≫ (ihom Δ[1]).map (MappingCore.evaluate C i) := by
    rw [name,unname,Category.assoc,Iso.hom_inv_id_assoc,curry_natural_right,curry_uncurry]
  simp only [Named,e,NatTrans.comp_app,ConcreteCategory.comp_apply,constVertex]

private lemma monoLeft (I : SSet.{u}) (j : U ⟶ T) [Mono j] : Mono (I ◁ j) := by
  constructor
  intro Z m n e
  apply CartesianMonoidalCategory.hom_ext
  · have h := congrArg (· ≫ fst I T) e
    simpa using h
  · apply (cancel_mono j).mp
    have h := congrArg (· ≫ snd I T) e
    simpa using h

lemma sectionIndex (a : T ⟶ Arr (Mapping I C)) (s : a ≫ src _ = SSet.const (Named F)) :
    sectionAt a s ≫ index F = fst I T := rfl

private lemma returnSquare (a b : T ⟶ Arr (Mapping I C)) (j : U ⟶ T)
    (w : U ⟶ Arr (Arr (Mapping I C))) (u : I ⊗ T ⟶ Arr (Arr C))
    (us : u ≫ src _ = cross a) (ut : u ≫ tgt _ = cross b)
    (ud : u ≫ act (src C) = still (fst I T ≫ F))
    (uw : (I ◁ j) ≫ u = crossLeg w) :
    ∃ z : T ⟶ Arr (Arr (Mapping I C)), z ≫ src _ = a ∧ z ≫ tgt _ = b ∧
      z ≫ act (src _) = still (SSet.const (Named F)) ∧ j ≫ z = w := by
  obtain ⟨z,rfl⟩ := legSurj u
  refine ⟨z,crossInj ?_,crossInj ?_,swapInj ?_,legInj ?_⟩
  · exact (legEnd z 0).symm.trans us
  · exact (legEnd z 1).symm.trans ut
  · rw [← sourceLeg,ud,stillSwap,uncurryNamed]
  · rw [legPre,uw]

lemma squareExtension [C.Quasicategory] [I.Quasicategory]
    (a b : T ⟶ Arr (Mapping I C))
    (s : a ≫ src _ = SSet.const (Named F)) (t : b ≫ src _ = SSet.const (Named F))
    (loc : ∀ x y : Vertex (I ⊗ T),
      Factors F ((sectionAt a s).app _ x) ((sectionAt b t).app _ y))
    (j : U ⟶ T) [Mono j] (w : U ⟶ Arr (Arr (Mapping I C)))
    (l : w ≫ src _ = j ≫ a) (r : w ≫ tgt _ = j ≫ b)
    (d : w ≫ act (src _) = still (SSet.const (Named F))) :
    ∃ z : T ⟶ Arr (Arr (Mapping I C)), z ≫ src _ = a ∧ z ≫ tgt _ = b ∧
      z ≫ act (src _) = still (SSet.const (Named F)) ∧ j ≫ z = w := by
  have : InnerFibration (src C) := MotCellsContract.sourceInner
  have : Mono (I ◁ j) := monoLeft I j
  have : InnerFibration (index F) := Dec.baseInner _ _
  have d' : crossLeg w ≫ act (src C) = (I ◁ j) ≫ still (fst I T ≫ F) := by
    rw [sourceLeg,d,stillSwap,uncurryNamed,stillPre]
    rfl
  obtain ⟨u,us,ut,ud,uw⟩ := overSource (sectionAt a s) (sectionAt b t)
    ((sectionIndex a s).trans (sectionIndex b t).symm)
    (fun x y => local_of_factors (loc x y)) (I ◁ j) (crossLeg w)
    (by rw [sectionLine,← crossPre,← l]; exact legEnd w 0)
    (by rw [sectionLine,← crossPre,← r]; exact legEnd w 1)
    (by rw [← Category.assoc (sectionAt a s),sectionIndex]; exact d')
  rw [sectionLine] at us ut
  rw [← Category.assoc (sectionAt a s),sectionIndex] at ud
  exact returnSquare a b j w u us ut ud uw

end DiagramLift

namespace DiagramLift
open MotMappingPointwise MotMappingPointwise.Family MotMappingPointwise.Border
open Mot.MappingUniversal.Square MotMappingExistence
variable {I C T U : SSet.{u}} {F : I ⟶ C}

lemma triangleExtension [C.Quasicategory] [I.Quasicategory]
    (a b : T ⟶ Arr (Mapping I C))
    (s : a ≫ src _ = SSet.const (Named F)) (t : b ≫ src _ = SSet.const (Named F))
    (loc : ∀ x y : Vertex (I ⊗ T),
      Factors F ((sectionAt a s).app _ x) ((sectionAt b t).app _ y))
    (j : U ⟶ T) [Mono j] (v : U ⟶ Tri (Mapping I C))
    (l : v ≫ edgeRestriction _ 2 = j ≫ a) (r : v ≫ edgeRestriction _ 1 = j ≫ b) :
    ∃ z : T ⟶ Tri (Mapping I C), j ≫ z = v ∧ z ≫ edgeRestriction _ 2 = a ∧
      z ≫ edgeRestriction _ 1 = b := by
  have : (Mapping I C).Quasicategory := MotMappingCore.exponentials.2 _ _
  obtain ⟨w,h,k⟩ := Square.glue v (deg 0 (v ≫ edgeRestriction _ 1))
    (degId 0 _ 1 (.inr rfl)).symm
  obtain ⟨u,p,q,d,e⟩ := squareExtension a b s t loc j w
    (by rw [← bottom,h,l])
    (by rw [← top,k,degId 0 _ 0 (.inl rfl),r])
    (by rw [← left,k,degOther 0 _ 2 (.inl ⟨rfl,rfl⟩),r,atI,Category.assoc j,
          show b ≫ evalAt _ 1 0 = _ from t,comp_const]; rfl)
  have h₂ := (bottom u).trans p
  have h₁ := (top u).trans q
  obtain ⟨z,z₂,_,z₁,jz⟩ := rectify j 0 (tri u 0) (tri u 1) v (seam u)
    (by rw [show sideIndex 0 = 2 from rfl,left,d,h₂,degOther 0 _ 2 (.inl ⟨rfl,rfl⟩),atI,show a ≫ evalAt _ 1 0 = _ from s]; rfl)
    (by rw [← triPre,e,h]) (by rw [← triPre,e,k])
  exact ⟨z,jz,z₂.trans h₂,z₁.trans h₁⟩

end DiagramLift
end GeoVolumeTwo.MotInversionDescent
