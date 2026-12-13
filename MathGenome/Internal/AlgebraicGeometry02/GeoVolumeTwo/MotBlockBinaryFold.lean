import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotBlockBinaryFold
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotBlockBinaryRim
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotBlockBinaryProduct
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedGeneration

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotBlockBinaryRim
/-!
# Folding the binary diagram

The category of basic objects over a supported listing contracts from the
zero operation. Its Kan replacement is contractible, so forgetting the
pointing reflects these colimits. We apply this separately at every input.

For the gluing step we use span expansion and compare its cone on the rim
with the strict fold. This is the special case of HTT 4.4.2.2 with one
monic leg. The map of indexing shapes sends the cylinder along the
contraction of the basic category to its terminal vertex. We straighten
cocones relative to any prescribed subfamily. First extend the leg at
the terminal vertex across the basic category. Then deform the cylinder
legs and extend that deformation across the product piece using the
monomorphism. This transfers initiality in the full cocone category.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based.Blocks.Binary
open GeoVolumeTwo Mot MappingCore MappingUniversal MotMappingCore Pointwise Comparison
open MotMappingPointwise MotYonedaFree SSet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Fold
open Prism Pointed Families
variable {T : Listing two.{u+1}}

def baseVertex : Vertex B.{u} := ⟨nerveEquiv.symm (nil two), fun _ => .inl rfl⟩

def shrinkB : Δ[1] ⊗ B.{u} ⟶ B :=
  Subcomplex.lift ((Δ[1] ◁ basicIn) ≫ pointing) (by
    rintro m _ ⟨⟨t,x⟩,rfl⟩ i
    let j := i.unop.toOrderHom 0
    have e : (K 2).map i (pointing.app _ (t,basicIn.app _ x)) =
        nerveEquiv.symm (pick (nil two) ((seqB x).obj j) (stdSimplex.asOrderHom t j)) :=
      ComposableArrows.ext₀ rfl
    change elementary 2 ((K 2).map i (pointing.app _ (t,basicIn.app _ x)))
    rw [e]
    unfold pick
    split
    · exact .inl rfl
    · have a := x.property i
      rw [show (K 2).map i x.val = nerveEquiv.symm ((seqB x).obj j) from ComposableArrows.ext₀ rfl] at a
      exact a)

def chooseLeg {X : Listing two.{u+1}} (f : X ⟶ T) (i : Fin 2) :
    pick (nil two) X i ⟶ T :=
  if h : i = 0 then by subst i; exact zero _ _ else by unfold pick; rw [ite_eq_right h]; exact f

lemma choose_comp (a : Supported T) {X Y : Listing two.{u+1}} (g : X ⟶ Y)
    (f : Y ⟶ T) (i j : Fin 2) (h : i ≤ j) :
    step (𝟙 (nil two)) g (zero _ _) i j h ≫ chooseLeg f j = chooseLeg (g ≫ f) i := by
  fin_cases i <;> fin_cases j
  · rfl
  · exact a _
  · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) h)
  · rfl

def shrinkOver (a : Supported T) : Δ[1] ⊗ overB T ⟶ overB T where
  app m := ↾fun z => tag (shrinkB.app m (z.1,z.2.1))
    (chooseLeg z.2.2 (stdSimplex.asOrderHom z.1 (Fin.last _)))
  naturality := by
    intro m l i
    apply ConcreteCategory.hom_ext
    rintro ⟨t,x,f⟩
    let j := i.unop.toOrderHom (Fin.last _)
    let r := stdSimplex.asOrderHom t
    have H : r j ≤ r (Fin.last _) := r.monotone (Fin.le_last _)
    have e : shrinkB.app l ((Δ[1] ⊗ B : SSet).map i (t,x)) = B.map i (shrinkB.app m (t,x)) := NatTrans.naturality_apply _ _ _
    apply Sigma.ext e
    exact heq_of_eq (choose_comp a (tailMap i x) f _ _ H).symm

lemma shrinkZero (a : Supported T) :
    atEnd 0 _ ≫ shrinkOver a = SSet.const (tag (T := T) baseVertex (zero _ _)) := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext
  rintro ⟨x,f⟩
  refine Sigma.ext (Subtype.ext ?_) ?_
  · exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
  · rfl

lemma shrinkOne (a : Supported T) :
    atEnd 1 _ ≫ shrinkOver a = 𝟙 _ := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext
  rintro ⟨x,f⟩
  refine Sigma.ext (Subtype.ext ?_) ?_
  · exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
  · rfl

open MotKan Generation.FilteredShape
variable {J C Y : SSet.{u+1}}

lemma replacementTrivial [Y.KanComplex] (q : J ⟶ Y) (hq : anodyneExtensions q)
    (v : Vertex J) (H : Δ[1] ⊗ J ⟶ J)
    (s : atEnd 0 _ ≫ H = SSet.const v) (t : atEnd 1 _ ≫ H = 𝟙 _) :
    Kan.Trivial (toUnit Y) := by
  let p := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) q ∂Δ[1].ι
  let x := q.app _ v
  let g := (β_ J Δ[1]).hom ≫ H ≫ q
  have w : (q ▷ (∂Δ[1] : SSet)) ≫ both (SSet.const x) (𝟙 Y) = J ◁ ∂Δ[1].ι ≫ g := by
    apply both_ext
    · change q ≫ SSet.const x = atEnd 0 _ ≫ H ≫ q
      rw [comp_const,← Category.assoc,s,const_comp]
    · change q ≫ 𝟙 _ = atEnd 1 _ ≫ H ≫ q
      rw [← Category.assoc,t,Category.id_comp,Category.comp_id]
  obtain ⟨G,hG⟩ := extendKan p.ι (anodyneExtensions_pushoutObjObjι' p hq)
    (p.isPushout.desc _ _ w)
  have l : Y ◁ ∂Δ[1].ι ≫ G = both (SSet.const x) (𝟙 Y) := by
    change ((curriedTensor SSet).obj Y).map _ ≫ _ = _
    rw [← p.inl_ι,Category.assoc,hG,p.isPushout.inl_desc]
  have l₀ : ι₀ ≫ G = SSet.const x := congrArg (ins Y 0 ≫ ·) l
  have l₁ : ι₁ ≫ G = 𝟙 _ := congrArg (ins Y 1 ≫ ·) l
  apply (MotKan.boundary _).mp
  intro n
  refine ⟨fun {d _} _ => ?_⟩
  obtain ⟨L,_,e,_⟩ := MotKan.prism ∂Δ[n] (Limits.terminal.from Y) 0 (SSet.const x)
    ((d ▷ _) ≫ G) (Limits.terminal.from _) (by simp) (by simp)
    (by change ι₀ ≫ _ = _; rw [ι₀_comp_assoc,l₀,comp_const,comp_const])
  exact ⟨⟨ι₁ ≫ L,by rw [← ι₁_comp_assoc,e,ι₁_comp_assoc,l₁,Category.comp_id],
    SemiCartesianMonoidalCategory.toUnit_unique _ _⟩⟩

lemma reflectOver [C.Quasicategory] (a : Supported T) {y : Vertex C}
    (f : overB T ⟶ Under y) (c : Vertex (cocones f))
    (hc : IsColimit _ ((mapCocone f (forget y)).app _ c)) : IsColimit f c := by
  obtain ⟨R,η,hr⟩ := replacement.{u+1}
  have : (R.obj (overB T)).KanComplex := (hr _).2.1
  have ht := replacementTrivial (η.app (overB T)) (hr _).1 _ _ (shrinkZero a) (shrinkOne a)
  refine FreeCofiber.initialLift _ (Generation.Fat.forgetTrivial ?_ f) hc
  intro U V i _ z e v w s d _ _ l m r
  exact Generation.FilteredShape.extend (η.app (overB T)) (hr _).1 ht
    (tag baseVertex (zero _ _)) i y z e v w s d l m r

lemma composeCocone {A D : SSet.{u+1}} (f : J ⟶ A) (p : A ⟶ C) (q : C ⟶ D) :
    mapCocone f p ≫ mapCocone (f ≫ p) q = mapCocone f (p ≫ q) := by
  apply over_ext
  · rfl
  change (second _ _ ≫ (ihom Δ[1]).map ((ihom J).map p)) ≫
    (ihom Δ[1]).map ((ihom J).map q) =
    second _ _ ≫ (ihom Δ[1]).map ((ihom J).map (p ≫ q))
  rw [Category.assoc,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]

lemma pointedOver {A : SSet.{u+1}} [C.Quasicategory] {y : Vertex C}
    (b : A ⟶ Mapping (K 2) C) (h : b ≫ evaluate C (root 2) = SSet.const y)
    (hc : ∀ x : Vertex A, Calculated 2 (Transport.unname (b.app _ x)))
    (a : Supported T)
    (c : Vertex (cocones ((forgetB T ≫ basicIn) ≫ pointedFamily b h)))
    (hx : c.val.1 = Pointed.value (pointedFamily b h) a)
    (hl : legs _ c = curry (overPrism a ≫ pointedFamily b h)) : IsColimit _ c := by
  let q := pointedFamily b h
  let f := (forgetB T ≫ basicIn) ≫ q
  have : (Under y).Quasicategory := pathsQuasi _ _
  refine universal_of_family 0 f c ?_
  intro x d l r
  have ed : d = (mapCocone f (evaluate (Under y) x)).app _ c := Subtype.ext (Prod.ext l r)
  rw [ed]
  apply reflectOver a
  have w : q ≫ evaluate (Under y) x ≫ forget y =
      plus.ι ≫ Transport.unname (b.app _ x) := by
    unfold q
    rw [← eval_natural,← Category.assoc,forget_family,Category.assoc,eval_flipMap]
  obtain ⟨e,ex,el,eu⟩ := overPreserved q a _ (hc x) _ w
  have eq : e = c := line_ext (ex.trans hx.symm) (el.trans hl.symm)
  subst e
  change IsColimit _ (((mapCocone f (evaluate (Under y) x)) ≫ mapCocone _ (forget y)).app _ c)
  rw [composeCocone]
  exact eu
end Fold
namespace Fold
open Prism Pointed

open Square Border
variable {X Y Z C : SSet.{u+1}}
variable [C.Quasicategory]
abbrev I₁ := (Δ[1] : SSet.{u+1})

lemma squareLift (i : Y ⟶ X) [Mono i] (p : X ⟶ Arr C) (x : X ⟶ C)
    (b : X ⟶ Arr C) (w : Y ⟶ Arr (Arr C))
    (s : p ≫ tgt _ = b ≫ src _) (t : b ≫ tgt _ = x)
    (l : w ≫ act (src C) = i ≫ p)
    (r : w ≫ act (tgt C) = i ≫ still x)
    (u : w ≫ tgt _ = i ≫ b)
    (good : Good ((Pointwise.flip X C 1).symm (still x))) :
    ∃ z : X ⟶ Arr (Arr C), z ≫ act (src C) = p ∧ z ≫ act (tgt C) = still x ∧
      z ≫ tgt _ = b ∧ i ≫ z = w := by
  obtain ⟨a,a₂,a₀,ia⟩ := liftSpine i p b (tri w 1) s ((left w).trans l) ((top w).trans u)
  obtain ⟨v,v₀,v₁,iv⟩ := liftRight i (still x) (a ≫ edgeRestriction C 1)
    (tri w 0) (by rw [(faceEnds a).2.1,a₀,t,tgt,stillEnd]) good
    ((right w).trans r) (by rw [← Category.assoc,ia,seam])
  obtain ⟨z,j,k⟩ := Square.glue v a v₁
  refine ⟨z,by rw [← left,k,a₂],by rw [← right,j,v₀],by rw [← top,k,a₀],?_⟩
  apply Square.ext <;> rw [triPre]
  · rw [j,iv]
  · rw [k,ia]

variable {V U : SSet.{u+1}}
/-- Extend a family of squares with three prescribed sides over a union of two faces. -/
lemma squarePair (j : Z ⟶ X) (i : U ⟶ V) [Mono j] [Mono i]
    (p : X ⊗ V ⟶ Arr C) (x : X ⊗ V ⟶ C) (b : X ⊗ V ⟶ Arr C)
    (a : Z ⊗ V ⟶ Arr (Arr C)) (d : X ⊗ U ⟶ Arr (Arr C))
    (s : p ≫ tgt _ = b ≫ src _) (t : b ≫ tgt _ = x)
    (e : (Z ◁ i) ≫ a = (j ▷ U) ≫ d)
    (la : a ≫ act (src C) = (j ▷ V) ≫ p)
    (ra : a ≫ act (tgt C) = (j ▷ V) ≫ still x)
    (ua : a ≫ tgt _ = (j ▷ V) ≫ b)
    (ld : d ≫ act (src C) = (X ◁ i) ≫ p)
    (rd : d ≫ act (tgt C) = (X ◁ i) ≫ still x)
    (ud : d ≫ tgt _ = (X ◁ i) ≫ b) :
    ∃ z : X ⊗ V ⟶ Arr (Arr C), z ≫ act (src C) = p ∧ z ≫ act (tgt C) = still x ∧
      z ≫ tgt _ = b ∧ (j ▷ V) ≫ z = a ∧ (X ◁ i) ≫ z = d := by
  obtain ⟨w,h⟩ := Generation.FilteredShape.gluePartial j i a d e
  obtain ⟨z,l,r,u,k⟩ := squareLift _ p x b w s t
    ((h _ _).mpr ⟨la,ld⟩) ((h _ _).mpr ⟨ra,rd⟩) ((h _ _).mpr ⟨ua,ud⟩)
    (FreeCofiber.stillGood _)
  have g := (h (𝟙 _) z).mp (by rw [Category.comp_id]; exact k.symm)
  rw [Category.comp_id,Category.comp_id] at g
  exact ⟨z,l,r,u,g.1.symm,g.2.symm⟩

lemma boxPath (i : Y ⟶ X) [Mono i]
    (a d : X ⟶ Arr (Arr C)) (x : X ⟶ C)
    (e : i ≫ a = i ≫ d)
    (l : a ≫ act (src C) = d ≫ act (src C))
    (ra : a ≫ act (tgt C) = still x)
    (rd : d ≫ act (tgt C) = still x)
    (t : a ≫ tgt _ = d ≫ tgt _) :
    ∃ z : X ⊗ I₁ ⟶ Arr (Arr C),
      z ≫ act (src C) = fst _ _ ≫ d ≫ act (src C) ∧
      z ≫ act (tgt C) = fst _ _ ≫ still x ∧ z ≫ tgt _ = fst _ _ ≫ d ≫ tgt _ ∧
      ι₀ ≫ z = a ∧ ι₁ ≫ z = d ∧ (i ▷ I₁) ≫ z = fst _ _ ≫ i ≫ d := by
  have s : (d ≫ act (src C)) ≫ tgt _ = (d ≫ tgt _) ≫ src C := ev d _ 1
  have k : (d ≫ tgt _) ≫ tgt C = x := by rw [tgt,← ev,show d ≫ act (evalAt C 1 1) = _ from rd,stillEnd]
  obtain ⟨z,L,R,H,E,F⟩ := squarePair i ∂Δ[1].ι (fst _ _ ≫ d ≫ act (src C))
    (fst _ _ ≫ x) (fst _ _ ≫ d ≫ tgt _) (fst _ _ ≫ i ≫ d) (MotKan.both a d)
    (by rw [Category.assoc,s,Category.assoc (fst _ _) (d ≫ tgt _)]) (by rw [Category.assoc,k])
    (MotKan.both_ext e.symm rfl) rfl
    (by rw [Category.assoc,Category.assoc,rd,← stillPre]; rfl) rfl
    (MotKan.both_ext l rfl) (by rw [← stillPre]; exact MotKan.both_ext ra rd)
    (MotKan.both_ext t rfl)
  rw [← stillPre] at R
  exact ⟨z,L,R,H,congrArg (MotKan.ins X 0 ≫ ·) F,congrArg (MotKan.ins X 1 ≫ ·) F,E⟩

lemma moveStem (i : Y ⟶ X) (j : U ⟶ V) [Mono i] [Mono j]
    (b : X ⊗ V ⟶ Arr C) (a : Y ⊗ V ⟶ Arr (Arr C))
    (l : a ≫ act (src C) = (i ▷ V) ≫ still (b ≫ src C))
    (r : a ≫ act (tgt C) = (i ▷ V) ≫ still (b ≫ tgt C))
    (t : a ≫ tgt _ = (i ▷ V) ≫ b)
    (u : (Y ◁ j) ≫ a = (i ▷ U) ≫ (X ◁ j) ≫ still b) :
    ∃ z : X ⊗ V ⟶ Arr (Arr C), z ≫ act (src C) = still (b ≫ src C) ∧
      z ≫ act (tgt C) = still (b ≫ tgt C) ∧ z ≫ tgt _ = b ∧
      (i ▷ V) ≫ z = a ∧ (X ◁ j) ≫ z = (X ◁ j) ≫ still b :=
  squarePair i j _ _ _ _ _ (stillEnd _ _) rfl u l r t
    (by rw [Category.assoc,stillPost]) (by rw [Category.assoc,stillPost])
    (by rw [Category.assoc,tgt,stillEnd])

open Generation.Fat

def flow (h : I₁ ⊗ X ⟶ X) (V : SSet.{u+1}) : X ⊗ V ⟶ Arr (X ⊗ V) :=
  curry ((α_ _ _ _).inv ≫ (h ▷ V))

lemma flowEnd (h : I₁ ⊗ X ⟶ X) (V : SSet.{u+1}) (n : Fin 2) :
    flow h V ≫ evalAt _ 1 n = ((atEnd n _ ≫ h) ▷ V) := by
  rw [flow,← end_uncurry,uncurry_curry,comp_whiskerRight]; rfl

omit [C.Quasicategory] in
lemma flowSnd (h : I₁ ⊗ X ⟶ X) (x : V ⟶ C) :
    flow h V ≫ act (snd _ _ ≫ x) = still (snd _ _ ≫ x) := by
  apply uncurry_injective
  rw [flow,act,uncurry_natural_right,uncurry_curry,still,uncurry_curry]; rfl

lemma flowPre (h : I₁ ⊗ X ⟶ X) (i : U ⟶ V) :
    (X ◁ i) ≫ flow h V = flow h U ≫ act (X ◁ i) := by
  apply uncurry_injective
  rw [flow,flow,act,uncurry_natural_right,uncurry_curry,uncurry_natural_left,uncurry_curry]; rfl

abbrev pin (x : Vertex X) := SSet.const (X := pt) x

lemma flowPin (h : I₁ ⊗ X ⟶ X) (v : Vertex X)
    (hv : (I₁ ◁ pin v) ≫ h = snd _ _ ≫ pin v) (V : SSet.{u+1}) :
    (pin v ▷ V) ≫ flow h V = still (pin v ▷ V) := by
  apply uncurry_injective
  rw [flow,uncurry_natural_left,uncurry_curry,still,uncurry_curry]
  change (α_ _ _ _).inv ≫ (((I₁ ◁ pin v) ≫ h) ▷ V) = _
  rw [hv]; rfl

/-- Extend the prescribed terminal leg while retaining the legs over the parameter boundary. -/
lemma fillBase (h : I₁ ⊗ X ⟶ X) (v : Vertex X)
    (h₀ : atEnd 0 _ ≫ h = 𝟙 _) (h₁ : atEnd 1 _ ≫ h = SSet.const v)
    (hv : (I₁ ◁ pin v) ≫ h = snd _ _ ≫ pin v)
    (i : U ⟶ V) [Mono i] (f : X ⟶ C) (x : V ⟶ C) (a : V ⟶ Arr C)
    (b : X ⊗ U ⟶ Arr C)
    (s : a ≫ src _ = SSet.const (f.app _ v)) (t : a ≫ tgt _ = x)
    (l : b ≫ src _ = fst _ _ ≫ f) (r : b ≫ tgt _ = snd _ _ ≫ i ≫ x)
    (e : (pin v ▷ U) ≫ b = snd _ _ ≫ i ≫ a) :
    ∃ d : X ⊗ V ⟶ Arr C, d ≫ src _ = fst _ _ ≫ f ∧ d ≫ tgt _ = snd _ _ ≫ x ∧
      (pin v ▷ V) ≫ d = snd _ _ ≫ a ∧ (X ◁ i) ≫ d = b := by
  have : Mono (pin v) := ⟨fun _ _ _ => SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
  obtain ⟨z,L,R,_,E,F⟩ := squarePair (pin v) i (flow h V ≫ act (fst _ _ ≫ f))
    (snd _ _ ≫ x) (snd _ _ ≫ a) (still (snd _ _ ≫ a)) (flow h U ≫ act b)
    (by rw [tgt,ev,flowEnd,h₁,Category.assoc,s,comp_const]
        change SSet.const v ≫ f = _
        rw [const_comp])
    (by rw [Category.assoc,t])
    (by rw [← Category.assoc,flowPin h v hv,stillPost,e,stillPre]; rfl)
    (by rw [← Category.assoc,flowPin h v hv,stillPost,stillPost,Category.assoc,s,comp_const]
        change still _ = still (SSet.const v ≫ f)
        rw [const_comp])
    (by rw [stillPost,Category.assoc,t,stillPre]; rfl)
    (stillEnd _ _)
    (by rw [actComp,l,← Category.assoc,flowPre,actComp]; rfl)
    (by rw [actComp,r,flowSnd,stillPre]; rfl)
    (by rw [tgt,ev,flowEnd,h₁]
        change ((toUnit X ≫ pin v) ▷ U) ≫ b = _
        rw [comp_whiskerRight,Category.assoc,e]; rfl)
  refine ⟨z ≫ src _,?_,?_,?_,?_⟩
  · rw [src,← ev,L,ev,flowEnd,h₀,id_whiskerRight,Category.id_comp]
  · rw [src,← ev,R,stillEnd]
  · rw [← Category.assoc,E,src,stillEnd]
  · rw [← Category.assoc,F,src,ev,flowEnd,h₀,id_whiskerRight,Category.id_comp]

open GeoVolumeTwo.MotCompact.Forward

lemma extendStem (i : Y ⟶ X) (j : U ⟶ V) [Mono i] [Mono j]
    (b : X ⊗ V ⟶ Arr C) (a : (Y ⊗ V) ⊗ I₁ ⟶ Arr C)
    (l : a ≫ src C = fst _ _ ≫ (i ▷ V) ≫ b ≫ src C)
    (r : a ≫ tgt C = fst _ _ ≫ (i ▷ V) ≫ b ≫ tgt C)
    (t : ι₁ ≫ a = (i ▷ V) ≫ b)
    (u : ((Y ◁ j) ▷ I₁) ≫ a = fst _ _ ≫ (Y ◁ j) ≫ (i ▷ V) ≫ b) :
    ∃ z : (X ⊗ V) ⊗ I₁ ⟶ Arr C, z ≫ src C = fst _ _ ≫ b ≫ src C ∧
      z ≫ tgt C = fst _ _ ≫ b ≫ tgt C ∧ ι₁ ≫ z = b ∧
      ((i ▷ V) ▷ I₁) ≫ z = a ∧ (X ◁ j) ≫ ι₀ ≫ z = (X ◁ j) ≫ b := by
  obtain ⟨z,L,R,T,A,D⟩ := moveStem i j b (back a)
    (turnInj (by rw [turnPost,turned,l,turnPre,turn,still,uncurry_curry]; rfl))
    (turnInj (by rw [turnPost,turned,r,turnPre,turn,still,uncurry_curry]; rfl))
    (by rw [← MotCompact.Forward.finish,turned,t])
    (turnInj (by rw [turnPre,turned,u,turnPre,turnPre,turn,still,uncurry_curry]; rfl))
  exact ⟨turn z,by rw [← turnPost,L,turn,still,uncurry_curry]; rfl,
    by rw [← turnPost,R,turn,still,uncurry_curry]; rfl,
    by rw [MotCompact.Forward.finish,T],by rw [← turnPre,A,turned],
    by rw [MotCompact.Forward.start,← Category.assoc,D,Category.assoc,src,stillEnd]⟩

lemma wallPath (i : Y ⟶ X) [Mono i]
    (a d : I₁ ⊗ X ⟶ Arr C) (x : X ⟶ C)
    (e : (I₁ ◁ i) ≫ a = (I₁ ◁ i) ≫ d)
    (l : a ≫ src C = d ≫ src C)
    (ra : a ≫ tgt C = snd _ _ ≫ x)
    (rd : d ≫ tgt C = snd _ _ ≫ x)
    (t : atEnd 1 _ ≫ a = atEnd 1 _ ≫ d) :
    ∃ z : (I₁ ⊗ X) ⊗ I₁ ⟶ Arr C,
      z ≫ src C = fst _ _ ≫ d ≫ src C ∧
      z ≫ tgt C = fst _ _ ≫ d ≫ tgt C ∧
      (atEnd 1 X ▷ I₁) ≫ z = fst _ _ ≫ atEnd 1 X ≫ d ∧
      ι₀ ≫ z = a ∧ ι₁ ≫ z = d ∧ ((I₁ ◁ i) ▷ I₁) ≫ z = fst _ _ ≫ (I₁ ◁ i) ≫ d := by
  obtain ⟨z,L,R,H,A,D,E⟩ := boxPath i (curry a) (curry d) x
    (uncurry_injective (by rw [uncurry_natural_left,uncurry_natural_left,uncurry_curry,uncurry_curry,e]))
    (uncurry_injective (by rw [act,uncurry_natural_right,uncurry_natural_right,uncurry_curry,uncurry_curry,l]))
    (by rw [act,← curry_natural_right,ra]; rfl)
    (by rw [act,← curry_natural_right,rd]; rfl)
    (by rw [tgt,← end_uncurry,← end_uncurry,uncurry_curry,uncurry_curry,t])
  refine ⟨(α_ _ _ _).hom ≫ uncurry z,?_,?_,?_,?_,?_,?_⟩
  · rw [Category.assoc,← uncurry_natural_right,show z ≫ _ = _ from L,uncurry_natural_left,
      act,uncurry_natural_right,uncurry_curry]; rfl
  · rw [Category.assoc,← uncurry_natural_right,show z ≫ _ = _ from R,uncurry_natural_left,
      still,uncurry_curry,rd]; rfl
  · change atEnd 1 _ ≫ uncurry z = _
    rw [end_uncurry,show z ≫ _ = _ from H,tgt,← end_uncurry,uncurry_curry]
  · change (I₁ ◁ ι₀) ≫ uncurry z = _
    rw [← uncurry_natural_left,A,uncurry_curry]
  · change (I₁ ◁ ι₁) ≫ uncurry z = _
    rw [← uncurry_natural_left,D,uncurry_curry]
  · change (α_ _ _ _).hom ≫ (I₁ ◁ (i ▷ I₁)) ≫ uncurry z = _
    rw [← uncurry_natural_left,E,uncurry_natural_left,uncurry_natural_left,uncurry_curry]; rfl

variable {J N K' W S' : SSet.{u+1}}

/-- Two families on the cone agreeing at its tip are homotopic relative to their common boundary. -/
lemma conePath {o : pt ⟶ N} {l : I₁ ⊗ J ⟶ N}
    (P : IsPushout (toUnit J) (atEnd 1 J) o l) (i : U ⟶ V) [Mono i]
    (a d : N ⊗ V ⟶ Arr C) (x : V ⟶ C)
    (e : (N ◁ i) ≫ a = (N ◁ i) ≫ d)
    (s : a ≫ src C = d ≫ src C)
    (ra : a ≫ tgt C = snd _ _ ≫ x)
    (rd : d ≫ tgt C = snd _ _ ≫ x)
    (t : (o ▷ V) ≫ a = (o ▷ V) ≫ d) :
    ∃ z : (N ⊗ V) ⊗ I₁ ⟶ Arr C,
      z ≫ src C = fst _ _ ≫ d ≫ src C ∧
      z ≫ tgt C = fst _ _ ≫ d ≫ tgt C ∧
      ι₀ ≫ z = a ∧ ι₁ ≫ z = d ∧ ((N ◁ i) ▷ I₁) ≫ z = fst _ _ ≫ (N ◁ i) ≫ d := by
  let r := (α_ I₁ J V).inv ≫ (l ▷ V)
  have : Mono (J ◁ i) := FreeCofiber.monoLeft _ _
  obtain ⟨z,L,R,H,A,D,E⟩ := wallPath (J ◁ i) (r ≫ a) (r ≫ d) (snd _ _ ≫ x)
    (by change ((α_ I₁ J U).inv ≫ (l ▷ U)) ≫ (N ◁ i) ≫ a =
          ((α_ I₁ J U).inv ≫ (l ▷ U)) ≫ (N ◁ i) ≫ d
        rw [e])
    (by rw [Category.assoc,s,Category.assoc]; rfl)
    (by rw [Category.assoc,ra]; rfl) (by rw [Category.assoc,rd]; rfl)
    (by change ((atEnd 1 J ≫ l) ▷ V) ≫ a = ((atEnd 1 J ≫ l) ▷ V) ≫ d
        rw [← P.w,comp_whiskerRight,Category.assoc,t,Category.assoc])
  let p := (P.map (tensorRight V)).map (tensorRight I₁)
  have h : ((toUnit J ▷ V) ▷ I₁) ≫ fst _ _ ≫ (o ▷ V) ≫ d =
      ((atEnd 1 J ▷ V) ▷ I₁) ≫ ((α_ I₁ J V).hom ▷ I₁) ≫ z := by
    change fst _ _ ≫ ((toUnit J ≫ o) ▷ V) ≫ d = (atEnd 1 _ ▷ I₁) ≫ z
    rw [P.w,H]; rfl
  obtain ⟨w,m,n⟩ := p.exists_desc _ _ h
  change ((o ▷ V) ▷ I₁) ≫ w = _ at m
  change ((l ▷ V) ▷ I₁) ≫ w = _ at n
  refine ⟨w,p.hom_ext ?_ ?_,p.hom_ext ?_ ?_,(P.map (tensorRight V)).hom_ext ?_ ?_,
    (P.map (tensorRight V)).hom_ext ?_ ?_,((P.map (tensorRight U)).map (tensorRight I₁)).hom_ext ?_ ?_⟩
  · erw [← Category.assoc,m]; rfl
  · erw [← Category.assoc,n,Category.assoc,L]; rfl
  · erw [← Category.assoc,m]; rfl
  · erw [← Category.assoc,n,Category.assoc,R]; rfl
  · change ι₀ ≫ ((o ▷ V) ▷ I₁) ≫ w = _
    erw [m,t]; rfl
  · change ι₀ ≫ ((l ▷ V) ▷ I₁) ≫ w = _
    rw [n,ι₀_comp_assoc,A]; rfl
  · change ι₁ ≫ ((o ▷ V) ▷ I₁) ≫ w = _
    rw [m]; rfl
  · change ι₁ ≫ ((l ▷ V) ▷ I₁) ≫ w = _
    rw [n,ι₁_comp_assoc,D]; rfl
  · change ((pt ◁ i) ▷ I₁) ≫ ((o ▷ V) ▷ I₁) ≫ w = _
    rw [m]; rfl
  · change (((I₁ ⊗ J) ◁ i) ▷ I₁) ≫ ((l ▷ V) ▷ I₁) ≫ w = _
    rw [n]
    change ((α_ _ _ _).hom ▷ I₁) ≫ ((I₁ ◁ (J ◁ i)) ▷ I₁) ≫ z = _
    rw [E]; rfl

lemma pushPath {i : J ⟶ K'} [Mono i] {j : J ⟶ N} {k : K' ⟶ W} {m : N ⟶ W}
    (Q : IsPushout i j k m) (u : U ⟶ V) [Mono u]
    (d : W ⊗ V ⟶ Arr C) (a : (N ⊗ V) ⊗ I₁ ⟶ Arr C)
    (s : a ≫ src C = fst _ _ ≫ ((m ▷ V) ≫ d) ≫ src C)
    (r : a ≫ tgt C = fst _ _ ≫ ((m ▷ V) ≫ d) ≫ tgt C)
    (t : ι₁ ≫ a = (m ▷ V) ≫ d)
    (e : ((N ◁ u) ▷ I₁) ≫ a = fst _ _ ≫ (N ◁ u) ≫ (m ▷ V) ≫ d) :
    ∃ z : (W ⊗ V) ⊗ I₁ ⟶ Arr C,
      z ≫ src C = fst _ _ ≫ d ≫ src C ∧ z ≫ tgt C = fst _ _ ≫ d ≫ tgt C ∧
      ι₁ ≫ z = d ∧ (W ◁ u) ≫ ι₀ ≫ z = (W ◁ u) ≫ d ∧
      (m ▷ V) ≫ ι₀ ≫ z = ι₀ ≫ a := by
  have c : (j ▷ V) ≫ (m ▷ V) ≫ d = (i ▷ V) ≫ (k ▷ V) ≫ d := by
    rw [← Category.assoc,← comp_whiskerRight,← Q.w,comp_whiskerRight,Category.assoc]
  obtain ⟨b,L,R,T,A,D⟩ := extendStem i u ((k ▷ V) ≫ d) (((j ▷ V) ▷ I₁) ≫ a)
    (by rw [Category.assoc,s,← Category.assoc (i ▷ V),← c]; rfl)
    (by rw [Category.assoc,r,← Category.assoc (i ▷ V),← c]; rfl)
    (by rw [ι₁_comp_assoc,t,c])
    (by change ((j ▷ U) ▷ I₁) ≫ ((N ◁ u) ▷ I₁) ≫ a = _
        rw [e,← c]; rfl)
  let p := (Q.map (tensorRight V)).map (tensorRight I₁)
  obtain ⟨w,g,h⟩ := p.exists_desc _ _ A
  change ((k ▷ V) ▷ I₁) ≫ w = b at g
  change ((m ▷ V) ▷ I₁) ≫ w = a at h
  refine ⟨w,p.hom_ext ?_ ?_,p.hom_ext ?_ ?_,(Q.map (tensorRight V)).hom_ext ?_ ?_,
    (Q.map (tensorRight U)).hom_ext ?_ ?_,?_⟩
  · erw [← Category.assoc,g,L]; rfl
  · erw [← Category.assoc,h,s]; rfl
  · erw [← Category.assoc,g,R]; rfl
  · erw [← Category.assoc,h,r]; rfl
  · change ι₁ ≫ ((k ▷ V) ▷ I₁) ≫ w = _
    rw [g,T]; rfl
  · change ι₁ ≫ ((m ▷ V) ▷ I₁) ≫ w = _
    rw [h,t]; rfl
  · change (K' ◁ u) ≫ ι₀ ≫ ((k ▷ V) ▷ I₁) ≫ w = _
    rw [g,D]; rfl
  · change ι₀ ≫ ((N ◁ u) ▷ I₁) ≫ ((m ▷ V) ▷ I₁) ≫ w = _
    rw [h,e]; rfl
  · rw [← ι₀_comp_assoc,h]

/-- A strict pushout and a pushout with the cone on the overlap, together with the comparison. -/
structure Attachment (J K' X S' N W : SSet.{u+1}) where
  i : J ⟶ K'
  mon : Mono i
  j : J ⟶ X
  k : K' ⟶ S'
  m : X ⟶ S'
  strict : IsPushout i j k m
  o : pt ⟶ N
  l : I₁ ⊗ J ⟶ N
  cone : IsPushout (toUnit J) (atEnd 1 J) o l
  k' : K' ⟶ W
  m' : N ⟶ W
  exp : IsPushout i (atEnd 0 J ≫ l) k' m'
  v : Vertex X
  h : I₁ ⊗ X ⟶ X
  start : atEnd 0 _ ≫ h = 𝟙 _
  stop : atEnd 1 _ ≫ h = SSet.const v
  fixed : (I₁ ◁ pin v) ≫ h = snd _ _ ≫ pin v
  q : N ⟶ X
  qo : o ≫ q = pin v
  ql : (atEnd 0 J ≫ l) ≫ q = j
  p : W ⟶ S'
  pk : k' ≫ p = k
  pm : m' ≫ p = q ≫ m

namespace Attachment
variable (A : Attachment J K' X S' N W) (f : S' ⟶ C)

lemma adjustCone (u : U ⟶ V) [Mono u]
    (a : U ⟶ cocones f) (d : V ⟶ cocones (A.p ≫ f))
    (x : u ≫ d ≫ tip _ = a ≫ tip _)
    (e : (W ◁ u) ≫ arm d = (A.p ▷ U) ≫ arm a) :
    ∃ (b : X ⊗ V ⟶ Arr C) (z : (W ⊗ V) ⊗ I₁ ⟶ Arr C),
      b ≫ src C = fst _ _ ≫ A.m ≫ f ∧ b ≫ tgt C = snd _ _ ≫ d ≫ tip _ ∧
      (X ◁ u) ≫ b = (A.m ▷ U) ≫ arm a ∧
      z ≫ src C = fst _ _ ≫ arm d ≫ src C ∧ z ≫ tgt C = fst _ _ ≫ arm d ≫ tgt C ∧
      ι₁ ≫ z = arm d ∧ (W ◁ u) ≫ ι₀ ≫ z = (W ◁ u) ≫ arm d ∧
      (A.m' ▷ V) ≫ ι₀ ≫ z = (A.q ▷ V) ≫ b := by
  have := A.mon
  let D := (A.m' ▷ V) ≫ arm d
  have ds : D ≫ src C = fst _ _ ≫ A.q ≫ A.m ≫ f := by
    unfold D
    rw [Category.assoc,(armEnds d).1]
    change fst _ _ ≫ A.m' ≫ A.p ≫ f = _
    rw [← Category.assoc A.m',A.pm,Category.assoc A.q]
  have dt : D ≫ tgt C = snd _ _ ≫ d ≫ tip _ := by
    rw [show D = _ from rfl,Category.assoc,(armEnds d).2]; rfl
  have de : (N ◁ u) ≫ D = (A.q ▷ U) ≫ (A.m ▷ U) ≫ arm a := by
    change (A.m' ▷ U) ≫ (W ◁ u) ≫ arm d = _
    rw [e,← Category.assoc,← comp_whiskerRight,A.pm,comp_whiskerRight,Category.assoc]
  let w := (λ_ V).inv ≫ (A.o ▷ V) ≫ D
  have ow : snd pt V ≫ w = (A.o ▷ V) ≫ D := by
    change (λ_ V).hom ≫ (λ_ V).inv ≫ _ = _
    rw [Iso.hom_inv_id_assoc]
  obtain ⟨b,bs,bt,bo,bu⟩ := fillBase A.h A.v A.start A.stop A.fixed u
    (A.m ≫ f) (d ≫ tip _) w ((A.m ▷ U) ≫ arm a)
    (by unfold w; rw [Category.assoc,Category.assoc,ds]
        change toUnit V ≫ A.o ≫ A.q ≫ A.m ≫ f = _
        rw [← Category.assoc A.o,A.qo,pin,const_comp,comp_const])
    (by unfold w; rw [Category.assoc,Category.assoc,dt]; rfl)
    (by rw [Category.assoc,(armEnds a).1]; rfl)
    (by rw [Category.assoc,(armEnds a).2,x]; rfl)
    (by change _ = (pt ◁ u) ≫ snd pt V ≫ w
        rw [ow]
        change _ = (A.o ▷ U) ≫ (N ◁ u) ≫ D
        rw [de,← Category.assoc (A.o ▷ U),← comp_whiskerRight,A.qo])
  obtain ⟨g,l,r,t₀,t₁,gu⟩ := conePath A.cone u ((A.q ▷ V) ≫ b) D (d ≫ tip _)
    (by change (A.q ▷ U) ≫ (X ◁ u) ≫ b = _
        rw [bu,de])
    (by rw [Category.assoc,bs,ds]; rfl)
    (by rw [Category.assoc,bt]; rfl) dt
    (by rw [← Category.assoc,← comp_whiskerRight,A.qo,bo,ow])
  obtain ⟨z,L,R,T,H,E⟩ := pushPath A.exp u (arm d) g l r t₁ gu
  exact ⟨b,z,bs,bt,bu,L,R,T,H,E.trans t₀⟩

/-- Straighten the expanded family to the restriction of a strict family, fixing the apex. -/
lemma normalize (u : U ⟶ V) [Mono u]
    (a : U ⟶ cocones f) (d : V ⟶ cocones (A.p ≫ f))
    (x : u ≫ d ≫ tip _ = a ≫ tip _)
    (e : (W ◁ u) ≫ arm d = (A.p ▷ U) ≫ arm a) :
    ∃ (b : V ⟶ cocones f) (z : (W ⊗ V) ⊗ I₁ ⟶ Arr C),
      b ≫ tip _ = d ≫ tip _ ∧ u ≫ b = a ∧
      z ≫ src C = fst _ _ ≫ arm d ≫ src C ∧ z ≫ tgt C = fst _ _ ≫ arm d ≫ tgt C ∧
      ι₁ ≫ z = arm d ∧ ι₀ ≫ z = (A.p ▷ V) ≫ arm b := by
  obtain ⟨b,z,bs,bt,bu,L,R,T,H,E⟩ := A.adjustCone f u a d x e
  let g := ι₀ ≫ z
  have gs : g ≫ src _ = fst _ _ ≫ A.p ≫ f := by
    unfold g; rw [Category.assoc,L,ι₀_fst_assoc,(armEnds d).1]
  have gt : g ≫ tgt _ = snd _ _ ≫ d ≫ tip _ := by
    unfold g; rw [Category.assoc,R,ι₀_fst_assoc,(armEnds d).2]
  have w : (A.i ▷ V) ≫ (A.k' ▷ V) ≫ g = (A.j ▷ V) ≫ b := by
    rw [← Category.assoc,← comp_whiskerRight,A.exp.w,comp_whiskerRight,Category.assoc]
    unfold g
    rw [E,← Category.assoc,← comp_whiskerRight,A.ql]
  obtain ⟨c,k,m⟩ := (A.strict.map (tensorRight V)).exists_desc _ _ w
  change (A.k ▷ V) ≫ c = _ at k
  change (A.m ▷ V) ≫ c = _ at m
  obtain ⟨D,hD,cD⟩ := Generation.Fat.realize f (d ≫ tip _) c
    ((A.strict.map (tensorRight V)).hom_ext
      (by erw [← Category.assoc,k,Category.assoc,gs]
          change fst _ _ ≫ A.k' ≫ A.p ≫ f = _
          rw [← Category.assoc A.k',A.pk]; rfl)
      (by erw [← Category.assoc,m,bs]; rfl))
    ((A.strict.map (tensorRight V)).hom_ext
      (by erw [← Category.assoc,k,Category.assoc,gt]; rfl)
      (by erw [← Category.assoc,m,bt]; rfl))
  refine ⟨D,z,hD,coneExt (by rw [Category.assoc,hD,x]) ?_,L,R,T,?_⟩
  · rw [armPre,cD]
    apply (A.strict.map (tensorRight U)).hom_ext
    · change (K' ◁ u) ≫ (A.k ▷ V) ≫ c = (A.k ▷ U) ≫ arm a
      rw [k]
      change (A.k' ▷ U) ≫ (W ◁ u) ≫ ι₀ ≫ z = _
      rw [H,e,← Category.assoc,← comp_whiskerRight,A.pk]
    · change (X ◁ u) ≫ (A.m ▷ V) ≫ c = _
      rw [m,bu]; rfl
  · rw [cD]
    apply (A.exp.map (tensorRight V)).hom_ext
    · change (A.k' ▷ V) ≫ g = (A.k' ▷ V) ≫ (A.p ▷ V) ≫ c
      rw [← Category.assoc (A.k' ▷ V) (A.p ▷ V),← comp_whiskerRight,A.pk,k]
    · change (A.m' ▷ V) ≫ ι₀ ≫ z = (A.m' ▷ V) ≫ (A.p ▷ V) ≫ c
      rw [E,← Category.assoc (A.m' ▷ V),← comp_whiskerRight,A.pm,comp_whiskerRight,Category.assoc,m]

omit [C.Quasicategory] in
lemma restrict :
    ∃ F : cocones f ⟶ cocones (A.p ≫ f), F ≫ tip _ = tip f ∧
      ∀ {T : SSet.{u+1}} (a : T ⟶ cocones f), arm (a ≫ F) = (A.p ▷ T) ≫ arm a := by
  obtain ⟨F,h,k⟩ := Generation.Fat.realize (A.p ≫ f) (tip f)
    ((A.p ▷ _) ≫ arm (𝟙 (cocones f)))
    (by rw [Category.assoc,(armEnds _).1]; rfl)
    (by rw [Category.assoc,(armEnds _).2]; rfl)
  refine ⟨F,h,fun {T} a => ?_⟩
  rw [armPre,k]
  have e := armPre (𝟙 (cocones f)) a
  rw [Category.comp_id] at e
  rw [e]; rfl

open SSet.HomotopyCategory

/-- The deformation at a single cocone lies over an identity, hence gives an equivalence.
Relative straightening then reflects initiality of this restriction. -/
lemma transfer (d : Vertex (cocones (A.p ≫ f))) (hd : IsColimit _ d) :
    ∃ b, IsColimit f b ∧ apex f b = apex _ d := by
  obtain ⟨F,ft,fa⟩ := A.restrict f
  let i := (⊥ : pt.Subcomplex).ι
  obtain ⟨B,z,hB,_,L,R,T,H⟩ := A.normalize f i (Subcomplex.isInitialBot.to _) (SSet.const d)
    (Subcomplex.isInitialBot.hom_ext _ _) (curry_injective (Subcomplex.isInitialBot.hom_ext _ _))
  let b := B.app (op ⦋0⦌) PUnit.unit
  have eb : B = SSet.const b := by
    unfold b
    rw [← SSet.const_comp,show SSet.const (X := pt) PUnit.unit = 𝟙 _ from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
  have ax : apex f b = apex _ d := by
    rw [eb,const_comp,const_comp] at hB
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app hB (op ⦋0⦌)) PUnit.unit
    rw [constVertex,constVertex] at k
    exact k
  have liftBack : ∀ {U V : SSet.{u+1}} (u : U ⟶ V) [Mono u] (a : U ⟶ cocones f)
      (c : V ⟶ cocones (A.p ≫ f)), a ≫ F = u ≫ c → ∃ g, u ≫ g = a := by
    intro U V u _ a c m
    obtain ⟨g,_,_,k,_⟩ := A.normalize f u a c
      (by rw [← Category.assoc,← m,Category.assoc,ft])
      (by rw [← armPre,← m,fa])
    exact ⟨g,k⟩
  refine ⟨b,MotSmashColimits.reflect F liftBack b ?_,ax⟩
  let p := A.p ≫ f
  obtain ⟨G,g,k⟩ := Generation.Fat.realize p (SSet.const (X := pt ⊗ I₁) (apex _ d))
    ((α_ W pt I₁).inv ≫ z)
    (by rw [Category.assoc,L,(armEnds _).1]; rfl)
    (by rw [Category.assoc,R,(armEnds _).2,const_comp,comp_const,comp_const,comp_const]; rfl)
  have h₀ : ι₀ ≫ G = B ≫ F := by
    apply coneExt
    · rw [Category.assoc,g,comp_const,Category.assoc,ft,hB,const_comp]; rfl
    rw [armPre,k,fa]
    exact H
  have h₁ : ι₁ ≫ G = SSet.const d := by
    apply coneExt
    · rw [Category.assoc,g,comp_const,const_comp]; rfl
    rw [armPre,k]
    exact T
  let E := edgeOf (back G)
    (show back G ≫ src _ = SSet.const (F.app _ b) by
      rw [← MotCompact.Forward.start,turned,h₀,eb,const_comp])
    (show back G ≫ tgt _ = SSet.const d by rw [← MotCompact.Forward.finish,turned,h₁])
  have : (Mapping W C).Quasicategory := MotMappingCore.exponentials.2 _ _
  have : (cocones p).Quasicategory := pathsQuasi _ _
  have good : Good E.edge := by
    apply pathsGood
    change Good ((tip p).app _ (readSimplex (back G)))
    rw [readSimplex,← yonedaEquiv_comp,Category.assoc,back,uncurry_curry,Category.assoc,g,
      comp_const,comp_const]
    have w := readIdent (apex _ d)
    rw [ident,readSimplex,uncurry_curry,comp_const] at w
    rw [w]; exact goodConstant _ _
  have := (good_iff E).mp good
  exact MotSmashRawCalculation.Binary.initialIso (asIso (homMk E)).symm hd
end Attachment
end Fold
namespace Fold
open Prism Pointed
open SSet.HomotopyCategory
variable {J C : SSet.{u+1}} [C.Quasicategory]

lemma factor (f : J ⟶ C) (c : Vertex (cocones f)) (hc : IsColimit _ c)
    (x : Vertex C) (z : J ⟶ Arr C) (s : z ≫ src _ = f) (t : z ≫ tgt _ = SSet.const x) :
    ∃ (v : Vertex (Arr C)) (a : J ⟶ Tri C),
      (src C).app _ v = apex _ c ∧ (tgt C).app _ v = x ∧
      a ≫ edgeRestriction C 2 = legs _ c ∧
      a ≫ edgeRestriction C 0 = SSet.const v ∧ a ≫ edgeRestriction C 1 = z := by
  let i := Limits.initial.to (pt.{u+1})
  have em : Limits.IsInitial (J ⊗ (⊥_ SSet.{u+1})) :=
    (Limits.initialIsInitial.isInitialObj (tensorLeft J))
  obtain ⟨D,w,_,_,ds,dt,l,r,m⟩ := Expansion.factorLegs i f c hc
    (SSet.const x) (fst _ _ ≫ z) (by rw [Category.assoc,s])
    (by rw [Category.assoc,t,comp_const,comp_const])
    (Limits.initial.to _) (Limits.initialIsInitial.hom_ext _ _) (Limits.initialIsInitial.hom_ext _ _) (em.to _) (em.hom_ext _ _) (em.hom_ext _ _) (em.hom_ext _ _)
  refine ⟨D.app _ PUnit.unit,(ρ_ J).inv ≫ w,?_,?_,?_,?_,?_⟩
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app ds (op ⦋0⦌)) PUnit.unit
    rw [constVertex] at h
    exact h
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app dt (op ⦋0⦌)) PUnit.unit
    rw [constVertex] at h
    exact h
  · rw [Category.assoc,l]; rfl
  · rw [Category.assoc,r,← Expansion.Assembly.unitEq D,comp_const,comp_const,constVertex]
  · rw [Category.assoc,m]; rfl

omit [C.Quasicategory] in
def asEdge {x y : Vertex C} (v : Vertex (Arr C))
    (s : (src C).app _ v = x) (t : (tgt C).app _ v = y) : Edge x y :=
  edgeOf (SSet.const v) (by rw [const_comp,s]) (by rw [const_comp,t])

omit [C.Quasicategory] in
lemma legComposite {x y z : Vertex C} (a : Edge x y) (b : Edge y z) (c : Edge x z)
    (u : J ⟶ Tri C) (v : Vertex J)
    (l : SSet.yonedaEquiv (Transport.unname ((u ≫ edgeRestriction C 2).app _ v)) = a.edge)
    (r : SSet.yonedaEquiv (Transport.unname ((u ≫ edgeRestriction C 0).app _ v)) = b.edge)
    (m : SSet.yonedaEquiv (Transport.unname ((u ≫ edgeRestriction C 1).app _ v)) = c.edge) :
    homMk a ≫ homMk b = homMk c := by
  apply homMk_comp_homMk
  refine Edge.CompStruct.mk (readSimplex (SSet.const (u.app _ v))) ?_ ?_ ?_
  · rw [readFace,const_comp]; exact l
  · rw [readFace,const_comp]; exact r
  · rw [readFace,const_comp]; exact m

def toward {m} (x : B.{u}.obj m) : seqB x ⟶ (Functor.const _).obj (nil two) where
  app _ := zero _ _
  naturality := fun _ _ _ => (to_nil _).trans (to_nil _).symm

def retractB : Δ[1] ⊗ B.{u} ⟶ B where
  app _ := ↾fun p => ⟨chain (toward p.2) (stdSimplex.asOrderHom p.1),by
    intro i
    let j := i.unop.toOrderHom 0
    have h := p.2.property i
    rw [show (K 2).map i p.2.val = nerveEquiv.symm ((seqB p.2).obj j) from ComposableArrows.ext₀ rfl] at h
    refine Eq.symm (show (K 2).map i (chain (toward p.2) (stdSimplex.asOrderHom p.1)) =
      nerveEquiv.symm (pick ((seqB p.2).obj j) (nil two) (stdSimplex.asOrderHom p.1 j))
      from ComposableArrows.ext₀ rfl) ▸ ?_
    unfold pick
    split
    · exact h
    · exact .inl rfl⟩
  naturality := by
    intro m l i
    apply ConcreteCategory.hom_ext
    intro p
    exact Subtype.ext (Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl))

lemma retractEnds :
    atEnd 0 _ ≫ retractB.{u} = 𝟙 _ ∧ atEnd 1 _ ≫ retractB.{u} = SSet.const baseVertex := by
  constructor <;> apply NatTrans.ext <;> funext m <;> apply ConcreteCategory.hom_ext <;>
    intro x <;> exact Subtype.ext (Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl))

lemma retractFixed :
    (Δ[1] ◁ SSet.const (X := pt) baseVertex.{u}) ≫ retractB =
      snd _ _ ≫ SSet.const baseVertex := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext
  rintro ⟨t,z⟩
  apply Subtype.ext
  apply Functor.hext
  · intro i
    change pick (nil two) (nil two) (stdSimplex.asOrderHom t i) = nil two
    unfold pick; split <;> rfl
  intro i j g
  have e : zero (nil two.{u+1}) (nil two) = 𝟙 _ := (to_nil _).symm
  change HEq (step (𝟙 (nil two)) (𝟙 (nil two)) (zero _ _) _ _ ((stdSimplex.asOrderHom t).monotone (leOfHom g))) (𝟙 (nil two))
  rw [e]
  have aux (a b : Fin 2) (h : a ≤ b) :
      HEq (step (𝟙 (nil two.{u+1})) (𝟙 _) (𝟙 _) a b h) (𝟙 (nil two.{u+1})) := by
    fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) h)
  exact aux _ _ _
end Fold

namespace Fold
open Pointed Families SSet.HomotopyCategory
variable {D : SSet.{u+1}} (q : domain ⟶ D)
abbrev j := rim.{u}.ι ≫ forgetB prod
abbrev diagProd := (forgetB prod ≫ basicIn) ≫ q
abbrev diagTotal := (forgetB total ≫ basicIn) ≫ q

def wall := (Δ[1] ◁ j.{u}) ≫ retractB
lemma wallEnds :
    atEnd 0 _ ≫ wall.{u} = j ∧ atEnd 1 _ ≫ wall.{u} = SSet.const baseVertex := by
  change j ≫ atEnd 0 _ ≫ retractB = j ∧ j ≫ atEnd 1 _ ≫ retractB = _
  rw [retractEnds.1,retractEnds.2,Category.comp_id,comp_const]
  exact ⟨rfl,rfl⟩

abbrev alphaZero := curry (wall ≫ basicIn ≫ q)
lemma alphaEnds :
    alphaZero q ≫ src D = rimDiagram q ∧ alphaZero q ≫ tgt D = SSet.const (zeroValue q) := by
  unfold alphaZero
  rw [src,tgt,← end_uncurry,← end_uncurry,uncurry_curry,← Category.assoc,wallEnds.1,
    ← Category.assoc (atEnd 1 _),wallEnds.2,const_comp]
  exact ⟨rfl,rfl⟩

lemma productLeg (i : Fin 2) :
    SSet.yonedaEquiv (Transport.unname ((rim.ι ≫ curry (overPrism prod_ok ≫ q)).app _
      (rimVertex i))) = ((edge (atom_ok i) prod_ok (axis i)).map q).edge := by
  change SSet.yonedaEquiv (Transport.unname ((curry (overPrism prod_ok ≫ q)).app _
    (rim.ι.app _ (rimVertex i)))) = _
  rw [leg_at_vertex]
  apply congrArg (q.app (op ⦋1⦌) ·)
  apply Subtype.ext
  refine ComposableArrows.ext₁ rfl rfl ?_
  rfl

lemma zeroLeg (i : Fin 2) :
    SSet.yonedaEquiv (Transport.unname ((alphaZero q).app _ (rimVertex i))) =
      ((edge (atom_ok i) nil_ok (toRoot i)).map q).edge := by
  rw [alphaZero,leg_at_vertex]
  apply congrArg (q.app (op ⦋1⦌) ·)
  apply Subtype.ext
  refine ComposableArrows.ext₁ rfl rfl ?_
  rfl

variable [D.Quasicategory]

lemma identify {N W : SSet.{u+1}} {o : pt ⟶ N} {l : Δ[1] ⊗ (rim : SSet) ⟶ N}
    {k : overB prod ⟶ W} {m : N ⟶ W}
    (P : IsPushout (toUnit (rim : SSet)) (atEnd 1 _) o l)
    (Q : IsPushout rim.ι (atEnd 0 _ ≫ l) k m)
    (g : W ⟶ D) (dk : k ≫ g = diagProd q)
    (d₀ : o ≫ m ≫ g = SSet.const (zeroValue q))
    (dl : l ≫ m ≫ g = uncurry (alphaZero q))
    (c : Vertex (cocones g)) (hc : IsColimit g c) :
    ∃ d, IsColimit (diagTotal q) d ∧ apex _ d = apex g c := by
  obtain ⟨r,ro,rl⟩ := P.exists_desc (pin baseVertex) wall
    (by rw [pin,comp_const,wallEnds.2])
  have rj : (atEnd 0 _ ≫ l) ≫ r = j := by rw [Category.assoc,rl,wallEnds.1]
  obtain ⟨p,pk,pm⟩ := Q.exists_desc (post collapse) (r ≫ pointB total)
    (by rw [← Category.assoc,rj]; exact fold_pushout.w.symm)
  let A : Attachment (rim : SSet) (overB prod) B (overB total) N W :=
    ⟨rim.ι,inferInstance,j,post collapse,pointB total,fold_pushout.flip,
      o,l,P,k,m,Q,baseVertex,retractB,retractEnds.1,retractEnds.2,retractFixed,
      r,ro,rj,p,pk,pm⟩
  have eq : g = A.p ≫ diagTotal q := by
    change g = p ≫ _
    apply Q.hom_ext
    · rw [dk,← Category.assoc,pk]; rfl
    rw [← Category.assoc,pm,Category.assoc]
    apply P.hom_ext
    · rw [d₀,← Category.assoc,ro,pin,const_comp]; rfl
    · rw [dl,alphaZero,uncurry_curry,← Category.assoc l r,rl]; rfl
  subst g
  have : (Mapping W D).Quasicategory := MotMappingCore.exponentials.2 _ _
  have : (cocones (A.p ≫ diagTotal q)).Quasicategory := pathsQuasi _ _
  exact A.transfer (diagTotal q) c hc

lemma assemble (hc : HasSmallColimits.{u+1,u} D) (hi : Initial (zeroValue q))
    (ht : Terminal (zeroValue q)) (hr : RimColimit q)
    (d : Vertex (cocones (diagProd q))) (hd : IsColimit _ d)
    (dx : apex _ d = productValue q) (dl : legs _ d = curry (overPrism prod_ok ≫ q))
    (e : Vertex (cocones (diagTotal q))) (he : IsColimit _ e)
    (ex : apex _ e = totalValue q) : Nonempty (WedgePushout q) := by
  obtain ⟨c,hc',a,ha,hu⟩ := hr
  have L := MotFilteredCompactClosure.legEnds _ d
  obtain ⟨v,w,vs,vt,w₂,w₀,w₁⟩ := factor (rimDiagram q) c hc'
    (productValue q) (rim.ι ≫ legs _ d)
    (by rw [Category.assoc,L.1]; rfl)
    (by rw [Category.assoc,L.2,dx,comp_const])
  obtain ⟨v',w',vs',vt',w₂',w₀',w₁'⟩ := factor (rimDiagram q) c hc'
    (zeroValue q) (alphaZero q) (alphaEnds q).1 (alphaEnds q).2
  obtain ⟨s,sl,sr⟩ := FreeCofiber.pairSpan v v' (vs.trans vs'.symm)
  obtain ⟨h,hh⟩ := hc _ (by infer_instance) s
  have branchL : Named (Motivic.branch 2 (by decide) ≫ s) = v := sl
  have branchR : Named (Motivic.branch 1 (by decide) ≫ s) = v' := sr
  obtain ⟨N,W,o,l,k,m,g,P,Q,dk,d₀,dL,cg,hg,ag⟩ :=
    spanExpansion hc (by infer_instance) (by infer_instance) rim.ι (diagProd q)
      c d _ _ v w hc' hd rfl dx vs vt w₂ w₀ w₁ (zeroValue q) s h _ hi ht branchL
      (by rw [branchR]; exact vt') hh rfl (alphaZero q) (alphaEnds q).1 (alphaEnds q).2
  obtain ⟨b,hb,ab⟩ := identify q P Q g dk d₀ dL cg hg
  refine ⟨⟨apex _ c,fun i => homMk (a i),hu,asEdge v vs vt,asEdge v' vs' vt',
    ?_,?_,s,?_,?_,h,hh,?_⟩⟩
  · intro i
    apply legComposite (a i) (asEdge v vs vt) ((edge (atom_ok i) prod_ok (axis i)).map q)
      w (rimVertex i)
    · rw [w₂]; exact ha i
    · rw [w₀,constVertex]; rfl
    · rw [w₁,dl]; exact productLeg q i
  · intro i
    apply legComposite (a i) (asEdge v' vs' vt') ((edge (atom_ok i) nil_ok (toRoot i)).map q)
      w' (rimVertex i)
    · rw [w₂']; exact ha i
    · rw [w₀',constVertex]; rfl
    · rw [w₁']; exact zeroLeg q i
  · change SSet.yonedaEquiv _ = SSet.yonedaEquiv (Transport.unname v)
    rw [← branchL,unname_named]
  · change SSet.yonedaEquiv _ = SSet.yonedaEquiv (Transport.unname v')
    rw [← branchR,unname_named]
  · rw [← ag,← ab,← ex]
    have : (Mapping (overB total) D).Quasicategory := MotMappingCore.exponentials.2 _ _
    have : (cocones (diagTotal q)).Quasicategory := pathsQuasi _ _
    obtain ⟨r⟩ := MotPointedSmash.Binary.zeroIso (z := b) (z' := e) hb he
    exact ⟨(mapHomotopyCategory (Generation.Fat.tip (diagTotal q))).mapIso r⟩

end Fold

open MotPointedSmash

/-- The binary fold conditional on the universal rim cocone. -/
theorem Pointed.fold_conditional (rimProof : Expected.rimColimit.{u}) : Expected.fold.{u} := by
  intro k _ M t ht hit y hy L R ls lf adj full F hf sm hs sep b h hcalc
  have hr := rimProof M t ht hit hy L R ls lf adj full F hf sm hs sep b h hcalc
  obtain ⟨_,hH,_⟩ := M.line.generated.1.1
  have : (Under y).Quasicategory := pathsQuasi _ _
  let A := Under y ⊗ Under y
  have : (Mapping A (Under y)).Quasicategory := MotMappingCore.exponentials.2 _ _
  have col : HasSmallColimits.{u+1,u} (Mapping A (Under y)) := by
    intro J hJ f
    obtain ⟨c,u,_⟩ := Family.jointOfFamily 0 f
      (MotSmashColimits.basedColimits M.line.generated.1.2 y J hJ)
    exact ⟨c,u⟩
  obtain ⟨d,dx,dl⟩ := Pointed.overCocone (Pointed.pointedFamily b h) Pointed.prod_ok
  have hd := Fold.pointedOver b h hcalc Pointed.prod_ok d dx dl
  obtain ⟨e,ex,el,_⟩ := (Pointed.familyDiagram b h hcalc).2
  have he := Fold.pointedOver b h hcalc Pointed.supported_total e ex el
  refine Fold.assemble _ col ?_ ?_ hr d hd dx dl e he ex
  · rw [Pointed.zero_eq]
    exact constantInitial _ (originInitial y)
  · rw [Pointed.zero_eq]
    exact constantTerminal _ (originTerminal hy)

theorem Pointed.fold : Expected.fold.{u} :=
  Pointed.fold_conditional.{u} Pointed.rimColimit.{u}

end GeoVolumeTwo.Mot.Based.Blocks.Binary
