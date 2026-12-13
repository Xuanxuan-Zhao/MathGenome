import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSmashRawCalculation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedProducts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSmashColimits

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotSmashRawCalculation
open Mot Mot.MappingCore Mot.MappingUniversal MotMappingCore Pointwise Comparison SSet
open Mot.Based MotMappingPointwise MotSmashColimits MotMappingPointwise.Border
open MotCompact.Forward (turn back turned turnPre turnPost turnInj)
set_option maxHeartbeats 800000
variable {J C D T U : SSet.{u+1}} {t : Vertex C}

/-- A contraction directed from the cone point to the identity. -/
structure Contraction (J : SSet.{u+1}) where
  center : Vertex J
  path : J ⊗ I ⟶ J
  zero : ι₀ ≫ path = SSet.const center
  one : ι₁ ≫ path = 𝟙 J

def collapse (J : SSet.{u+1}) : (I ⊗ J) ⊗ I ⟶ I ⊗ J :=
  (α_ _ _ _).hom ≫ (_ ◁ (β_ _ _).hom) ≫ (α_ _ _ _).inv ≫ (MotKan.shrink 1 ▷ J)

lemma collapseBase (J : SSet.{u+1}) :
    (atEnd 0 J ▷ I) ≫ collapse J = fst J I ≫ atEnd 0 J := by
  ext m a
  · apply stdSimplex.ext
    intro k
    change (if stdSimplex.asOrderHom a.2 k = 0 then (0 : Fin 2) else 0) = 0
    simp
  · rfl

/-- The cylinder with its source collapsed is contractible even for the empty shape. -/
def wideContraction (J : SSet.{u+1}) : Contraction (K J) := by
  let p := (po J).map (tensorRight I)
  have h : (atEnd 0 J ▷ I) ≫ collapse J ≫ wall J =
      (toUnit J ▷ I) ≫ fst one I ≫ pin J := by
    rw [← Category.assoc,collapseBase,Category.assoc,(po J).w,whiskerRight_fst_assoc]
  let H := p.desc _ _ h
  have a : (wall J ▷ I) ≫ H = collapse J ≫ wall J := p.inl_desc _ _ _
  have b : (pin J ▷ I) ≫ H = fst one I ≫ pin J := p.inr_desc _ _ _
  have e : SSet.const (X := one) ((pin J).app (op ⦋0⦌) PUnit.unit) = pin J := by
    rw [← SSet.const_comp (X := one) PUnit.unit (pin J)]
    rfl
  refine ⟨(pin J).app _ PUnit.unit,H,?_,?_⟩
  · apply (po J).hom_ext
    · have z : ι₀ ≫ collapse J = snd I J ≫ atEnd 0 J := by
        change (ι₀ ▷ J) ≫ (MotKan.shrink 1 ▷ J) = _
        rw [← comp_whiskerRight,MotKan.shrink_zero]; rfl
      rw [← ι₀_comp_assoc,a,← Category.assoc,z,Category.assoc,(po J).w,comp_const]
      rw [← e,comp_const,comp_const,constVertex]
    · rw [← ι₀_comp_assoc,b,ι₀_fst_assoc,comp_const,e]
  · apply (po J).hom_ext
    · have o : ι₁ ≫ collapse J = 𝟙 _ := by
        change (ι₁ ▷ J) ≫ (MotKan.shrink 1 ▷ J) = _
        rw [← comp_whiskerRight,MotKan.shrink_one,id_whiskerRight]
      rw [← ι₁_comp_assoc,a,← Category.assoc,o,Category.id_comp,Category.comp_id]
    · rw [← ι₁_comp_assoc,b,ι₁_fst_assoc,Category.comp_id]

namespace Contraction
variable (h : Contraction J)
def slide (h : Contraction J) (T : SSet.{u+1}) : (J ⊗ T) ⊗ I ⟶ J ⊗ T :=
  (α_ _ _ _).hom ≫ (_ ◁ (β_ _ _).hom) ≫ (α_ _ _ _).inv ≫ (h.path ▷ T)

lemma startSlide : ι₀ ≫ h.slide T = snd _ _ ≫ Family.insert h.center T := by
  change (ι₀ ▷ T) ≫ (h.path ▷ T) = _
  rw [← comp_whiskerRight,h.zero]; rfl

lemma endSlide : ι₁ ≫ h.slide T = 𝟙 _ := by
  change (ι₁ ▷ T) ≫ (h.path ▷ T) = _
  rw [← comp_whiskerRight,h.one,id_whiskerRight]

variable [C.Quasicategory]
include h

/-- Lifting the legs first may produce varying pointed targets. The contraction
of the shape identifies them with the target over the center. -/
lemma liftCocone (f : J ⟶ Based.Under t) (i : U ⟶ T) [Mono i]
    (a : U ⟶ CC f) (b : T ⟶ CC (f ≫ Based.forget t))
    (e : a ≫ pushCC f (Based.forget t) = i ≫ b) :
    ∃ d : T ⟶ CC f, i ≫ d = a ∧ d ≫ pushCC f (Based.forget t) = b := by
  have := monoJ (J := J) i
  obtain ⟨g,s,r,k⟩ := forward (J ◁ i) (fst J T ≫ f) (line b) (line a)
    (by rw [(side b).1,Category.assoc]) (by rw [(side a).1]; rfl)
    (by rw [← mapLine,e,preLine])
  have v : (g ≫ tgt _) ≫ Based.forget t = snd _ _ ≫ tip b := by
    rw [tgt,← ev,k]; exact (side b).2
  let u := back (h.slide T ≫ g ≫ tgt _)
  have vu : u ≫ act (Based.forget t) = flat (snd J T ≫ tip b) := by
    apply turnInj
    unfold u
    rw [turnPost,turned,Category.assoc,v,turn,flat,uncurry_curry]; rfl
  have eu : g ≫ tgt _ = u ≫ tgt _ := by
    unfold u
    rw [← MotCompact.Forward.finish (back _),turned,← Category.assoc,h.endSlide,Category.id_comp]
  have bu : (J ◁ i) ≫ u = (J ◁ i) ≫ flat (g ≫ tgt _) := by
    apply turnInj
    unfold u
    rw [turnPre,turned,turnPre,turn,flat,uncurry_curry]
    change h.slide U ≫ (J ◁ i) ≫ g ≫ tgt _ = fst _ _ ≫ (J ◁ i) ≫ g ≫ tgt _
    rw [← Category.assoc (J ◁ i),r,(side a).2]; rfl
  have : (Based.Under t).Quasicategory := pathsQuasi _ _
  have : InnerFibration (Based.forget t) := by
    have := endsInner C
    exact Dec.baseInner _ _
  obtain ⟨d,ds,dt,di,df⟩ := adjust (Based.forget t) (J ◁ i) g u (overGood u _ vu) eu bu
    (by rw [vu]; exact (show still (snd _ _ ≫ tip b) = still (g ≫ tgt _) ≫ act (Based.forget t) by
      rw [stillPost,v]))
  have dest : d ≫ tgt _ = snd _ _ ≫ Family.insert h.center T ≫ g ≫ tgt _ := by
    unfold u at dt
    rw [dt,← MotCompact.Forward.start,turned,← Category.assoc,h.startSlide,Category.assoc]
  obtain ⟨z,x,y⟩ := build _ d (ds.trans s) dest
  refine ⟨z,coneExt ?_ (by rw [preLine,y,di,r]),coneExt ?_ (by rw [mapLine,y,df,k])⟩
  · change i ≫ tip z = _
    rw [x]
    change Family.insert h.center U ≫ (J ◁ i) ≫ g ≫ tgt _ = _
    rw [← Category.assoc (J ◁ i),r,(side a).2]; rfl
  · change tip z ≫ Based.forget t = _
    rw [x,Category.assoc,v]; rfl

end Contraction

lemma initialIff {A B : SSet.{u+1}} (F : A ⟶ B)
    (H : ∀ {U T : SSet.{u+1}} (i : U ⟶ T) [Mono i] (a : U ⟶ A) (b : T ⟶ B),
      a ≫ F = i ≫ b → ∃ d, i ≫ d = a ∧ d ≫ F = b)
    (c : Vertex A) : Initial c ↔ Initial (F.app _ c) := by
  constructor
  · intro hc
    let i : MotSmashColimits.one ⟶ B := SSet.const (F.app _ c)
    have : Mono i := by
      rw [NatTrans.mono_iff_mono_app]
      intro n
      rw [mono_iff_injective]
      exact fun _ _ _ => Subsingleton.elim (α := PUnit) _ _
    obtain ⟨G,l,r⟩ := H i (SSet.const c) (𝟙 _) (by rw [const_comp,Category.comp_id])
    refine MotSmashColimits.reflect G ?_ (F.app _ c) ?_
    · intro U T j _ a b w
      exact ⟨b ≫ F,by rw [← Category.assoc,← w,Category.assoc,r,Category.comp_id]⟩
    · have eq : G.app _ (F.app _ c) = c := by
        have w := ConcreteCategory.congr_hom (NatTrans.congr_app l (op ⦋0⦌)) PUnit.unit
        change G.app _ (i.app _ PUnit.unit) = (SSet.const (X := MotSmashColimits.one) c).app _ PUnit.unit at w
        unfold i at w
        rwa [constVertex,constVertex] at w
      rw [eq]
      exact hc
  · apply MotSmashColimits.reflect F
    intro U T i _ a b w
    obtain ⟨d,l,_⟩ := H i a b w
    exact ⟨d,l⟩

namespace Contraction
variable [C.Quasicategory] (h : Contraction J)
include h
lemma creates (f : J ⟶ Based.Under t) (c : Vertex (CC f)) :
    IsColimit f c ↔ IsColimit _ ((pushCC f (Based.forget t)).app _ c) := by
  exact initialIff _ (fun i _ a b => h.liftCocone f i a b) c

end Contraction

open Square
variable [C.Quasicategory]

lemma fromInitial (ht : Initial t) (i : U ⟶ T) [Mono i] (g : T ⟶ C) (a : U ⟶ Arr C)
    (s : a ≫ src _ = SSet.const t) (r : a ≫ tgt _ = i ≫ g) :
    ∃ b : T ⟶ Arr C, b ≫ src _ = SSet.const t ∧ b ≫ tgt _ = g ∧ i ≫ b = a := by
  have := unitKan.{u+1}
  have : InnerFibration (toUnit C) :=
    (quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).mp inferInstance
  have loc (x : Vertex C) : Border.Local (toUnit C) t x := by
    intro V S w d l m _ _ _
    have tr : Kan.Trivial (toUnit (mappingSpace t x)) := by
      apply (MotKan.boundary _).mp
      intro n
      constructor
      intro j k _
      obtain ⟨b,e⟩ := ht x n j
      exact ⟨⟨b,e,SemiCartesianMonoidalCategory.toUnit_unique _ _⟩⟩
    have : HasLiftingProperty S.ι (toUnit (mappingSpace t x)) := tr _ inferInstance
    have sq : CommSq (restrictTo w l m) S.ι (toUnit (mappingSpace t x)) (toUnit V) :=
      ⟨SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
    exact ⟨_,(MappingUniversal.mem sq.lift).1,(MappingUniversal.mem sq.lift).2,
      by rw [← Category.assoc,sq.fac_left]; rfl,
      uncurry_injective (SemiCartesianMonoidalCategory.toUnit_unique _ _)⟩
  obtain ⟨b,l,m,_,e⟩ := relArrow (toUnit C) (SSet.const t) g
    (SemiCartesianMonoidalCategory.toUnit_unique _ _) (by intro x y; rw [constVertex]; exact loc _)
    i a (by rw [comp_const,s]) r (uncurry_injective (SemiCartesianMonoidalCategory.toUnit_unique _ _))
  exact ⟨b,l,m,e⟩

open Subcomplex.unionProd in
lemma initialSquare (ht : Initial t) (S : T.Subcomplex)
    (a b d : T ⟶ Arr C) (w : (S : SSet) ⟶ Arr (Arr C))
    (s : a ≫ src _ = SSet.const t) (r : b ≫ src _ = SSet.const t)
    (p : a ≫ tgt _ = d ≫ src _) (q : b ≫ tgt _ = d ≫ tgt _)
    (l : w ≫ src _ = S.ι ≫ a) (m : w ≫ tgt _ = S.ι ≫ b)
    (n : w ≫ act (src C) = flat (SSet.const t)) (o : w ≫ act (tgt C) = S.ι ≫ d) :
    ∃ v : T ⟶ Arr (Arr C), v ≫ src _ = a ∧ v ≫ tgt _ = b ∧
      v ≫ act (tgt C) = d ∧ v ≫ act (src C) = flat (SSet.const t) ∧ S.ι ≫ v = w := by
  obtain ⟨z,L,R⟩ := MotCompact.Forward.join S a b (turn w)
    (by rw [MotCompact.Forward.start,l]) (by rw [MotCompact.Forward.finish,m])
  have Z : z ≫ src C = SSet.const t := by
    apply (isPushout S ∂Δ[1]).hom_ext
    · rw [← Category.assoc,L,comp_const]
      exact MotKan.both_ext s r
    · rw [← Category.assoc,R,← turnPost,n,turn,flat,uncurry_curry,comp_const,comp_const,comp_const]
  have D : z ≫ tgt C = (S.unionProd ∂Δ[1]).ι ≫ turn d := by
    apply (isPushout S ∂Δ[1]).hom_ext
    · rw [← Category.assoc,L,ι₁_ι_assoc]
      apply MotKan.both_ext
      · change a ≫ tgt _ = ι₀ ≫ turn d
        rw [MotCompact.Forward.start,p]
      · change b ≫ tgt _ = ι₁ ≫ turn d
        rw [MotCompact.Forward.finish,q]
    · rw [← Category.assoc,R,← turnPost,o,turnPre,ι₂_ι_assoc]
  obtain ⟨v,vz,k,e⟩ := fromInitial ht _ _ z Z D
  have B : (T ◁ ∂Δ[1].ι) ≫ v = MotKan.both a b := by rw [← L,← e,ι₁_ι_assoc]
  refine ⟨back v,?_,?_,turnInj ?_,turnInj ?_,turnInj ?_⟩
  · rw [← MotCompact.Forward.start,turned]
    exact congrArg (MotKan.ins T 0 ≫ ·) B
  · rw [← MotCompact.Forward.finish,turned]
    exact congrArg (MotKan.ins T 1 ≫ ·) B
  · rw [turnPost,turned,k]
  · rw [turnPost,turned,vz,turn,flat,uncurry_curry,comp_const,comp_const]
  · rw [turnPre,turned,← ι₂_ι,Category.assoc,e,R]

lemma initialTriangle (ht : Initial t) (i : U ⟶ T) [Mono i]
    (a b d : T ⟶ Arr C) (v : U ⟶ Tri C)
    (s : a ≫ src _ = SSet.const t) (r : b ≫ src _ = SSet.const t)
    (p : a ≫ tgt _ = d ≫ src _) (q : b ≫ tgt _ = d ≫ tgt _)
    (l : v ≫ edgeRestriction C 2 = i ≫ a)
    (m : v ≫ edgeRestriction C 1 = i ≫ b)
    (n : v ≫ edgeRestriction C 0 = i ≫ d) :
    ∃ u : T ⟶ Tri C, u ≫ edgeRestriction C 2 = a ∧ u ≫ edgeRestriction C 1 = b ∧
      u ≫ edgeRestriction C 0 = d ∧ i ≫ u = v := by
  obtain ⟨w,w₀,w₁⟩ := Square.glue v (deg 0 (i ≫ b)) (by rw [m,degId _ _ _ (by decide)])
  let e := asIso (Subcomplex.toRange i)
  have ei : e.inv ≫ i = (Subcomplex.range i).ι := by rw [← cancel_epi e.hom,Iso.hom_inv_id_assoc]; rfl
  obtain ⟨z,h,k,j,y,g⟩ := initialSquare ht (Subcomplex.range i) a b d (e.inv ≫ w) s r p q
    (by rw [Category.assoc,← bottom,w₀,l,← Category.assoc,ei])
    (by rw [Category.assoc,← top,w₁,degId _ _ _ (by decide),← Category.assoc,ei])
    (by rw [Category.assoc,← left,w₁,degEdge _ _ _ (by decide),Category.assoc,
          show b ≫ evalAt C 1 0 = _ from r,comp_const]
        apply uncurry_injective
        rw [uncurry_natural_left,flat,flat,uncurry_curry,uncurry_curry,comp_const,comp_const,comp_const])
    (by rw [Category.assoc,← right,w₀,n,← Category.assoc,ei])
  have iz : i ≫ z = w := by rw [← Subcomplex.toRange_ι i,Category.assoc,g]; exact Iso.hom_inv_id_assoc e _
  have E : tri z 1 ≫ edgeRestriction C 2 =
      deg 0 (tri z 0 ≫ edgeRestriction C 2) ≫ edgeRestriction C 2 := by
    rw [left,y,bottom,h,degEdge _ _ _ (by decide),show a ≫ evalAt C 1 0 = _ from s]
  obtain ⟨u,u₂,u₀,u₁,iu⟩ := rectify i 0 (tri z 0) (tri z 1) v (seam z) E
    (by rw [← triPre,iz,w₀]) (by rw [← triPre,iz,w₁,m])
  exact ⟨u,u₂.trans ((bottom z).trans h),u₁.trans ((top z).trans k),
    u₀.trans ((right z).trans j),iu⟩

def rim (J : SSet.{u+1}) : J ⟶ K J := atEnd 1 J ≫ wall J

omit [C.Quasicategory] in
lemma rimWide (f : J ⟶ Based.Under t) : rim J ≫ wide f = f ≫ Based.forget t := by
  rw [rim,Category.assoc,wideWall,end_uncurry]
  exact (bounds f).2

structure Restriction (f : J ⟶ C) (g : K J ⟶ C)
    (a : T ⟶ CC f) (b : T ⟶ CC g) : Prop where
  apex : tip a = tip b
  legs : line a = (rim J ▷ T) ≫ line b

omit [C.Quasicategory] in
lemma restrictExists {f : J ⟶ C} {g : K J ⟶ C} (e : rim J ≫ g = f) (b : T ⟶ CC g) :
    ∃ a, Restriction f g a b := by
  obtain ⟨a,h,k⟩ := build (f := f) (tip b) ((rim J ▷ T) ≫ line b)
    (by rw [Category.assoc,(side b).1,whiskerRight_fst_assoc,e])
    (by rw [Category.assoc,(side b).2]; rfl)
  exact ⟨a,h,k⟩

omit [C.Quasicategory] in
lemma Restriction.pull {f : J ⟶ C} {g : K J ⟶ C} {a : T ⟶ CC f} {b : T ⟶ CC g}
    (h : Restriction f g a b) (i : U ⟶ T) : Restriction f g (i ≫ a) (i ≫ b) := by
  constructor
  · exact congrArg (i ≫ ·) h.apex
  · rw [preLine,h.legs,preLine]; rfl

omit [C.Quasicategory] in
lemma Restriction.post {f : J ⟶ C} {g : K J ⟶ C} {a : T ⟶ CC f} {b : T ⟶ CC g}
    (h : Restriction f g a b) (p : C ⟶ D) :
    Restriction (f ≫ p) (g ≫ p) (a ≫ pushCC f p) (b ≫ pushCC g p) := by
  constructor
  · exact congrArg (· ≫ p) h.apex
  · rw [mapLine,mapLine,h.legs,Category.assoc]

omit [C.Quasicategory] in
lemma restrictLeg (f : J ⟶ Based.Under t) (b : T ⟶ CC (wide f)) :
    ws f b ≫ act (tgt C) = (rim J ▷ T) ≫ line b := by
  rw [ws,tgt,cutAt,rim,comp_whiskerRight,Category.assoc]

lemma extendRestriction (ht : Initial t) (f : J ⟶ Based.Under t)
    (i : U ⟶ T) [Mono i] (a : T ⟶ CC (f ≫ Based.forget t)) (b : U ⟶ CC (wide f))
    (h : Restriction _ _ (i ≫ a) b) :
    ∃ d, Restriction _ _ a d ∧ i ≫ d = b := by
  have := monoJ (J := J) i
  have ib : i ≫ tip a = tip b := h.apex
  obtain ⟨x,s,r,k⟩ := fromInitial ht i (tip a) (wx f b) (wxSides f b).1
    ((wxSides f b).2.trans ib.symm)
  obtain ⟨l,m,n⟩ := wsSides f b
  have leg : ws f b ≫ act (tgt C) = (J ◁ i) ≫ line a := by
    rw [restrictLeg,← h.legs,preLine]
  obtain ⟨u,u₂,u₀,iu⟩ := liftSpine (J ◁ i) (initLeg f T) (line a) (tri (ws f b) 0)
    (by rw [(side a).1,initLeg,Category.assoc,Category.assoc,(sectionSides t).2])
    (by rw [bottom,l]; rfl) (by rw [right,leg])
  let y := snd J T ≫ tip a
  have ys : flat y ≫ src C = y := stillEnd _ 0
  have yt : flat y ≫ tgt C = y := stillEnd _ 1
  obtain ⟨v,v₂,v₁,v₀,iv⟩ := initialTriangle ht (J ◁ i) (root x)
    (u ≫ edgeRestriction C 1) (flat y) (tri (ws f b) 1)
    (by rw [root,Category.assoc,s,comp_const])
    (by rw [(faceEnds u).1,u₂,initLeg,Category.assoc,Category.assoc,(sectionSides t).1,comp_const,comp_const])
    (by rw [root,Category.assoc,r,ys])
    (by rw [(faceEnds u).2.1,u₀,(side a).2,yt])
    (by rw [left,m,← k,rootPre])
    (by rw [← Category.assoc,iu,seam])
    (by rw [top,n,← ib]; apply uncurry_injective
        rw [uncurry_natural_left,flat,flat,uncurry_curry,uncurry_curry]; rfl)
  obtain ⟨w,w₀,w₁⟩ := Square.glue u v v₁.symm
  obtain ⟨d,dx,dw⟩ := makeW f x s w
    (by rw [← bottom,w₀,u₂]) (by rw [← left,w₁,v₂]) (by rw [← top,w₁,v₀,r])
  refine ⟨d,⟨?_,?_⟩,extW f ?_ ?_⟩
  · rw [← (wxSides f d).2,dx,r]
  · rw [← restrictLeg,dw,← right,w₀,u₀]
  · rw [wxPre,dx,k]
  · rw [wsPre,dw]
    apply Square.ext <;> rw [triPre]
    · rw [w₀,iu]
    · rw [w₁,iv]

omit [C.Quasicategory] in
lemma Restriction.unique {f : J ⟶ C} {g : K J ⟶ C} {a a' : T ⟶ CC f} {b : T ⟶ CC g}
    (h : Restriction f g a b) (h' : Restriction f g a' b) : a = a' :=
  coneExt (h.apex.trans h'.apex.symm) (h.legs.trans h'.legs.symm)

lemma wideIff (ht : Initial t) (f : J ⟶ Based.Under t)
    {a : Vertex (CC (f ≫ Based.forget t))} {b : Vertex (CC (wide f))}
    (h : Restriction _ _ (SSet.const (X := one) a) (SSet.const b)) :
    IsColimit _ a ↔ IsColimit _ b := by
  obtain ⟨F,r⟩ := restrictExists (rimWide f) (𝟙 _)
  have R {V : SSet.{u+1}} (v : V ⟶ CC (wide f)) : Restriction _ _ (v ≫ F) v := by
    simpa only [Category.comp_id] using r.pull v
  have e : a = F.app _ b := by
    have k := h.unique (R _)
    rw [const_comp] at k
    have m := ConcreteCategory.congr_hom (NatTrans.congr_app k (op ⦋0⦌)) PUnit.unit
    simpa only [constVertex] using m
  rw [e]
  symm
  apply initialIff F _ b
  intro U T i _ x y p
  have h' := R x
  rw [p] at h'
  obtain ⟨z,m,n⟩ := extendRestriction ht f i y x h'
  exact ⟨z,n,(R z).unique m⟩

omit [C.Quasicategory] in
lemma wideForm (g : K J ⟶ C) (e : pin J ≫ g = SSet.const t) :
    ∃ f : J ⟶ Based.Under t, wide f = g := by
  let a := curry (wall J ≫ g)
  have l : a ≫ src C = (rim J ≫ g) ≫ SSet.const t := by
    rw [src,← end_uncurry,show uncurry a = _ from uncurry_curry _,← Category.assoc,
      (po J).w,Category.assoc,e,comp_const,comp_const]
  have r : a ≫ tgt C = (rim J ≫ g) ≫ 𝟙 C := by
    rw [tgt,← end_uncurry,show uncurry a = _ from uncurry_curry _,rim,Category.comp_id,Category.assoc]
  refine ⟨pack _ a l r,?_⟩
  apply (po J).hom_ext
  · rw [wideWall]; exact uncurry_curry _
  · rw [widePin,e]

lemma restrictIff (ht : Initial t) {f : J ⟶ C} {g : K J ⟶ C}
    (p : pin J ≫ g = SSet.const t) (r : rim J ≫ g = f)
    {a : Vertex (CC f)} {b : Vertex (CC g)}
    (h : Restriction _ _ (SSet.const (X := one) a) (SSet.const b)) :
    IsColimit _ a ↔ IsColimit _ b := by
  obtain ⟨u,rfl⟩ := wideForm g p
  rw [rimWide] at r
  subst f
  exact wideIff ht u h

lemma enlarge (ht : Initial t) (f : J ⟶ C) (c : Vertex (CC f)) :
    ∃ (g : K J ⟶ C) (d : Vertex (CC g)), pin J ≫ g = SSet.const t ∧ rim J ≫ g = f ∧
      Restriction _ _ (SSet.const (X := one) c) (SSet.const d) := by
  let S : J.Subcomplex := ⊥
  have h : Limits.IsInitial (S : SSet) := Subcomplex.isInitialBot
  obtain ⟨v,l,r,_⟩ := fromInitial ht S.ι f (h.to _) (h.hom_ext _ _) (h.hom_ext _ _)
  let u : J ⟶ Based.Under t := pack f v (by rw [comp_const,l]) (by rw [Category.comp_id,r])
  let B : one.Subcomplex := ⊥
  have hb : Limits.IsInitial (B : SSet) := Subcomplex.isInitialBot
  have hj : Limits.IsInitial (J ⊗ (B : SSet)) := hb.isInitialObj (tensorLeft J) _
  obtain ⟨d,w,_⟩ := extendRestriction ht u B.ι (SSet.const c) (hb.to _)
    ⟨hb.hom_ext _ _,hj.hom_ext _ _⟩
  refine ⟨wide u,d.app _ PUnit.unit,widePin u,rimWide u,?_⟩
  have e : SSet.const (X := one) (d.app (op ⦋0⦌) PUnit.unit) = d := by
    rw [← SSet.const_comp (X := one) PUnit.unit d]; rfl
  rw [e]
  exact w

/-- Reduction to shapes with a directed contraction. The initiality
condition on the image of the extra vertex accounts for the empty diagram. -/
theorem preservesOfContractions [D.Quasicategory] (p : C ⟶ D)
    (ht : Initial t) (hp : Initial (p.app _ t))
    (H : ∀ (L : SSet.{u+1}), Small.{u} L.N → Contraction L →
      ∀ (g : L ⟶ C) (d : Vertex (CC g)), IsColimit g d →
        IsColimit _ ((pushCC g p).app _ d)) : Relations.Preserves.{u+1,u} p := by
  intro J hj f c hc
  change Vertex (CC f) at c
  obtain ⟨g,d,l,r,w⟩ := enlarge ht f c
  have hd := (restrictIff ht l r w).mp hc
  have h := H _ (smallK hj) (wideContraction J) g d hd
  have wp := w.post p
  rw [const_comp,const_comp] at wp
  apply (imageCocone_iff _ _ _).mpr
  exact (restrictIff hp (by rw [← Category.assoc,l,const_comp]) (by rw [← Category.assoc,r]) wp).mpr h

/-- A test for separate preservation on the raw pointed category. -/
theorem pointedPreserves (t : Vertex C) {z : Vertex (Based.Under t)} (hz : Initial z)
    (p : Based.Under t ⟶ Based.Under t) (hp : Initial (p.app _ z))
    (H : ∀ (L : SSet.{u+1}), Small.{u} L.N → Contraction L →
      ∀ (g : L ⟶ Based.Under t) (d : Vertex (CC g)),
        IsColimit _ ((pushCC g (Based.forget t)).app _ d) →
        IsColimit _ ((pushCC (g ≫ p) (Based.forget t)).app _ ((pushCC g p).app _ d))) :
    Relations.Preserves.{u+1,u} p := by
  have : (Based.Under t).Quasicategory := pathsQuasi _ _
  apply preservesOfContractions p hz hp
  intro L hl h g d hd
  exact (h.creates _ _).mpr (H L hl h g d ((h.creates _ _).mp hd))

omit [C.Quasicategory] in
lemma pushComp {A : SSet.{u+1}} (f : J ⟶ A) (p : A ⟶ C) (q : C ⟶ D) :
    pushCC f p ≫ pushCC (f ≫ p) q = pushCC f (p ≫ q) := by
  apply coneExt
  · rfl
  · rw [mapLine]
    have k := mapLine (𝟙 (CC f)) p
    rw [Category.id_comp] at k
    have l := mapLine (𝟙 (CC f)) (p ≫ q)
    rw [Category.id_comp] at l
    rw [k,l,Category.assoc,act,act,act,Functor.map_comp]

lemma constantInitial (ht : Initial t) (c : Vertex (CC (SSet.const (X := J) t)))
    (h : c.val.1 = t) : IsColimit _ c := by
  let f : J ⟶ C := SSet.const t
  refine (initialIff (base (fixedDiagram f) (diagonal J C)) ?_ c).mpr ?_
  · intro U T i _ a b e
    have := monoJ (J := J) i
    obtain ⟨x,s,r,k⟩ := fromInitial ht (J ◁ i) (snd J T ≫ b) (line a)
      (by rw [(side a).1]; rfl) (by rw [(side a).2,show tip a = _ from e]; rfl)
    obtain ⟨d,l,m⟩ := build (f := f) b x s r
    exact ⟨d,coneExt (by change i ≫ tip d = tip a; rw [l]; exact e.symm)
      (by rw [preLine,m,k]),l⟩
  · change Initial c.val.1
    rwa [h]

section Origin
omit [C.Quasicategory]
-- Adapted from the parent draft's proof of initiality of the identity section.
def origin (t : Vertex C) : Vertex (Under t) := by
  let e := SSet.const (X := 𝟙_ SSet) (frozen Δ[1] t)
  have h (i : Fin 2) : (evalAt C 1 i).app _ (frozen Δ[1] t) = t := by
    have w : e ≫ evalAt C 1 i = SSet.const t := by
      rw [← end_uncurry,show uncurry e = _ from frozenEq _ _ _,comp_const]
    unfold e at w
    rw [const_comp] at w
    simpa only [constVertex] using ConcreteCategory.congr_hom (NatTrans.congr_app w (Opposite.op ⦋0⦌)) PUnit.unit
  exact ⟨(t,frozen Δ[1] t),Prod.ext ((constVertex _ _).trans (h 0).symm) (h 1).symm⟩

lemma extendSquare {x y : Vertex (Under t)} {n : ℕ}
    (a : (∂Δ[n] : SSet) ⟶ mappingSpace x y) (q : Δ[n] ⟶ Arr (Arr C))
    (l : q ≫ act (src C) = SSet.const (bar (origin t)))
    (s : q ≫ src (Arr C) = SSet.const (bar x))
    (r : q ≫ tgt (Arr C) = SSet.const (bar y))
    (h : ∂Δ[n].ι ≫ q = (a ≫ forgetEndpoints _ _) ≫ act (sectionMap t)) :
    ∃ b, ∂Δ[n].ι ≫ b = a := by
  let p := q ≫ act (tgt C)
  have u : q ≫ act (src C) = p ≫ act (SSet.const (X := C) t) := by
    rw [l]
    apply uncurry_injective
    rw [act,uncurry_natural_right,comp_const]
    exact frozenEq Δ[1] _ t
  obtain ⟨v,hv,kv⟩ := bundle (g := 𝟙 C) p q u rfl
  have ps : p ≫ src C = SSet.const (foot x) := by
    unfold p
    rw [src,ev,s,(barEnds x _).2,Category.comp_id]
  have pr : p ≫ tgt C = SSet.const (foot y) := by
    unfold p
    rw [tgt,ev,r,(barEnds y _).2,Category.comp_id]
  have start : v ≫ src _ = SSet.const x := by
    apply over_ext
    · erw [src,← ev,hv,ps,const_comp]; rfl
    · erw [src,← ev,kv,s,const_comp]; rfl
  have stop : v ≫ tgt _ = SSet.const y := by
    apply over_ext
    · erw [tgt,← ev,hv,pr,const_comp]; rfl
    · erw [tgt,← ev,kv,r,const_comp]; rfl
  refine ⟨restrictTo v start stop,mapExt ?_⟩
  change ∂Δ[n].ι ≫ v = a ≫ forgetEndpoints _ _
  apply arrExt
  · rw [Category.assoc,hv,show p = q ≫ act (tgt C) from rfl,← Category.assoc,h]
    exact (arrSides (a ≫ forgetEndpoints _ _)).2
  · rw [Category.assoc,kv,h]

lemma originInitial [C.Quasicategory] (t : Vertex C) : Initial (origin t) := by
  intro y n a
  let d := a ≫ forgetEndpoints _ _
  let w := d ≫ act (sectionMap t)
  let i := ∂Δ[n].ι
  let e := SSet.const (X := Δ[n]) (bar (origin t))
  have fixed {T : SSet.{u+1}} (p : T ⟶ Arr C) :
      p ≫ act (SSet.const (X := C) t) = SSet.const (bar (origin t)) := by
    apply uncurry_injective
    rw [act,uncurry_natural_right,comp_const]
    exact (frozenEq Δ[1] T t).symm
  have l : w ≫ src (Arr C) = i ≫ e := by
    unfold w
    rw [src,ev,show d ≫ evalAt _ _ 0 = _ from (MappingUniversal.mem a).1,
      const_comp,show i ≫ e = _ from comp_const _ _]; rfl
  have r : w ≫ tgt (Arr C) = SSet.const (bar y) := by
    unfold w d
    rw [tgt,ev,(MappingUniversal.mem a).2,const_comp]; rfl
  have leftW : w ≫ act (src C) = i ≫ e := by
    refine (arrSides d).1.trans ?_
    rw [fixed,show i ≫ e = _ from comp_const _ _]
  obtain ⟨b,hb,kb,ib⟩ := liftSpine i e (SSet.const (bar y)) (tri w 1)
    (by unfold e; rw [(barEnds _ _).2,(barEnds _ _).1,comp_const]; rfl)
    ((left w).trans leftW) (by rw [top,r,comp_const])
  have good : Good ((Pointwise.flip _ C 1).symm e) := by
    unfold e
    rw [← fixed (SSet.const (X := Δ[n]) (bar y))]
    exact fixedGood _ _
  obtain ⟨b',hb',kb',ib'⟩ := liftLeft i e (b ≫ edgeRestriction C 1) (tri w 0)
    (by rw [(faceEnds b).1,hb]) good ((bottom w).trans l)
    (by rw [← Category.assoc,ib,seam])
  obtain ⟨q,q₀,q₁⟩ := Square.glue b' b kb'
  have iq : i ≫ q = w := Square.ext (by rw [triPre,q₀,ib']) (by rw [triPre,q₁,ib])
  exact extendSquare a q (by rw [← left,q₁,hb]) (by rw [← bottom,q₀,hb']) (by rw [← top,q₁,kb]) iq

end Origin

def Carries {A B : SSet.{u+1}} (f : J ⟶ A) (c : Vertex (CC f)) (p : A ⟶ B) :=
  IsColimit _ ((pushCC f p).app _ c)

lemma constantCarries {A : SSet.{u+1}} (h : Contraction J) (x : Vertex C)
    (f : J ⟶ A) (c : Vertex (CC f)) :
    IsColimit _ ((pushCC f (SSet.const x)).app _ c) := by
  let p : A ⟶ Based.Under x := SSet.const (origin x)
  have hp : IsColimit _ ((pushCC f p).app _ c) := by
    unfold p
    have : (Based.Under x).Quasicategory := pathsQuasi _ _
    exact constantInitial (originInitial x) _ (constVertex _ _)
  have k := (h.creates _ _).mp hp
  change IsColimit _ ((pushCC f p ≫ pushCC _ (Based.forget x)).app _ c) at k
  rw [pushComp] at k
  change Carries f c (p ≫ Based.forget x) at k
  rw [show p ≫ Based.forget x = SSet.const x from const_comp _ _] at k
  exact k

open Mot.Based.Products MotCompact.Reflect

open private projectBest
  sourceLocal
  targetLocal
  comparison
  GeoVolumeTwo.Mot.Based.Products.ProductFamily.sectionMap
  GeoVolumeTwo.Mot.Based.Products.ProductFamily.precomp from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedProducts

lemma carriesComp {A B E : SSet.{u+1}} (f : J ⟶ A) (c : Vertex (CC f)) (p : A ⟶ B) (q : B ⟶ E) :
    Carries (f ≫ p) ((pushCC f p).app _ c) q ↔ Carries f c (p ≫ q) := by
  unfold Carries
  rw [← pushComp]
  rfl

variable {A : SSet.{u+1}} [A.Quasicategory]
lemma transferOne {p q : A ⟶ C} {f : J ⟶ A} {c : Vertex (CC f)}
    {E : SSet.{u+1}} [E.Quasicategory] (e : A ⟶ E) (l r : E ⟶ C)
    (s : e ≫ l = p) (t : e ≫ r = q)
    (h : ∀ y : Vertex C, ∃ b : Vertex E, r.app _ b = y ∧
      ∀ x : Vertex A, Border.Local l (e.app _ x) b ∧ Border.Local r (e.app _ x) b)
    (hp : Carries f c p) : Carries f c q := by
  unfold Carries pushCC at hp ⊢
  apply (bestIff _ _).mpr
  intro y
  obtain ⟨b,by',loc⟩ := h y
  have k := (projectBest e r q t f c b (fun x => (loc x).2)).mp
  rw [by'] at k
  apply k
  exact (projectBest e l p s f c b (fun x => (loc x).1)).mpr ((bestIff _ _).mp hp _)


lemma carriesEquiv {p q : A ⟶ C} {f : J ⟶ A} {c : Vertex (CC f)}
    (e : A ⟶ Arr C) (s : e ≫ src C = p) (r : e ≫ tgt C = q)
    (g : ∀ x : Vertex A, Good (readSimplex (SSet.const (e.app _ x))))
    (hp : Carries f c p) : Carries f c q := by
  have : (Arr C).Quasicategory := MotMappingCore.exponentials.2 _ _
  refine transferOne e _ _ s r (fun y => ?_) hp
  refine ⟨(still (𝟙 C)).app _ y,?_,fun x => ⟨sourceLocal _ _ ?_,targetLocal _ _⟩⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (stillEnd (𝟙 C) 1) _) y
  intro V
  have h := readGood _ (g x) V
  rw [SSet.comp_const] at h
  exact h

lemma carriesProduct {a b p q : A ⟶ C} {f : J ⟶ A} {c : Vertex (CC f)}
    (hp : ProductFamily a b p) (hq : ProductFamily a b q)
    (h : Carries f c p) : Carries f c q := by
  have : (Mapping bd C).Quasicategory := MotMappingCore.exponentials.2 _ _
  obtain ⟨s,sp,st,hs⟩ := hp.sectionMap
  obtain ⟨i,ip,it,hi⟩ := hq.sectionMap
  obtain ⟨e,l,r,g⟩ := comparison s i (sp.trans ip.symm) hs hi
  exact carriesEquiv e (l.trans st) (r.trans it) g h

lemma distribute {f : J ⟶ A} {c : Vertex (CC f)} (hj : Small.{u} J.N)
    {p : C ⊗ C ⟶ C} (hp : Adj (dup C) p) (hs : Separate p)
    (x : Vertex C) {a q : A ⟶ C} (ha : Carries f c a)
    (hq : ProductFamily (SSet.const x) a q ∨ ProductFamily a (SSet.const x) q) :
    Carries f c q := by
  have aux {b d : C ⟶ C} (h : Relations.Preserves.{u+1,u} (lift b d ≫ p)) :
      ∀ q : A ⟶ C, ProductFamily (a ≫ b) (a ≫ d) q → Carries f c q := by
    intro v hv
    have H := productWith p hp (𝟙 _) (Category.comp_id _) b d (lift b d) (Category.comp_id _)
    apply carriesProduct (H.precomp a) hv
    rw [← carriesComp]
    exact (imageCocone_iff _ _ _).mp (h J hj _ _ ha)
  rcases hq with h|h
  · apply aux (hs x).1
    rwa [comp_const,Category.comp_id]
  · apply aux (hs x).2
    rwa [comp_const,Category.comp_id]

omit [A.Quasicategory] [C.Quasicategory] in
lemma productImage {a b q : A ⟶ C} (hq : ProductFamily a b q)
    (F : C ⟶ D) (h : ∀ (g : bd ⟶ C) c, IsLimit g c →
      ∃ d, MappingPointwise.imageCone F g c d ∧ IsLimit _ d) :
    ProductFamily (a ≫ F) (b ≫ F) (q ≫ F) := by
  obtain ⟨e,l,r,k⟩ := hq
  refine ⟨e ≫ act ((ihom bd).map F),?_,?_,?_⟩
  · rw [src,ev,show e ≫ evalAt _ 1 0 = _ from l,Category.assoc,← diagNat,Category.assoc]
  · rw [tgt,ev,show e ≫ evalAt _ 1 1 = _ from r,pairPost]
  · intro x
    obtain ⟨g,c,y,z,hc⟩ := k x
    exact ⟨_,_,congrArg (F.app _) y,congrArg ((act ((ihom bd).map F)).app _) z,
      (imageCone_iff _ _ _).mp (h g c hc)⟩

lemma pointedProductCarries {p : C ⊗ C ⟶ C} (hp : Adj (dup C) p) (hs : Separate p)
    (h : ∀ (g : bd ⟶ Based.Under t) c, IsLimit g c →
      ∃ d, MappingPointwise.imageCone (Based.forget t) g c d ∧ IsLimit _ d)
    (x : Vertex (Based.Under t)) {q : Based.Under t ⟶ Based.Under t}
    (hq : ProductFamily (SSet.const x) (𝟙 _) q ∨ ProductFamily (𝟙 _) (SSet.const x) q)
    (hj : Small.{u} J.N) (j : Contraction J)
    (f : J ⟶ Based.Under t) (c : Vertex (CC f)) (hc : IsColimit f c) :
    Carries f c q := by
  have : (Based.Under t).Quasicategory := pathsQuasi _ _
  apply (j.creates _ _).mpr
  change Carries (f ≫ q) ((pushCC f q).app _ c) (Based.forget t)
  rw [carriesComp]
  apply distribute hj hp hs ((Based.forget t).app _ x) (a := Based.forget t) ((j.creates f c).mp hc)
  rcases hq with hq|hq
  · left; simpa only [const_comp,Category.id_comp] using productImage hq (Based.forget t) h
  · right; simpa only [const_comp,Category.id_comp] using productImage hq (Based.forget t) h

end GeoVolumeTwo.MotSmashRawCalculation
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotSmashRawCalculation
open Mot Mot.MappingCore Mot.MappingUniversal MotMappingCore Pointwise Comparison SSet
open Mot.Based MotMappingPointwise MotSmashColimits MotMappingPointwise.Border
open MotCompact.Forward (turn back turned turnPre turnPost turnInj)
set_option maxHeartbeats 800000
variable {J C D T U : SSet.{u+1}} {t : Vertex C}

lemma namedOnto (s : Vertex (Mapping J C)) : ∃ f, Named f = s := by
  refine ⟨(ρ_ J).inv ≫ uncurry (SSet.const (X := pt) s),?_⟩
  unfold Named name
  rw [Iso.hom_inv_id_assoc,curry_uncurry]
  exact constVertex _ _

variable [C.Quasicategory] {A : SSet.{u+1}}

lemma pointwise (h : ∀ g : J ⟶ C, ∃ c, IsColimit g c) (g : J ⟶ Mapping A C)
    (c : Vertex (CC g)) :
    IsColimit g c ↔ ∀ x : Vertex A, Carries g c (evaluate C x) := by
  obtain ⟨d,t,w⟩ := Family.jointOfFamily 0 g h
  have u (x : Vertex A) : Carries g d (evaluate C x) := by
    obtain ⟨b,l,r,k⟩ := w x
    exact (imageCocone_iff _ _ _).mp ⟨b,⟨l,r⟩,k⟩
  rw [colimitDetection g d t u c]
  exact forall_congr' fun k => imageCocone_iff _ _ _

lemma colimitSections (h : ∀ g : J ⟶ C, ∃ c, IsColimit g c) :
    ∃ s : Mapping J C ⟶ Family.Total 0 J C, s ≫ Frame.proj = 𝟙 _ ∧
      (∀ x, Initial (Frame.pin (s.app _ x))) ∧ Adj (s ≫ Frame.tip) (diagonal J C) := by
  have : (Mapping J C).Quasicategory := MotMappingCore.exponentials.2 _ _
  have : InnerFibration (Frame.proj (i := 0) (g := diagonal J C)) := Frame.inner _ _
  have choose (x : Vertex (Mapping J C)) : ∃ v : Vertex (Family.Total 0 J C),
      Frame.proj.app _ v = x ∧ Initial (Frame.pin v) := by
    apply Frame.chooseVertex 0
    obtain ⟨g,rfl⟩ := namedOnto x
    rw [constName]
    exact h g
  choose v hv hu using choose
  obtain ⟨s,l,k⟩ := sectionOfLocal Frame.proj (𝟙 _) v hv
    (fun x y => Frame.localOfUniversal _ _ (hu x))
  have m (x) : Initial (Frame.pin (s.app _ x)) := by rw [k]; exact hu _
  refine ⟨s,l,m,s ≫ Frame.line,(Frame.sides s).1.trans l,(Frame.sides s).2,?_⟩
  intro x
  have e : Frame.proj.app _ (s.app _ x) = x := ConcreteCategory.congr_hom (NatTrans.congr_app l _) x
  generalize he : s.app (op ⦋0⦌) x = b at e
  have i : Initial (Frame.pin b) := by rw [← he]; exact m x
  change ∃ c : Vertex (paths (SSet.const x) (diagonal J C)),
    c.val.1 = Frame.tip.app _ (s.app _ x) ∧ c.val.2 = Frame.line.app _ (s.app _ x) ∧ Initial c
  rw [he,← e]
  exact ⟨Frame.pin b,rfl,rfl,i⟩

omit [C.Quasicategory] in
lemma pinInitial {g : J ⟶ C} {b : Vertex (Family.Total 0 J C)} (hb : Initial (Frame.pin b))
    (h : Frame.proj.app _ b = Named g) {c : Vertex (CC g)}
    (l : Frame.tip.app _ b = c.val.1) (r : Frame.line.app _ b = c.val.2) :
    IsColimit _ c := by
  have aux (G : C ⟶ Mapping J C) (e : SSet.const (Frame.proj.app _ b) = G)
      (a : Vertex (paths G (diagonal J C)))
      (u : Frame.tip.app _ b = a.val.1) (v : Frame.line.app _ b = a.val.2) : Initial a := by
    subst G
    rwa [← show Frame.pin b = a from Subtype.ext (Prod.ext u v)]
  exact aux (fixedDiagram g) (by rw [h,constName]; rfl) c l r

lemma canonicalColimit (h : ∀ g : J ⟶ C, ∃ c, IsColimit g c) (f : J ⟶ Mapping A C) :
    ∃ (L : Mapping J C ⟶ C) (d : Vertex (CC f)), Adj L (diagonal J C) ∧
      IsColimit f d ∧ d.val.1 = Named (Family.turn f ≫ L) := by
  obtain ⟨s,p,q,k⟩ := colimitSections h
  obtain ⟨d,w⟩ := Family.ofRep (i := 0) (f := f) (Family.turn f ≫ s)
    (by rw [Category.assoc,p,Category.comp_id])
  refine ⟨_,d,k,(pointwise h f d).mpr ?_,?_⟩
  · intro x
    obtain ⟨u,v⟩ := w.point x
    exact pinInitial (q ((Family.turn f).app _ x))
      (by rw [Family.turnAt]; exact ConcreteCategory.congr_hom (NatTrans.congr_app p _) _) u v
  · have e := w.witness.obj
    have l : SSet.const (X := pt) d ≫ Span.obj = SSet.const d.val.1 := const_comp _ _
    rw [l,Category.assoc,Category.assoc] at e
    unfold Named name
    rw [show (ρ_ A).hom = fst A pt from rfl, e,curry_uncurry,constVertex]

open SSet.HomotopyCategory
section
omit [C.Quasicategory]
lemma read_name {n : ℕ} (x : C _⦋n⦌) :
    readSimplex (name (SSet.yonedaEquiv.symm x)) = x := by
  rw [readSimplex,name,uncurry_curry,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]

def encode {x y : Vertex C} (e : Edge x y) : pt ⟶ Arr C := name (SSet.yonedaEquiv.symm e.edge)

lemma ptConst (f : pt ⟶ C) : SSet.const (X := pt) (f.app _ PUnit.unit) = f := by
  rw [← SSet.const_comp,show SSet.const (X := pt) PUnit.unit = 𝟙 _ from
    SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]

lemma encode_end {x y : Vertex C} (e : Edge x y) (i : Fin 2) :
    encode e ≫ evalAt C 1 i = SSet.const (C.δ i.rev e.edge) := by
  have h := readEnd (encode e) _ i (ptConst _).symm
  rw [encode,read_name] at h
  rw [h,ptConst]; rfl

lemma encode_src {x y : Vertex C} (e : Edge x y) : encode e ≫ src C = SSet.const x :=
  (encode_end e 0).trans (congrArg SSet.const e.src_eq)

lemma encode_tgt {x y : Vertex C} (e : Edge x y) : encode e ≫ tgt C = SSet.const y :=
  (encode_end e 1).trans (congrArg SSet.const e.tgt_eq)


lemma named_inj {p q : A ⟶ C} (e : Named p = Named q) : p = q := by
  have k := congrArg (fun x => SSet.const (X := pt) x) e
  change SSet.const ((name p).app _ PUnit.unit) = SSet.const ((name q).app _ PUnit.unit) at k
  rw [ptConst,ptConst] at k
  apply (cancel_epi (ρ_ A).hom).mp
  exact curry_injective k

lemma evaluateTurn (g : J ⟶ Mapping A C) (j : Vertex J) :
    Named (Family.turn g ≫ evaluate C j) = g.app _ j := by
  rw [← Family.turnAt]
  have k : Family.turn (Family.turn g) = g := by
    apply uncurry_injective
    rw [Family.turn,uncurry_curry,Family.turn,uncurry_curry]; rfl
  rw [k]

lemma crossEnds (e : pt ⟶ Arr (Mapping A C)) (i : Fin 2) (p : A ⟶ C)
    (h : e ≫ evalAt _ 1 i = SSet.const (Named p)) :
    ((ρ_ A).inv ≫ Family.cross e) ≫ evalAt C 1 i = p := by
  have k : Family.cross e ≫ evalAt C 1 i = uncurry (e ≫ evalAt _ 1 i) := by
    rw [← end_uncurry,← end_uncurry,Family.cross,uncurry_curry,uncurry_natural_left]; rfl
  rw [Category.assoc,k,h,constName,uncurry_natural_left,name,uncurry_curry]
  rfl

end
variable [A.Quasicategory] {f : J ⟶ A} {c : Vertex (CC f)}

lemma carriesIso {p q : A ⟶ C} (i : mk (Named p) ≅ mk (Named q))
    (h : Carries f c p) : Carries f c q := by
  have : (Mapping A C).Quasicategory := MotMappingCore.exponentials.2 _ _
  obtain ⟨e,he⟩ := representative i.hom
  let a : pt ⟶ Arr (Mapping A C) := encode e
  have g : Good (readSimplex a) := by
    unfold a encode
    rw [read_name]
    exact (good_iff e).mpr (by rw [he]; exact ⟨i.inv,i.hom_inv_id,i.inv_hom_id⟩)
  apply carriesEquiv _ (crossEnds a 0 p (encode_src e)) (crossEnds a 1 q (encode_tgt e)) _ h
  intro x
  have k : SSet.const (X := pt) (((ρ_ A).inv ≫ Family.cross a).app _ x) =
      a ≫ act (evaluate C x) := by
    rw [← const_comp,← Family.atCross]
    rfl
  rw [k,readAct]
  exact good_map _ g

lemma colimitIso {g : T ⟶ C} {x y : Vertex (CC g)} (hx : IsColimit g x)
    (hy : IsColimit g y) : Nonempty (mk x.val.1 ≅ mk y.val.1) := by
  have : (Mapping T C).Quasicategory := MotMappingCore.exponentials.2 _ _
  have : (CC g).Quasicategory := pathsQuasi _ _
  obtain ⟨a,_⟩ := obtainArrow (hx y)
  obtain ⟨s,t⟩ := MappingUniversal.mem a
  have u := goodBetween 0 (x := x) (y := y) hx hy (a ≫ forgetEndpoints _ _) s t
  have iso : IsIso (homMk (edgeOf _ s t)) := (good_iff _).mp u
  exact ⟨(SSet.mapHomotopyCategory (base (fixedDiagram g) (diagonal T C))).mapIso
    (@asIso _ _ _ _ (homMk (edgeOf _ s t)) iso)⟩

lemma carriesColimit (hJ : Small.{u} J.N) (hC : HasSmallColimits.{u+1,u} C)
    (hT : Small.{u} T.N) (g : T ⟶ Mapping A C) (d : Vertex (CC g)) (hd : IsColimit g d)
    (k : ∀ x : Vertex T, ∀ p : A ⟶ C, Named p = g.app _ x → Carries f c p)
    (q : A ⟶ C) (i : mk d.val.1 ≅ mk (Named q)) : Carries f c q := by
  have : (Mapping T C).Quasicategory := MotMappingCore.exponentials.2 _ _
  have : (Mapping A C).Quasicategory := MotMappingCore.exponentials.2 _ _
  obtain ⟨L,b,adj,hb,eq⟩ := canonicalColimit (hC _ hT) g
  obtain ⟨j⟩ := colimitIso hb hd
  rw [eq] at j
  apply carriesIso (j ≪≫ i)
  rw [← carriesComp]
  apply (imageCocone_iff _ _ _).mp
  apply adjointPreserves adj J hJ
  apply (pointwise (hC _ hJ) _ _).mpr
  intro x
  rw [carriesComp]
  exact k x _ (evaluateTurn g x)

end GeoVolumeTwo.MotSmashRawCalculation

end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
/- Binary universal properties adapted from the supplied parent draft.
The concrete legs are needed here to compare arbitrary homotopy products
and coproducts with pointwise binary (co)limits. -/
/- Morphisms of path diagrams. Two triangles sharing a diagonal lift a commuting square of homotopy classes. Contractibility then supplies uniqueness after passage to the homotopy category. -/
namespace GeoVolumeTwo.MotSmashRawCalculation.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise
variable {A B C : SSet.{u+1}}

lemma read_inj {n : ℕ} : Function.Injective (readSimplex (n := n) (C := C)) := by
  intro a b h
  exact uncurry_injective ((cancel_epi (ρ_ _).inv).mp (SSet.yonedaEquiv.injective h))

lemma encode_act {x y : Vertex A} (e : Edge x y) (p : A ⟶ C) :
    encode e ≫ act p = encode (e.map p) := by
  apply read_inj
  rw [readAct,encode,encode,read_name,read_name]
  rfl

lemma squared {x y z w : Vertex C} (a : Edge x y) (b : Edge y w) (c : Edge x z) (d : Edge z w)
    (q : pt ⟶ Arr (Arr C)) (h₀ : q ≫ src _ = encode a) (h₁ : q ≫ tgt _ = encode d)
    (hl : q ≫ act (src _) = encode c) (hr : q ≫ act (tgt _) = encode b) :
    homMk a ≫ homMk b = homMk c ≫ homMk d := by
  let t := Square.tri q 0
  let e : Edge x w := edgeOf (t ≫ edgeRestriction C 1)
    (by unfold t; rw [(faceEnds (Square.tri q 0)).1,Square.bottom,h₀,encode_src])
    (by unfold t; rw [(faceEnds (Square.tri q 0)).2.1,Square.right,hr,encode_tgt])
  refine (homMk_comp_homMk (Edge.CompStruct.mk (e₀₂ := e) (readSimplex t) ?_ ?_
    (readFace t 1))).trans (homMk_comp_homMk (Edge.CompStruct.mk
      (readSimplex (Square.tri q 1)) ?_ ?_ ?_)).symm
  · unfold t; rw [readFace,Square.bottom,h₀,encode,read_name]
  · unfold t; rw [readFace,Square.right,hr,encode,read_name]
  · rw [readFace,Square.left,hl,encode,read_name]
  · rw [readFace,Square.top,h₁,encode,read_name]
  · rw [readFace,← Square.seam]; rfl

lemma squareOfEq [C.Quasicategory] {x y z w : Vertex C}
    (a : Edge x y) (b : Edge y w) (c : Edge x z) (d : Edge z w)
    (h : homMk a ≫ homMk b = homMk c ≫ homMk d) :
    ∃ q : pt ⟶ Arr (Arr C), q ≫ src _ = encode a ∧ q ≫ tgt _ = encode d ∧
      q ≫ act (src _) = encode c ∧ q ≫ act (tgt _) = encode b := by
  obtain ⟨e,he⟩ := representative (homMk a ≫ homMk b)
  obtain ⟨u⟩ := triangle a b e he.symm
  obtain ⟨v⟩ := triangle c d e (h.symm.trans he.symm)
  let r := name (SSet.yonedaEquiv.symm u.simplex)
  let s := name (SSet.yonedaEquiv.symm v.simplex)
  obtain ⟨q,l,k⟩ := Square.glue r s (by
    apply read_inj
    unfold r s
    rw [← readFace,← readFace,read_name,read_name,u.d₁,v.d₁])
  refine ⟨q,?_,?_,?_,?_⟩ <;> apply read_inj
  · rw [← Square.bottom,l,← readFace,encode,read_name]; rw [read_name]; exact u.d₂
  · rw [← Square.top,k,← readFace,encode,read_name]; rw [read_name]; exact v.d₀
  · rw [← Square.left,k,← readFace,encode,read_name]; rw [read_name]; exact v.d₂
  · rw [← Square.right,l,← readFace,encode,read_name]; rw [read_name]; exact u.d₀

lemma encodeOf {x y : Vertex C} (a : pt ⟶ Arr C)
    (s : a ≫ src C = SSet.const x) (t : a ≫ tgt C = SSet.const y) :
    encode (edgeOf a s t) = a := by
  apply read_inj
  rw [encode,read_name]
  rfl

lemma contractUnique {x y : Vertex C} (h : Contractible (mappingSpace x y)) (a b : Edge x y) :
    homMk a = homMk b := by
  obtain ⟨w,l,r⟩ := connect h (restrictTo (encode a) (encode_src a) (encode_tgt a))
    (restrictTo (encode b) (encode_src b) (encode_tgt b))
  have k {z : Vertex C} (i : Fin 2) (e : forgetEndpoints x y ≫ evalAt C 1 i = SSet.const z) :
      (w ≫ act (forgetEndpoints x y)) ≫ act (evalAt C 1 i) = encode (Edge.id z) := by
    have j : encode (Edge.id z) = ident z := by
      apply read_inj
      rw [encode,read_name,readIdent]; rfl
    unfold act
    rw [j,Category.assoc,← CategoryTheory.Functor.map_comp,e]
    apply uncurry_injective
    rw [uncurry_natural_right,comp_const,ident,uncurry_curry]
  have m := MappingUniversal.mem (𝟙 (mappingSpace x y))
  rw [Category.id_comp] at m
  have u := squared a (Edge.id y) (Edge.id x) b (w ≫ act (forgetEndpoints x y))
    (by rw [src,ev,l]; rfl) (by rw [tgt,ev,r]; rfl) (k 0 m.1) (k 1 m.2)
  simpa only [homMk_id,Category.comp_id,Category.id_comp] using u

variable {f g : A ⟶ C}

def component (a : Vertex (paths f g)) : Edge (f.app _ (foot a)) (g.app _ (foot a)) :=
  edgeOf (SSet.const (bar a)) (by rw [(barEnds a _).1,const_comp])
    (by rw [(barEnds a _).2,const_comp])

lemma component_encode (a : Vertex (paths f g)) :
    encode (component a) = SSet.const (bar a) := encodeOf _ _ _

lemma commute {a b : Vertex (paths f g)} (e : Edge a b) :
    homMk (component a) ≫ homMk ((e.map (base f g)).map g) =
      homMk ((e.map (base f g)).map f) ≫ homMk (component b) := by
  refine squared _ _ _ _ (encode e ≫ act (leg f g)) ?_ ?_ ?_ ?_
  · rw [src,ev,encode_src,const_comp,component_encode]; rfl
  · erw [tgt,ev,encode_tgt,const_comp,component_encode]; rfl
  · rw [(arrSides _).1,encode_act,encode_act]; rfl
  · rw [(arrSides _).2,encode_act,encode_act]; rfl

lemma realize [C.Quasicategory] {a b : Vertex (paths f g)} (e : Edge (foot a) (foot b))
    (h : homMk (component a) ≫ homMk (e.map g) = homMk (e.map f) ≫ homMk (component b)) :
    ∃ u : Edge a b, u.map (base f g) = e := by
  obtain ⟨q,s,t,l,r⟩ := squareOfEq _ _ _ _ h
  rw [component_encode] at s t
  rw [← encode_act] at l r
  obtain ⟨v,hv,kv⟩ := bundle (encode e) q l r
  have p : v ≫ src _ = SSet.const a := by
    apply over_ext
    · erw [src,← ev,hv,encode_src,const_comp]; rfl
    · erw [src,← ev,kv,s,const_comp]; rfl
  have z : v ≫ tgt _ = SSet.const b := by
    apply over_ext
    · erw [tgt,← ev,hv,encode_tgt,const_comp]; rfl
    · erw [tgt,← ev,kv,t,const_comp]; rfl
  refine ⟨edgeOf v p z,?_⟩
  apply Edge.ext
  change (base f g).app _ (readSimplex v) = _
  rw [← readAct,hv,encode,read_name]; rfl

lemma uniqueFactor [A.Quasicategory] [C.Quasicategory] (a b : Vertex (paths f g))
    (h : Contractible (mappingSpace a b)) :
    ∃! k : mk (foot a) ⟶ mk (foot b),
      homMk (component a) ≫ (mapHomotopyCategory g).map k =
        (mapHomotopyCategory f).map k ≫ homMk (component b) := by
  obtain ⟨d,_⟩ := obtainArrow h
  let e := edgeOf (d ≫ forgetEndpoints _ _) (MappingUniversal.mem d).1 (MappingUniversal.mem d).2
  refine ⟨homMk (e.map (base f g)),?_,?_⟩
  · exact commute e
  · intro k hk
    obtain ⟨i,hi⟩ := representative k
    rw [← hi] at hk
    obtain ⟨u,hu⟩ := realize (a := a) (b := b) i hk
    have eq := congrArg (mapHomotopyCategory (base f g)).map (contractUnique h u e)
    change homMk (u.map (base f g)) = homMk (e.map (base f g)) at eq
    erw [hu] at eq
    exact hi.symm.trans eq

end GeoVolumeTwo.MotSmashRawCalculation.Binary

/- Evaluation at the two vertices of the boundary of the interval. Pair simplices to prove fullness and pair composition triangles to prove faithfulness. -/
namespace GeoVolumeTwo.MotSmashRawCalculation.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border
variable {A B C : SSet.{u+1}}

def send (p : A ⟶ C) {x y : Vertex A} (f : mk x ⟶ mk y) :
    mk (p.app _ x) ⟶ mk (p.app _ y) := (mapHomotopyCategory p).map f

lemma send_hom (p : A ⟶ C) {x y : Vertex A} (e : Edge x y) :
    send p (homMk e) = homMk (e.map p) := rfl

lemma send_comp (p : A ⟶ C) {x y z : Vertex A} (f : mk x ⟶ mk y) (g : mk y ⟶ mk z) :
    send p (f ≫ g) = send p f ≫ send p g := (mapHomotopyCategory p).map_comp _ _

def proj (C : SSet.{u+1}) (i : Fin 2) : Mapping bd C ⟶ C :=
  MotKan.ins _ i ≫ (β_ _ _).hom ≫ uncurry (𝟙 (Mapping bd C))

lemma proj_eq (p : A ⟶ Mapping bd C) (i : Fin 2) :
    p ≫ proj C i = MotKan.ins A i ≫ (β_ _ _).hom ≫ uncurry p := by
  conv_rhs => rw [← Category.comp_id p,uncurry_natural_left]
  rfl

lemma pair_left (p q : A ⟶ C) : pairEnds p q ≫ proj C 0 = p := by
  rw [proj_eq,pairEnds,uncurry_curry,SymmetricCategory.symmetry_assoc]
  rfl

lemma pair_right (p q : A ⟶ C) : pairEnds p q ≫ proj C 1 = q := by
  rw [proj_eq,pairEnds,uncurry_curry,SymmetricCategory.symmetry_assoc]
  rfl

lemma proj_ext {p q : A ⟶ Mapping bd C}
    (l : p ≫ proj C 0 = q ≫ proj C 0) (r : p ≫ proj C 1 = q ≫ proj C 1) : p = q := by
  apply uncurry_injective
  apply (cancel_epi (β_ _ _).hom).mp
  rw [proj_eq,proj_eq] at l r
  exact MotKan.both_ext l r

lemma diag_proj (i : Fin 2) : diagonal bd C ≫ proj C i = 𝟙 C := by
  rw [proj_eq,diagonal,uncurry_curry]; rfl

lemma at_diag (i : Fin 2) (x : Vertex C) :
    (proj C i).app _ ((diagonal bd C).app _ x) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (diag_proj i) _) x

lemma pairSimplex {n : ℕ} (a b : C _⦋n⦌) :
    ∃ z : (Mapping bd C) _⦋n⦌, (proj C 0).app _ z = a ∧ (proj C 1).app _ z = b := by
  let p := SSet.yonedaEquiv.symm a
  let q := SSet.yonedaEquiv.symm b
  exact ⟨SSet.yonedaEquiv (pairEnds p q),by rw [← SSet.yonedaEquiv_comp,pair_left]; exact Equiv.apply_symm_apply _ _,
    by rw [← SSet.yonedaEquiv_comp,pair_right]; exact Equiv.apply_symm_apply _ _⟩

lemma extSimplex {n : ℕ} {a b : (Mapping bd C) _⦋n⦌}
    (h : (proj C 0).app _ a = (proj C 0).app _ b)
    (k : (proj C 1).app _ a = (proj C 1).app _ b) : a = b := by
  apply SSet.yonedaEquiv.symm.injective
  apply proj_ext
  · rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp,h]
  · rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp,k]

variable {x y z : Vertex (Mapping bd C)}

lemma pairHom [C.Quasicategory]
    (a : mk ((proj C 0).app _ x) ⟶ mk ((proj C 0).app _ y))
    (b : mk ((proj C 1).app _ x) ⟶ mk ((proj C 1).app _ y)) :
    ∃ h : mk x ⟶ mk y, send (proj C 0) h = a ∧ send (proj C 1) h = b := by
  obtain ⟨l,hl⟩ := representative a
  obtain ⟨r,hr⟩ := representative b
  obtain ⟨e,p,q⟩ := pairSimplex l.edge r.edge
  have s : (Mapping bd C).δ 1 e = x := by
    apply extSimplex
    · rw [δ_naturality_apply,p]; exact l.src_eq
    · rw [δ_naturality_apply,q]; exact r.src_eq
  have t : (Mapping bd C).δ 0 e = y := by
    apply extSimplex
    · rw [δ_naturality_apply,p]; exact l.tgt_eq
    · rw [δ_naturality_apply,q]; exact r.tgt_eq
  let d : Edge x y := ⟨e,s,t⟩
  exact ⟨homMk d,(congrArg homMk (show d.map (proj C 0) = l from Edge.ext p)).trans hl,
    (congrArg homMk (show d.map (proj C 1) = r from Edge.ext q)).trans hr⟩

lemma pairTriangle [C.Quasicategory] (a : Edge x y) (b : Edge y z) (c : Edge x z)
    (h : ∀ i, homMk (a.map (proj C i)) ≫ homMk (b.map (proj C i)) = homMk (c.map (proj C i))) :
    homMk a ≫ homMk b = homMk c := by
  obtain ⟨l⟩ := triangle _ _ _ (h 0)
  obtain ⟨r⟩ := triangle _ _ _ (h 1)
  obtain ⟨e,p,q⟩ := pairSimplex l.simplex r.simplex
  apply homMk_comp_homMk
  refine Edge.CompStruct.mk e ?_ ?_ ?_ <;> apply extSimplex
  · rw [δ_naturality_apply,p]; exact l.d₂
  · rw [δ_naturality_apply,q]; exact r.d₂
  · rw [δ_naturality_apply,p]; exact l.d₀
  · rw [δ_naturality_apply,q]; exact r.d₀
  · rw [δ_naturality_apply,p]; exact l.d₁
  · rw [δ_naturality_apply,q]; exact r.d₁

lemma pairExt [C.Quasicategory] {a b : mk x ⟶ mk y}
    (l : send (proj C 0) a = send (proj C 0) b)
    (r : send (proj C 1) a = send (proj C 1) b) : a = b := by
  have := MotMappingCore.exponentials.2 bd C
  obtain ⟨e,he⟩ := representative a
  obtain ⟨d,hd⟩ := representative b
  rw [← he,← hd] at l r ⊢
  have k := pairTriangle e (Edge.id _) d (by
    intro i
    erw [← mapHomotopyCategory_map_homMk,← mapHomotopyCategory_map_homMk,
      ← mapHomotopyCategory_map_homMk,homMk_id,CategoryTheory.Functor.map_id,Category.comp_id]
    fin_cases i
    · exact l
    · exact r)
  rw [homMk_id,Category.comp_id] at k
  exact k

lemma send_twice (p : A ⟶ B) (q : B ⟶ C) {a b : Vertex A} (h : mk a ⟶ mk b)
    [A.Quasicategory] : send q (send p h) = send (p ≫ q) h := by
  obtain ⟨e,he⟩ := representative h
  rw [← he]; rfl

lemma send_id [C.Quasicategory] {a b : Vertex C} (h : mk a ⟶ mk b) : send (𝟙 C) h = h := by
  obtain ⟨e,he⟩ := representative h
  rw [← he]; rfl

end GeoVolumeTwo.MotSmashRawCalculation.Binary

/- The ordinary universal properties induced by initial or terminal objects in a comma category. -/
namespace GeoVolumeTwo.MotSmashRawCalculation.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border
variable {A B C : SSet.{u+1}}
lemma diag_naturality [C.Quasicategory] (i : Fin 2) {a b : Vertex C} (h : mk a ⟶ mk b) :
    send (proj C i) (send (diagonal bd C) h) ≫ eqToHom (congrArg mk (at_diag i b)) =
    eqToHom (congrArg mk (at_diag i a)) ≫ h := by
  rw [send_twice]
  suffices ∀ (p : C ⟶ C) (hp : p = 𝟙 _),
      send p h ≫ eqToHom (congrArg mk (show p.app _ b = b from
        ConcreteCategory.congr_hom (NatTrans.congr_app hp _) b)) =
      eqToHom (congrArg mk (show p.app _ a = a from
        ConcreteCategory.congr_hom (NatTrans.congr_app hp _) a)) ≫ h from
    this _ (diag_proj i)
  rintro _ rfl
  rw [send_id]; simp

def pathVertex {f g : A ⟶ C} (a : Vertex A) (e : Edge (f.app _ a) (g.app _ a)) :
    Vertex (paths f g) :=
  ⟨(a,(encode e).app _ PUnit.unit),Prod.ext
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (encode_src e) _) PUnit.unit).trans
      (constVertex _ _)).symm
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (encode_tgt e) _) PUnit.unit).trans
      (constVertex _ _)).symm⟩

lemma componentPath {f g : A ⟶ C} (a : Vertex A) (e : Edge (f.app _ a) (g.app _ a)) :
    component (pathVertex (f := f) (g := g) a e) = e := by
  apply Edge.ext
  change readSimplex (SSet.const ((encode e).app _ PUnit.unit)) = _
  rw [ptConst,encode,read_name]; rfl

lemma uniqueOf {X : Type*} {P Q : X → Prop} (h : ∃! x, P x)
    (e : ∀ x, P x ↔ Q x) : ∃! x, Q x := by
  obtain ⟨x,hx,k⟩ := h
  exact ⟨x,(e x).mp hx,fun y hy => k y ((e y).mpr hy)⟩

variable [A.Quasicategory] [C.Quasicategory] {v : pt ⟶ C} {g : A ⟶ C}
abbrev fixed (A : SSet.{u+1}) (v : pt ⟶ C) := toUnit A ≫ v

omit [C.Quasicategory] in
lemma fixed_map {a b : Vertex A} (h : mk a ⟶ mk b) :
    send (fixed A v) h = 𝟙 (mk (v.app _ PUnit.unit)) := by
  obtain ⟨e,he⟩ := representative h
  erw [← he,send_hom]
  have hh : e.map (fixed A v) = Edge.id (v.app _ PUnit.unit) := by
    apply Edge.ext
    exact SSet.σ_naturality_apply v 0 PUnit.unit
  erw [hh,homMk_id]; rfl

lemma descAux (a d : Vertex (paths (fixed A v) g)) (ha : Initial a) :
    ∃! h : mk (foot a) ⟶ mk (foot d), homMk (component a) ≫ send g h = homMk (component d) := by
  apply uniqueOf (uniqueFactor a d (ha d))
  intro h
  have eq : send (fixed A v) h ≫ homMk (component d) = homMk (component d) :=
    (congrArg (fun j => j ≫ homMk (component d)) (fixed_map (v := v) h)).trans (Category.id_comp _)
  exact iff_of_eq (congrArg (fun j => homMk (component a) ≫ send g h = j) eq)

lemma desc (a : Vertex (paths (fixed A v) g)) (ha : Initial a) (b : Vertex A)
    (l : mk (v.app _ PUnit.unit) ⟶ mk (g.app _ b)) :
    ∃! h : mk (foot a) ⟶ mk b, homMk (component a) ≫ send g h = l := by
  obtain ⟨e,he⟩ := representative l
  let d := pathVertex (f := fixed A v) (g := g) b e
  have eq : homMk (component d) = l := by
    unfold d
    erw [componentPath]
    exact he
  exact uniqueOf (descAux a d ha) (fun h =>
    iff_of_eq (congrArg (fun j => homMk (component a) ≫ send g h = j) eq))

lemma liftTo (a : Vertex (paths g (fixed A v))) (ha : Terminal a) (b : Vertex A)
    (l : mk (g.app _ b) ⟶ mk (v.app _ PUnit.unit)) :
    ∃! h : mk b ⟶ mk (foot a), send g h ≫ homMk (component a) = l := by
  obtain ⟨e,he⟩ := representative l
  let d := pathVertex (f := g) (g := fixed A v) b e
  have eq : homMk (component d) = l := by
    unfold d
    erw [componentPath]
    exact he
  apply uniqueOf (uniqueFactor d a (ha d))
  intro h
  change (homMk (component d) ≫ send (fixed A v) h =
    send g h ≫ homMk (component a)) ↔ _
  erw [fixed_map,Category.comp_id,eq]
  exact eq_comm

end GeoVolumeTwo.MotSmashRawCalculation.Binary

/- Binary cones and cocones in the homotopy category. Transport along the diagonal evaluation identities is explicit. -/
namespace GeoVolumeTwo.MotSmashRawCalculation.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border
variable {A B C : SSet.{u+1}}

variable [C.Quasicategory] {x : Vertex (Mapping bd C)} {a b : Vertex C}

def injectLeg (i : Fin 2) (l : mk x ⟶ mk ((diagonal bd C).app _ a)) :
    mk ((proj C i).app _ x) ⟶ mk a :=
  send (proj C i) l ≫ eqToHom (congrArg mk (at_diag i a))

lemma inject_comp (i : Fin 2) (l : mk x ⟶ mk ((diagonal bd C).app _ a)) (k : mk a ⟶ mk b) :
    injectLeg i (l ≫ send (diagonal bd C) k) = injectLeg i l ≫ k := by
  rw [injectLeg,send_comp,Category.assoc,diag_naturality,injectLeg,Category.assoc]

lemma inject_pair (l : mk ((proj C 0).app _ x) ⟶ mk a) (r : mk ((proj C 1).app _ x) ⟶ mk a) :
    ∃ k : mk x ⟶ mk ((diagonal bd C).app _ a), injectLeg 0 k = l ∧ injectLeg 1 k = r := by
  obtain ⟨k,h,j⟩ := pairHom (x := x) (y := (diagonal bd C).app _ a)
    (l ≫ eqToHom (congrArg mk (at_diag 0 a).symm))
    (r ≫ eqToHom (congrArg mk (at_diag 1 a).symm))
  exact ⟨k,by simp [injectLeg,h],by simp [injectLeg,j]⟩

lemma inject_ext {l r : mk x ⟶ mk ((diagonal bd C).app _ a)}
    (h : injectLeg 0 l = injectLeg 0 r) (k : injectLeg 1 l = injectLeg 1 r) : l = r :=
  pairExt ((cancel_mono (eqToHom (congrArg mk (at_diag 0 a)))).mp h)
    ((cancel_mono (eqToHom (congrArg mk (at_diag 1 a)))).mp k)

def projectLeg (i : Fin 2) (l : mk ((diagonal bd C).app _ a) ⟶ mk x) :
    mk a ⟶ mk ((proj C i).app _ x) :=
  eqToHom (congrArg mk (at_diag i a).symm) ≫ send (proj C i) l

lemma project_comp (i : Fin 2) (l : mk ((diagonal bd C).app _ a) ⟶ mk x) (k : mk b ⟶ mk a) :
    projectLeg i (send (diagonal bd C) k ≫ l) = k ≫ projectLeg i l := by
  have e : eqToHom (congrArg mk (at_diag i b).symm) ≫ send (proj C i) (send (diagonal bd C) k) =
      k ≫ eqToHom (congrArg mk (at_diag i a).symm) := by
    apply (cancel_mono (eqToHom (congrArg mk (at_diag i a)))).mp
    rw [Category.assoc,diag_naturality]
    simp
  rw [projectLeg,send_comp,← Category.assoc,e,projectLeg,Category.assoc]

lemma project_pair (l : mk a ⟶ mk ((proj C 0).app _ x)) (r : mk a ⟶ mk ((proj C 1).app _ x)) :
    ∃ k : mk ((diagonal bd C).app _ a) ⟶ mk x, projectLeg 0 k = l ∧ projectLeg 1 k = r := by
  obtain ⟨k,h,j⟩ := pairHom (y := x) (x := (diagonal bd C).app _ a)
    (eqToHom (congrArg mk (at_diag 0 a)) ≫ l)
    (eqToHom (congrArg mk (at_diag 1 a)) ≫ r)
  exact ⟨k,by simp [projectLeg,h],by simp [projectLeg,j]⟩

lemma project_ext {l r : mk ((diagonal bd C).app _ a) ⟶ mk x}
    (h : projectLeg 0 l = projectLeg 0 r) (k : projectLeg 1 l = projectLeg 1 r) : l = r :=
  pairExt ((cancel_epi (eqToHom (congrArg mk (at_diag 0 a).symm))).mp h)
    ((cancel_epi (eqToHom (congrArg mk (at_diag 1 a).symm))).mp k)

end GeoVolumeTwo.MotSmashRawCalculation.Binary

/- Apply the binary construction in a functor category of arbitrary parameter size. -/
namespace GeoVolumeTwo.MotSmashRawCalculation.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border
variable {A B C : SSet.{u+1}}

lemma pairDiagram (x y : Vertex C) :
    ∃ p : bd ⟶ C, (proj C 0).app _ (Named p) = x ∧ (proj C 1).app _ (Named p) = y := by
  obtain ⟨z,h,k⟩ := pairSimplex (n := 0) x y
  obtain ⟨p,rfl⟩ := namedOnto z
  exact ⟨p,h,k⟩

end GeoVolumeTwo.MotSmashRawCalculation.Binary
namespace GeoVolumeTwo.MotSmashRawCalculation.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border
variable {A B C : SSet.{u+1}}

variable [C.Quasicategory] {J : SSet.{u+1}} {p q : J ⟶ C}

def legsHom (a : Vertex (cocones p)) :
    mk (Named p) ⟶ mk ((diagonal J C).app _ (apex p a)) := homMk (component a)

lemma universal (a : Vertex (cocones p)) (ha : Mot.IsColimit p a) (b : Vertex C)
    (l : mk (Named p) ⟶ mk ((diagonal J C).app _ b)) :
    ∃! h : mk (apex p a) ⟶ mk b, legsHom a ≫ send (diagonal J C) h = l := by
  have := MotMappingCore.exponentials.2 J C
  exact desc (v := name p) (g := diagonal J C) a ha b l

end GeoVolumeTwo.MotSmashRawCalculation.Binary
namespace GeoVolumeTwo.MotSmashRawCalculation.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise
variable {C : SSet.{u+1}}

def SumLegs {x y w : Vertex C} (i : mk x ⟶ mk w) (j : mk y ⟶ mk w) :=
  ∀ (b : Vertex C) (a : mk x ⟶ mk b) (d : mk y ⟶ mk b),
    ∃! f : mk w ⟶ mk b, i ≫ f = a ∧ j ≫ f = d

def ProductLegs {x y p : Vertex C} (r : mk p ⟶ mk x) (t : mk p ⟶ mk y) :=
  ∀ (b : Vertex C) (a : mk b ⟶ mk x) (d : mk b ⟶ mk y),
    ∃! f : mk b ⟶ mk p, f ≫ r = a ∧ f ≫ t = d

variable {x y w w' p p' z z' s s' : Vertex C}

lemma SumLegs.ext {i : mk x ⟶ mk w} {j : mk y ⟶ mk w} (h : SumLegs i j)
    {f g : mk w ⟶ mk p} (l : i ≫ f = i ≫ g) (r : j ≫ f = j ≫ g) : f = g :=
  (h _ _ _).unique ⟨l,r⟩ ⟨rfl,rfl⟩

lemma ProductLegs.ext {r : mk p ⟶ mk x} {t : mk p ⟶ mk y} (h : ProductLegs r t)
    {f g : mk w ⟶ mk p} (l : f ≫ r = g ≫ r) (k : f ≫ t = g ≫ t) : f = g :=
  (h _ _ _).unique ⟨l,k⟩ ⟨rfl,rfl⟩

lemma sumIso {i : mk x ⟶ mk w} {j : mk y ⟶ mk w} {i' : mk x ⟶ mk w'} {j' : mk y ⟶ mk w'}
    (h : SumLegs i j) (h' : SumLegs i' j') :
    ∃ e : mk w ≅ mk w', i ≫ e.hom = i' ∧ j ≫ e.hom = j' := by
  obtain ⟨f,⟨a,b⟩,_⟩ := h w' i' j'
  obtain ⟨g,⟨l,r⟩,_⟩ := h' w i j
  exact ⟨⟨f,g,h.ext (by rw [← Category.assoc,a,l,Category.comp_id])
    (by rw [← Category.assoc,b,r,Category.comp_id]),
    h'.ext (by rw [← Category.assoc,l,a,Category.comp_id])
    (by rw [← Category.assoc,r,b,Category.comp_id])⟩,a,b⟩

lemma productIso {r : mk p ⟶ mk x} {t : mk p ⟶ mk y} {r' : mk p' ⟶ mk x} {t' : mk p' ⟶ mk y}
    (h : ProductLegs r t) (h' : ProductLegs r' t') :
    ∃ e : mk p ≅ mk p', e.hom ≫ r' = r ∧ e.hom ≫ t' = t := by
  obtain ⟨f,⟨a,b⟩,_⟩ := h' p r t
  obtain ⟨g,⟨l,k⟩,_⟩ := h p' r' t'
  exact ⟨⟨f,g,h.ext (by rw [Category.assoc,l,a,Category.id_comp])
    (by rw [Category.assoc,k,b,Category.id_comp]),
    h'.ext (by rw [Category.assoc,a,l,Category.id_comp])
    (by rw [Category.assoc,b,k,Category.id_comp])⟩,a,b⟩

variable [C.Quasicategory]
end GeoVolumeTwo.MotSmashRawCalculation.Binary
/- Evaluate binary cone legs as actual edges and track their images under a functor. -/
namespace GeoVolumeTwo.MotSmashRawCalculation.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border
variable {A B C : SSet.{u+1}}
lemma named_post (f : A ⟶ B) (g : B ⟶ C) :
    ((ihom A).map g).app _ (Named f) = Named (f ≫ g) := by
  have h : name f ≫ (ihom A).map g = name (f ≫ g) := by
    rw [name,← curry_natural_right,Category.assoc]; rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) PUnit.unit

lemma named_pre (f : A ⟶ B) (g : B ⟶ C) :
    ((pre f).app C).app _ (Named g) = Named (f ≫ g) := by
  have h : name g ≫ (pre f).app C = name (f ≫ g) := by
    apply uncurry_injective
    rw [uncurry_pre_app,name,name,uncurry_curry,uncurry_curry]; rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) PUnit.unit

lemma eval_post (F : A ⟶ B) (i : Fin 2) :
    (ihom bd).map F ≫ proj B i = proj A i ≫ F := by
  rw [proj_eq,← Category.id_comp ((ihom bd).map F),uncurry_natural_right]
  rfl

def point (p : bd ⟶ A) (i : Fin 2) : Vertex A := (proj A i).app _ (Named p)
lemma point_map (F : A ⟶ B) (p : bd ⟶ A) (i : Fin 2) : point (p ≫ F) i = F.app _ (point p i) := by
  unfold point
  rw [← named_post]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (eval_post F i) _) _

def inEdge {p : bd ⟶ A} (c : Vertex (cocones p)) (i : Fin 2) :
    Edge (point p i) (foot c) :=
  ⟨(proj A i).app _ (component c).edge, (δ_naturality_apply _ _ _).symm.trans
    (congrArg ((proj A i).app _) (component c).src_eq),
    (δ_naturality_apply _ _ _).symm.trans
      ((congrArg ((proj A i).app _) (component c).tgt_eq).trans (at_diag i (foot c)))⟩

def outEdge {p : bd ⟶ A} (c : Vertex (cones p)) (i : Fin 2) :
    Edge (foot c) (point p i) :=
  ⟨(proj A i).app _ (component c).edge, (δ_naturality_apply _ _ _).symm.trans
    ((congrArg ((proj A i).app _) (component c).src_eq).trans (at_diag i (foot c))),
    (δ_naturality_apply _ _ _).symm.trans
      (congrArg ((proj A i).app _) (component c).tgt_eq)⟩

lemma adjust_right {x y z : Vertex C} (e : Edge x y) (f : Edge x z) (h : e.edge = f.edge)
    (k : y = z) : homMk e ≫ eqToHom (congrArg mk k) = homMk f := by
  subst z
  rw [eqToHom_refl,Category.comp_id,show e = f from Edge.ext h]

lemma adjust_left {x y z : Vertex C} (e : Edge y x) (f : Edge z x) (h : e.edge = f.edge)
    (k : z = y) : eqToHom (congrArg mk k) ≫ homMk e = homMk f := by
  subst z
  rw [eqToHom_refl,Category.id_comp,show e = f from Edge.ext h]

lemma in_hom {p : bd ⟶ A} (c : Vertex (cocones p)) (i : Fin 2) :
    injectLeg (x := Named p) (a := foot c) i (homMk (component c)) = homMk (inEdge c i) :=
  adjust_right ((component c).map (proj A i)) (inEdge c i) rfl (at_diag i (foot c))

lemma out_hom {p : bd ⟶ A} (c : Vertex (cones p)) (i : Fin 2) :
    projectLeg (x := Named p) (a := foot c) i (homMk (component c)) = homMk (outEdge c i) :=
  adjust_left ((component c).map (proj A i)) (outEdge c i) rfl (at_diag i (foot c)).symm

end GeoVolumeTwo.MotSmashRawCalculation.Binary

/- Transport binary universal properties to the homotopy category. -/
namespace GeoVolumeTwo.MotSmashRawCalculation.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border
variable {A B C : SSet.{u+1}}

lemma sumOfColimit [A.Quasicategory] {p : bd ⟶ A} (c : Vertex (cocones p)) (hc : Mot.IsColimit p c) :
    SumLegs (homMk (inEdge c 0)) (homMk (inEdge c 1)) := by
  have := MotMappingCore.exponentials.2 bd A
  let m : mk (Named p) ⟶ mk ((diagonal bd A).app _ (foot c)) := homMk (component c)
  intro b l r
  obtain ⟨k,h,j⟩ := inject_pair (x := Named p) (a := b) l r
  apply uniqueOf (universal c hc b k)
  intro f
  change (m ≫ send (diagonal bd A) f = k) ↔ _
  erw [← in_hom,← in_hom]
  constructor
  · intro e
    exact ⟨(inject_comp 0 m f).symm.trans ((congrArg (injectLeg 0) e).trans h),
      (inject_comp 1 m f).symm.trans ((congrArg (injectLeg 1) e).trans j)⟩
  · rintro ⟨u,v⟩
    exact inject_ext ((inject_comp 0 m f).trans (u.trans h.symm))
      ((inject_comp 1 m f).trans (v.trans j.symm))

lemma productOfLimit [A.Quasicategory] {p : bd ⟶ A} (c : Vertex (cones p)) (hc : Mot.IsLimit p c) :
    ProductLegs (homMk (outEdge c 0)) (homMk (outEdge c 1)) := by
  have := MotMappingCore.exponentials.2 bd A
  let m : mk ((diagonal bd A).app _ (foot c)) ⟶ mk (Named p) := homMk (component c)
  intro b l r
  obtain ⟨k,h,j⟩ := project_pair (x := Named p) (a := b) l r
  apply uniqueOf (liftTo (v := name p) (g := diagonal bd A) c hc b k)
  intro f
  change (send (diagonal bd A) f ≫ m = k) ↔ _
  erw [← out_hom,← out_hom]
  constructor
  · intro e
    exact ⟨(project_comp 0 m f).symm.trans ((congrArg (projectLeg 0) e).trans h),
      (project_comp 1 m f).symm.trans ((congrArg (projectLeg 1) e).trans j)⟩
  · rintro ⟨u,v⟩
    exact project_ext ((project_comp 0 m f).trans (u.trans h.symm))
      ((project_comp 1 m f).trans (v.trans j.symm))

end GeoVolumeTwo.MotSmashRawCalculation.Binary

end


open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotSmashRawCalculation
open Mot Mot.MappingCore Mot.MappingUniversal MotMappingCore Pointwise Comparison SSet
open Mot.Based MotMappingPointwise MotSmashColimits MotMappingPointwise.Border
open SSet.HomotopyCategory Binary
set_option maxHeartbeats 500000
variable {J C A T : SSet.{u+1}}

def endpoint (i : Fin 2) : Vertex bd.{u+1} :=
  ⟨stdSimplex.const 1 i _,by
    intro h
    obtain ⟨j,hj⟩ := h (1-i)
    change i = 1-i at hj
    omega⟩

lemma endpointCases (x : Vertex bd.{u+1}) : x = endpoint 0 ∨ x = endpoint 1 := by
  have e : x = endpoint (stdSimplex.obj₀Equiv x.val) :=
    Subtype.ext (stdSimplex.obj₀Equiv.symm_apply_apply x.val).symm
  generalize stdSimplex.obj₀Equiv x.val = i at e
  fin_cases i
  · exact Or.inl e
  · exact Or.inr e

lemma evalPoint (g : bd ⟶ C) (i : Fin 2) : g.app _ (endpoint i) = point g i := by
  have k : name g ≫ proj C i = SSet.const (g.app _ (endpoint i)) := by
    rw [proj_eq,name,uncurry_curry,← SSet.const_comp]
    rfl
  have l := ConcreteCategory.congr_hom (NatTrans.congr_app k (op ⦋0⦌)) PUnit.unit
  rw [constVertex] at l
  exact l.symm

lemma turnProj (g : bd ⟶ Mapping A C) (i : Fin 2) :
    Named (Family.turn g ≫ proj C i) = point g i := by
  rw [← evalPoint,← evaluateTurn g (endpoint i)]
  rfl

def Respects (f : J ⟶ A) (c : Vertex (CC f)) (x : Vertex (Mapping A C)) :=
  ∀ p : A ⟶ C, Named p = x → Carries f c p

variable [A.Quasicategory] [C.Quasicategory] {f : J ⟶ A} {c : Vertex (CC f)}
omit [A.Quasicategory] [C.Quasicategory] in
lemma respectsNamed {p : A ⟶ C} (h : Carries f c p) : Respects f c (Named p) := by
  intro q e
  rwa [named_inj e]

lemma respectsSum (hj : Small.{u} J.N) (hc : HasSmallColimits.{u+1,u} C)
    {x y z : Vertex (Mapping A C)} {i : mk x ⟶ mk z} {j : mk y ⟶ mk z}
    (hs : SumLegs i j) (hx : Respects f c x) (hy : Respects f c y) : Respects f c z := by
  have := MotMappingCore.exponentials.2 A C
  obtain ⟨g,rfl,rfl⟩ := Binary.pairDiagram x y
  obtain ⟨d,h,_⟩ := Family.jointOfFamily 0 g (hc bd (by infer_instance))
  obtain ⟨e,_,_⟩ := sumIso (sumOfColimit d h) hs
  intro q eq
  subst z
  apply carriesColimit hj hc (by infer_instance) g d h _ q e
  intro b
  rcases endpointCases b with rfl|rfl
  · rw [evalPoint]; exact hx
  · rw [evalPoint]; exact hy

omit [A.Quasicategory] [C.Quasicategory] in
lemma familyOfLimit {a b : A ⟶ C} (g : bd ⟶ Mapping A C)
    (l : point g 0 = Named a) (r : point g 1 = Named b)
    (d : Vertex (cones g)) (w : ∀ x : Vertex A, ∃ c : Vertex (cones (g ≫ evaluate C x)),
      c.val.1 = (evaluate C x).app _ d.val.1 ∧
      c.val.2 = (act ((ihom bd).map (evaluate C x))).app _ d.val.2 ∧ IsLimit _ c) :
    ∃ q : A ⟶ C, Named q = d.val.1 ∧ Products.ProductFamily a b q := by
  obtain ⟨s,h⟩ := Family.rep (i := 1) (f := g) d
  have e : Family.turn g = pairEnds a b := by
    apply proj_ext
    · rw [pair_left]; exact named_inj ((turnProj g 0).trans l)
    · rw [pair_right]; exact named_inj ((turnProj g 1).trans r)
  refine ⟨s ≫ Frame.tip,?_,s ≫ Frame.line,(Frame.sides s).2,
    (Frame.sides s).1.trans (h.base.trans e),?_⟩
  · have k := h.witness.obj
    erw [SSet.const_comp,Category.assoc] at k
    change fst A pt ≫ s ≫ Frame.tip = uncurry (SSet.const d.val.1) at k
    unfold Named name
    rw [show (ρ_ A).hom = fst A pt from rfl,k,curry_uncurry,constVertex]
  · intro x
    obtain ⟨c,u,v,t⟩ := w x
    exact ⟨_,c,u.trans (h.point x).1.symm,v.trans (h.point x).2.symm,t⟩

lemma respectsProduct (hl : ∀ g : bd ⟶ C, ∃ c, IsLimit g c) {a b : A ⟶ C}
    {z : Vertex (Mapping A C)} {i : mk z ⟶ mk (Named a)} {j : mk z ⟶ mk (Named b)}
    (hs : ProductLegs i j) (h : ∀ q, Products.ProductFamily a b q → Carries f c q) :
    Respects f c z := by
  have := MotMappingCore.exponentials.2 A C
  obtain ⟨g,l,r⟩ := Binary.pairDiagram (Named a) (Named b)
  obtain ⟨d,hd,w⟩ := Family.jointOfFamily 1 g hl
  obtain ⟨q,eq,hq⟩ := familyOfLimit g l r d w
  have iso {x y : Vertex (Mapping A C)} {p : mk z ⟶ mk x} {t : mk z ⟶ mk y}
      (k : ProductLegs p t) (L : point g 0 = x) (R : point g 1 = y) :
      Nonempty (mk d.val.1 ≅ mk z) := by
    subst x y
    obtain ⟨e,_,_⟩ := productIso (productOfLimit d hd) k
    exact ⟨e⟩
  obtain ⟨e⟩ := iso hs l r
  intro v ev
  rw [← eq,← ev] at e
  exact carriesIso e (h q hq)
section
omit [C.Quasicategory]
open Motivic
lemma vertices (x : Vertex (Motivic.Span.{u})) :
    x = (Motivic.Span.δ 1) (SSet.yonedaEquiv (branch 2 (by decide))) ∨
    x = (Motivic.Span.δ 0) (SSet.yonedaEquiv (branch 2 (by decide))) ∨
    x = (Motivic.Span.δ 0) (SSet.yonedaEquiv (branch 1 (by decide))) := by
  have h := stdSimplex.obj₀Equiv.symm_apply_apply x.val
  generalize stdSimplex.obj₀Equiv x.val = i at h
  fin_cases i
  · left; apply Subtype.ext; rw [← h]; apply stdSimplex.obj₀Equiv.injective; decide
  · right; left; apply Subtype.ext; rw [← h]; apply stdSimplex.obj₀Equiv.injective; decide
  · right; right; apply Subtype.ext; rw [← h]; apply stdSimplex.obj₀Equiv.injective; decide

structure Branches (p : Motivic.Span ⟶ C) {w x y : Vertex C} (a : Edge w x) (b : Edge w y) : Prop where
  first : SSet.yonedaEquiv (branch 2 (by decide) ≫ p) = a.edge
  second : SSet.yonedaEquiv (branch 1 (by decide) ≫ p) = b.edge

lemma vertex_test {p : Motivic.Span ⟶ C} {w x y : Vertex C}
    {a : Edge w x} {b : Edge w y} (h : Branches p a b) (P : Vertex C → Prop)
    (hw : P w) (hx : P x) (hy : P y) (i : Vertex Motivic.Span) : P (p.app _ i) := by
  rcases vertices i with rfl|rfl|rfl
  · rw [δ_naturality_apply,← SSet.yonedaEquiv_comp,h.first,a.src_eq]; exact hw
  · rw [δ_naturality_apply,← SSet.yonedaEquiv_comp,h.first,a.tgt_eq]; exact hx
  · rw [δ_naturality_apply,← SSet.yonedaEquiv_comp,h.second,b.tgt_eq]; exact hy

end

lemma quotientCarries (hj : Small.{u} J.N) (j : Contraction J)
    (hc : HasSmallColimits.{u+1,u} C) (hl : ∀ g : bd ⟶ C, ∃ c, IsLimit g c)
    {x y q : A ⟶ C} {z : Vertex C} {w v : Vertex (Mapping A C)}
    {l : mk (Named x) ⟶ mk w} {m : mk (Named y) ⟶ mk w}
    {r : mk v ⟶ mk (Named x)} {s : mk v ⟶ mk (Named y)}
    (hs : SumLegs l m) (hp : ProductLegs r s)
    {a : Edge w v} {b : Edge w (Named (SSet.const z))}
    {g : Motivic.Span ⟶ Mapping A C} {d : Vertex (CC g)}
    (hb : Branches g a b) (hd : IsColimit g d) (e : mk d.val.1 ≅ mk (Named q))
    (hx : Carries f c x) (hy : Carries f c y)
    (h : ∀ u, Products.ProductFamily x y u → Carries f c u) :
    Carries f c q := by
  apply carriesColimit hj hc (by infer_instance) g d hd _ q e
  exact vertex_test hb (Respects f c)
    (respectsSum hj hc hs (respectsNamed hx) (respectsNamed hy))
    (respectsProduct hl hp h) (respectsNamed (constantCarries j z f c))

omit [A.Quasicategory] in
lemma carriesId (hc : IsColimit f c) : Carries f c (𝟙 A) := by
  have h : pushCC f (𝟙 A) = 𝟙 (CC f) := by
    apply coneExt
    · rfl
    have k := mapLine (𝟙 (CC f)) (𝟙 A)
    rw [Category.id_comp,act,CategoryTheory.Functor.map_id] at k
    exact k.trans (Category.comp_id _)
  unfold Carries
  rw [h]
  exact hc

open private GeoVolumeTwo.Mot.Based.Products.ProductFamily.precomp from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedProducts

omit [A.Quasicategory] in
lemma separateOfZero {t : Vertex C} (hc : HasSmallColimits.{u+1,u} (Based.Under t))
    (hl : ∀ g : bd ⟶ Based.Under t, (∃ d, IsLimit g d) ∧ ∀ d, IsLimit g d ↔
      ∃ e, MappingPointwise.imageCone (Based.forget t) g d e ∧ IsLimit _ e)
    (p : C ⊗ C ⟶ C) (hp : Adj (Products.dup C) p) (hs : Separate p)
    (raw : Based.Under t ⊗ Based.Under t ⟶ Based.Under t)
    (z : Vertex (Based.Under t)) (hz : Initial z)
    {w v : Vertex (Mapping (Based.Under t ⊗ Based.Under t) (Based.Under t))}
    {l : mk (Named (fst _ _)) ⟶ mk w} {m : mk (Named (snd _ _)) ⟶ mk w}
    {r : mk v ⟶ mk (Named (fst _ _))} {s : mk v ⟶ mk (Named (snd _ _))}
    (sum : SumLegs l m) (prod : ProductLegs r s)
    {a : Edge w v} {b : Edge w (Named (SSet.const z))}
    {g : Motivic.Span ⟶ Mapping (Based.Under t ⊗ Based.Under t) (Based.Under t)}
    {d : Vertex (CC g)} (hb : Branches g a b) (hd : IsColimit g d)
    (e : mk d.val.1 ≅ mk (Named raw))
    (zero : ∀ x, Initial (raw.app _ (x,z)) ∧ Initial (raw.app _ (z,x))) :
    Separate raw := by
  let B := Based.Under t
  have : B.Quasicategory := pathsQuasi _ _
  have : (B ⊗ B).Quasicategory := productQuasi
  intro x
  have aux (u : B ⟶ B ⊗ B)
      (hu : (u ≫ fst _ _ = SSet.const x ∧ u ≫ snd _ _ = 𝟙 _) ∨
            (u ≫ fst _ _ = 𝟙 _ ∧ u ≫ snd _ _ = SSet.const x))
      (h0 : Initial ((u ≫ raw).app _ z)) : Relations.Preserves.{u+1,u} (u ≫ raw) := by
    apply preservesOfContractions _ hz h0
    intro L hL j f c h
    change Carries f c (u ≫ raw)
    rw [← carriesComp]
    apply quotientCarries hL j hc (fun g => (hl g).1) sum prod hb hd e
    · rw [carriesComp]
      rcases hu with h'|h'
      · rw [h'.1]; exact constantCarries j x f c
      · rw [h'.1]; exact carriesId h
    · rw [carriesComp]
      rcases hu with h'|h'
      · rw [h'.2]; exact carriesId h
      · rw [h'.2]; exact constantCarries j x f c
    · intro q hq
      rw [carriesComp]
      apply pointedProductCarries hp hs (fun g d => ((hl g).2 d).mp) x _ hL j f c h
      have k := hq.precomp u
      rcases hu with h'|h'
      · left; rwa [h'.1,h'.2] at k
      · right; rwa [h'.1,h'.2] at k
  exact ⟨aux _ (.inl ⟨lift_fst _ _,lift_snd _ _⟩) (by change Initial (raw.app _ ((SSet.const (X := B) x).app _ z,z)); rw [constVertex]; exact (zero x).1),
    aux _ (.inr ⟨lift_fst _ _,lift_snd _ _⟩) (by change Initial (raw.app _ (z,(SSet.const (X := B) x).app _ z)); rw [constVertex]; exact (zero x).2)⟩

end GeoVolumeTwo.MotSmashRawCalculation

end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotSmashRawCalculation
open Mot Mot.MappingCore Mot.MappingUniversal MotMappingCore Pointwise Comparison SSet
open Mot.Based MotMappingPointwise MotSmashColimits MotMappingPointwise.Border
open SSet.HomotopyCategory Square
set_option maxHeartbeats 120000
variable {C T U : SSet.{u+1}} {w v z : Vertex C}

def repeatEdge (e : Edge w v) (T : SSet.{u+1}) := toUnit T ≫ encode e
lemma repeatAt (e : Edge w v) (i : Fin 2) :
    repeatEdge e T ≫ evalAt C 1 i = SSet.const (C.δ i.rev e.edge) := by
  rw [repeatEdge,Category.assoc,encode_end,comp_const]

lemma repeatStart (e : Edge w v) : repeatEdge e T ≫ src C = SSet.const w := by
  rw [repeatEdge,Category.assoc,encode_src,comp_const]
lemma repeatEnd (e : Edge w v) : repeatEdge e T ≫ tgt C = SSet.const v := by
  rw [repeatEdge,Category.assoc,encode_tgt,comp_const]

variable [C.Quasicategory]
lemma flatGood (x : T ⟶ C) : Good ((Pointwise.flip T C 1).symm (still x)) := by
  apply detect
  intro j
  rw [eval_flip]
  change Good (readSimplex (SSet.const ((still x).app _ j)))
  rw [stillVertex]
  have k : SSet.const (X := pt) (frozen Δ[1] (x.app _ j)) = ident (x.app _ j) := by
    apply uncurry_injective
    rw [frozenEq,ident,uncurry_curry]
  rw [k,readIdent]
  exact goodConstant _ _

lemma liftCollapse (b : Edge w z) (hz : Initial z) (i : U ⟶ T) [Mono i]
    (y : T ⟶ C) (s : U ⟶ Arr (Arr C))
    (l : s ≫ act (src C) = i ≫ repeatEdge b T) (r : s ≫ act (tgt C) = i ≫ still y) :
    ∃ d : T ⟶ Arr (Arr C), d ≫ act (src C) = repeatEdge b T ∧
      d ≫ act (tgt C) = still y ∧ i ≫ d = s := by
  obtain ⟨x,xs,xt,k⟩ := fromInitial hz i y (s ≫ tgt _)
    (by rw [src,← ev,show s ≫ act (evalAt _ 1 0) = _ from l,Category.assoc,
      show repeatEdge b T ≫ evalAt _ 1 1 = _ from repeatEnd b,comp_const])
    (by rw [tgt,← ev,show s ≫ act (evalAt _ 1 1) = _ from r,Category.assoc,stillEnd])
  obtain ⟨p,p₂,p₀,ip⟩ := liftSpine i (repeatEdge b T) x (tri s 1)
    (by rw [repeatEnd,xs]) ((left s).trans l) ((top s).trans k.symm)
  obtain ⟨q,q₀,q₁,iq⟩ := liftRight i (still y) (p ≫ edgeRestriction C 1) (tri s 0)
    (by rw [(faceEnds p).2.1,p₀,xt,tgt,stillEnd]) (flatGood y)
    ((right s).trans r) (by rw [← Category.assoc,ip,seam])
  obtain ⟨d,u,v⟩ := Square.glue q p q₁
  exact ⟨d,by rw [← left,v,p₂],by rw [← right,u,q₀],
    Square.ext (by rw [triPre,u,iq]) (by rw [triPre,v,ip])⟩

lemma liftEquiv (a : Edge w v) (ha : IsIso (homMk a)) (i : U ⟶ T) [Mono i]
    (x : T ⟶ Arr C) (xs : x ≫ src C = SSet.const w) (y : T ⟶ C) (xt : x ≫ tgt C = y)
    (s : U ⟶ Arr (Arr C)) (k : s ≫ src _ = i ≫ x)
    (l : s ≫ act (src C) = i ≫ repeatEdge a T) (r : s ≫ act (tgt C) = i ≫ still y) :
    ∃ d : T ⟶ Arr (Arr C), d ≫ act (src C) = repeatEdge a T ∧
      d ≫ act (tgt C) = still y ∧ i ≫ d = s ∧ d ≫ src _ = x := by
  obtain ⟨p,p₂,p₀,ip⟩ := liftSpine i x (still y) (tri s 0)
    (by rw [xt,src,stillEnd]) ((bottom s).trans k) ((right s).trans r)
  have hg : Good (readSimplex (encode a)) := by rw [encode,read_name]; exact (good_iff a).mpr ha
  obtain ⟨q,q₂,q₁,iq⟩ := liftLeft i (repeatEdge a T) (p ≫ edgeRestriction C 1) (tri s 1)
    (by rw [(faceEnds p).1,p₂,xs,repeatStart]) (readGood _ hg _)
    ((left s).trans l) (by rw [← Category.assoc,ip,seam])
  obtain ⟨d,u,v⟩ := Square.glue p q q₁.symm
  exact ⟨d,by rw [← left,v,q₂],by rw [← right,u,p₀],
    Square.ext (by rw [triPre,u,ip]) (by rw [triPre,v,iq]),by rw [← bottom,u,p₂]⟩

section
omit [C.Quasicategory]
variable {g : Motivic.Span ⟶ C}

def cell (j : Δ[1] ⟶ Motivic.Span) (c : T ⟶ CC g) := curry ((j ▷ T) ≫ line c)

lemma cellPre (j : Δ[1] ⟶ Motivic.Span) (i : U ⟶ T) (c : T ⟶ CC g) :
    cell j (i ≫ c) = i ≫ cell j c := by
  apply uncurry_injective
  rw [uncurry_natural_left,cell,cell,uncurry_curry,uncurry_curry,preLine]; rfl

lemma cellLeft (j : Δ[1] ⟶ Motivic.Span) (c : T ⟶ CC g)
    (a : Edge w v) (ha : SSet.yonedaEquiv (j ≫ g) = a.edge) :
    cell j c ≫ act (src C) = repeatEdge a T := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,cell,uncurry_curry,Category.assoc,(side c).1,
    whiskerRight_fst_assoc,repeatEdge,encode,name,uncurry_natural_left,uncurry_curry,
    ← ha,Equiv.symm_apply_apply]
  rfl

lemma cellRight (j : Δ[1] ⟶ Motivic.Span) (c : T ⟶ CC g) :
    cell j c ≫ act (tgt C) = still (tip c) := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,cell,uncurry_curry,Category.assoc,(side c).2,still,uncurry_curry]; rfl

abbrev ja := Motivic.branch.{u} 2 (by decide)
abbrev jb := Motivic.branch.{u} 1 (by decide)

lemma cellSeam (c : T ⟶ CC g) : cell ja c ≫ src _ = cell jb c ≫ src _ := by
  rw [src,← end_uncurry,← end_uncurry,cell,cell,uncurry_curry,uncurry_curry]
  have h : stdSimplex.δ (1 : Fin 2) ≫ ja.{u} = stdSimplex.δ (1 : Fin 2) ≫ jb := horn₂₀.isPushout.w
  let m : T ⟶ Δ[0] ⊗ T := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 T)
  have e : atEnd 0 T = m ≫ (stdSimplex.δ (1 : Fin 2) ▷ T) := by
    rw [stdSimplex.δ_one_eq_const]; rfl
  rw [e,Category.assoc,Category.assoc,← Category.assoc (stdSimplex.δ _ ▷ T),← Category.assoc (stdSimplex.δ _ ▷ T),← comp_whiskerRight,← comp_whiskerRight,h]

lemma joinCells (y : T ⟶ C) (p q : T ⟶ Arr (Arr C))
    (h : p ≫ src _ = q ≫ src _) {a : Edge w v} {b : Edge w z} (br : Branches g a b)
    (pl : p ≫ act (src C) = repeatEdge a T) (pr : p ≫ act (tgt C) = still y)
    (ql : q ≫ act (src C) = repeatEdge b T) (qr : q ≫ act (tgt C) = still y) :
    ∃ c : T ⟶ CC g, tip c = y ∧ cell ja c = p ∧ cell jb c = q := by
  have e : (stdSimplex.δ (1 : Fin 2) ▷ T) ≫ uncurry p =
      (stdSimplex.δ (1 : Fin 2) ▷ T) ≫ uncurry q := by
    rw [stdSimplex.δ_one_eq_const]
    have k := congrArg (snd Δ[0] T ≫ ·) h
    rw [src,← end_uncurry,← end_uncurry] at k
    exact k
  let po := horn₂₀.isPushout.map (tensorRight T)
  obtain ⟨d,l,r⟩ := po.exists_desc _ _ e
  change (ja ▷ T) ≫ d = uncurry p at l
  change (jb ▷ T) ≫ d = uncurry q at r
  have L : d ≫ src C = fst _ _ ≫ g := by
    apply po.hom_ext
    · change (ja ▷ T) ≫ _ = (ja ▷ T) ≫ _
      rw [← Category.assoc,l,← uncurry_natural_right,show p ≫ _ = _ from pl,repeatEdge,
        encode,name,uncurry_natural_left,uncurry_curry,← br.first,Equiv.symm_apply_apply,
        whiskerRight_fst_assoc]; rfl
    · change (jb ▷ T) ≫ _ = (jb ▷ T) ≫ _
      rw [← Category.assoc,r,← uncurry_natural_right,show q ≫ _ = _ from ql,repeatEdge,
        encode,name,uncurry_natural_left,uncurry_curry,← br.second,Equiv.symm_apply_apply,
        whiskerRight_fst_assoc]; rfl
  have R : d ≫ tgt C = snd _ _ ≫ y := by
    apply po.hom_ext
    · change (ja ▷ T) ≫ _ = (ja ▷ T) ≫ _
      rw [← Category.assoc,l,← uncurry_natural_right,show p ≫ _ = _ from pr,still,uncurry_curry]; rfl
    · change (jb ▷ T) ≫ _ = (jb ▷ T) ≫ _
      rw [← Category.assoc,r,← uncurry_natural_right,show q ≫ _ = _ from qr,still,uncurry_curry]; rfl
  obtain ⟨c,k,m⟩ := build y d L R
  exact ⟨c,k,by rw [cell,m,l,curry_uncurry],by rw [cell,m,r,curry_uncurry]⟩
end

lemma zeroSpan {g : Motivic.Span ⟶ C} {a : Edge w v} {b : Edge w z}
    (br : Branches g a b) (ha : IsIso (homMk a)) (hz : Initial z)
    (c : Vertex (CC g)) (hc : IsColimit g c) : Initial c.val.1 := by
  refine (initialIff (base (fixedDiagram g) (diagonal _ _)) ?_ c).mp hc
  intro U T i _ d y e
  change tip d = i ≫ y at e
  obtain ⟨q,ql,qr,iq⟩ := liftCollapse b hz i y (cell jb d)
    (by rw [cellLeft _ _ b br.second,repeatEdge,repeatEdge,← Category.assoc,
      show i ≫ toUnit T = toUnit U from SemiCartesianMonoidalCategory.toUnit_unique _ _])
    (by rw [cellRight,e,stillPre])
  obtain ⟨p,pl,pr,ip,h⟩ := liftEquiv a ha i (q ≫ src _) (by
      rw [src,← ev,show q ≫ act (evalAt _ 1 0) = _ from ql]; exact repeatStart b)
    y (by rw [tgt,← ev,show q ≫ act (evalAt _ 1 1) = _ from qr,stillEnd]) (cell ja d)
    (by rw [← Category.assoc,iq,cellSeam])
    (by rw [cellLeft _ _ a br.first,repeatEdge,repeatEdge,← Category.assoc,
      show i ≫ toUnit T = toUnit U from SemiCartesianMonoidalCategory.toUnit_unique _ _])
    (by rw [cellRight,e,stillPre])
  obtain ⟨k,u,l,r⟩ := joinCells y p q h br pl pr ql qr
  refine ⟨k,coneExt (by change i ≫ tip k = _; rw [u,e]) ?_,u⟩
  apply (horn₂₀.isPushout.map (tensorRight U)).hom_ext
  · apply curry_injective
    change cell ja (i ≫ k) = cell ja d
    rw [cellPre,l,ip]
  · apply curry_injective
    change cell jb (i ≫ k) = cell jb d
    rw [cellPre,r,iq]

end GeoVolumeTwo.MotSmashRawCalculation
namespace GeoVolumeTwo.MotSmashRawCalculation.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border
variable {A B C : SSet.{u+1}}
structure PreservesPair (F : A ⟶ B) (x y : Vertex A) : Prop where
  sum : ∀ {w} {i : mk x ⟶ mk w} {j : mk y ⟶ mk w}, SumLegs i j → SumLegs (send F i) (send F j)
  prod : ∀ {p} {r : mk p ⟶ mk x} {t : mk p ⟶ mk y}, ProductLegs r t →
    ProductLegs (send F r) (send F t)

lemma send_ident (F : A ⟶ B) (x : Vertex A) : send F (𝟙 (mk x)) = 𝟙 _ :=
  (mapHomotopyCategory F).map_id _

lemma in_map (F : A ⟶ B) {p : bd ⟶ A} (c : Vertex (cocones p)) (i : Fin 2) :
    (inEdge ((mapCocone p F).app _ c) i).edge = F.app _ (inEdge c i).edge := by
  have eq : (component ((mapCocone p F).app _ c)).edge =
      ((ihom bd).map F).app _ (component c).edge := by
    refine Eq.trans ?_ (readAct (SSet.const (bar c)) ((ihom bd).map F))
    rw [SSet.const_comp]; rfl
  unfold inEdge
  change (proj B i).app _ (component ((mapCocone p F).app _ c)).edge = _
  rw [eq]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (eval_post F i) _) (component c).edge

lemma out_map (F : A ⟶ B) {p : bd ⟶ A} (c : Vertex (cones p)) (i : Fin 2) :
    (outEdge ((mapCone p F).app _ c) i).edge = F.app _ (outEdge c i).edge := by
  have eq : (component ((mapCone p F).app _ c)).edge =
      ((ihom bd).map F).app _ (component c).edge := by
    refine Eq.trans ?_ (readAct (SSet.const (bar c)) ((ihom bd).map F))
    rw [SSet.const_comp]; rfl
  unfold outEdge
  change (proj B i).app _ (component ((mapCone p F).app _ c)).edge = _
  rw [eq]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (eval_post F i) _) (component c).edge
lemma mapSum [B.Quasicategory] (F : A ⟶ B) {p : bd ⟶ A} (c : Vertex (cocones p))
    (h : Mot.IsColimit _ ((mapCocone p F).app _ c)) :
    SumLegs (send F (homMk (inEdge c 0))) (send F (homMk (inEdge c 1))) := by
  have aux {x y x' y' w : Vertex B} (a : Edge x w) (b : Edge y w) (a' : Edge x' w) (b' : Edge y' w)
      (hx : x = x') (hy : y = y') (l : a.edge = a'.edge) (r : b.edge = b'.edge)
      (s : SumLegs (homMk a) (homMk b)) : SumLegs (homMk a') (homMk b') := by
    subst x' y'
    rwa [← show a = a' from Edge.ext l,← show b = b' from Edge.ext r]
  exact aux _ _ ((inEdge c 0).map F) ((inEdge c 1).map F) (point_map F p 0) (point_map F p 1)
    (in_map F c 0) (in_map F c 1) (sumOfColimit _ h)

lemma mapProduct [B.Quasicategory] (F : A ⟶ B) {p : bd ⟶ A} (c : Vertex (cones p))
    (h : Mot.IsLimit _ ((mapCone p F).app _ c)) :
    ProductLegs (send F (homMk (outEdge c 0))) (send F (homMk (outEdge c 1))) := by
  have aux {x y x' y' w : Vertex B} (a : Edge w x) (b : Edge w y) (a' : Edge w x') (b' : Edge w y')
      (hx : x = x') (hy : y = y') (l : a.edge = a'.edge) (r : b.edge = b'.edge)
      (s : ProductLegs (homMk a) (homMk b)) : ProductLegs (homMk a') (homMk b') := by
    subst x' y'
    rwa [← show a = a' from Edge.ext l,← show b = b' from Edge.ext r]
  exact aux _ _ ((outEdge c 0).map F) ((outEdge c 1).map F) (point_map F p 0) (point_map F p 1)
    (out_map F c 0) (out_map F c 1) (productOfLimit _ h)

end GeoVolumeTwo.MotSmashRawCalculation.Binary

/- A single preserved universal cone and cocone suffice for every choice of legs. -/
namespace GeoVolumeTwo.MotSmashRawCalculation.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border
variable {A B C : SSet.{u+1}}

lemma sum_change {x y w z : Vertex A} {i : mk x ⟶ mk w} {j : mk y ⟶ mk w}
    (h : SumLegs i j) (e : mk w ≅ mk z) : SumLegs (i ≫ e.hom) (j ≫ e.hom) := by
  intro b a d
  obtain ⟨f,⟨l,r⟩,k⟩ := h b a d
  refine ⟨e.inv ≫ f,⟨by simp [l],by simp [r]⟩,?_⟩
  rintro g ⟨u,v⟩
  apply (cancel_epi e.hom).mp
  rw [Iso.hom_inv_id_assoc]
  exact k _ ⟨(Category.assoc _ _ _).symm.trans u,(Category.assoc _ _ _).symm.trans v⟩

lemma product_change {x y w z : Vertex A} {i : mk w ⟶ mk x} {j : mk w ⟶ mk y}
    (h : ProductLegs i j) (e : mk z ≅ mk w) : ProductLegs (e.hom ≫ i) (e.hom ≫ j) := by
  intro b a d
  obtain ⟨f,⟨l,r⟩,k⟩ := h b a d
  refine ⟨f ≫ e.inv,⟨by simp [l],by simp [r]⟩,?_⟩
  rintro g ⟨u,v⟩
  apply (cancel_mono e.hom).mp
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact k _ ⟨(Category.assoc _ _ _).trans u,(Category.assoc _ _ _).trans v⟩

def sendIso (F : A ⟶ B) {a b : Vertex A} (e : mk a ≅ mk b) :
    mk (F.app _ a) ≅ mk (F.app _ b) := (mapHomotopyCategory F).mapIso e

lemma preserved [A.Quasicategory] [B.Quasicategory] (F : A ⟶ B)
    (col : ∀ p : bd ⟶ A, ∃ c, Mot.IsColimit p c ∧ Mot.IsColimit _ ((mapCocone p F).app _ c))
    (lim : ∀ p : bd ⟶ A, ∃ c, Mot.IsLimit p c ∧ Mot.IsLimit _ ((mapCone p F).app _ c))
    (x y : Vertex A) : PreservesPair F x y := by
  obtain ⟨p,h,k⟩ := pairDiagram x y
  subst x y
  constructor
  · intro w i j s
    obtain ⟨c,hc,mc⟩ := col p
    obtain ⟨e,l,r⟩ := sumIso (sumOfColimit c hc) s
    have v := sum_change (mapSum F c mc) (sendIso F e)
    change SumLegs (_ ≫ send F e.hom) (_ ≫ send F e.hom) at v
    erw [← send_comp,← send_comp,l,r] at v
    exact v
  · intro w i j s
    obtain ⟨c,hc,mc⟩ := lim p
    obtain ⟨e,l,r⟩ := productIso s (productOfLimit c hc)
    have v := product_change (mapProduct F c mc) (sendIso F e)
    change ProductLegs (send F e.hom ≫ _) (send F e.hom ≫ _) at v
    erw [← send_comp,← send_comp,l,r] at v
    exact v

end GeoVolumeTwo.MotSmashRawCalculation.Binary

namespace GeoVolumeTwo.MotSmashRawCalculation.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border
variable {A B C : SSet.{u+1}} {x y w v z : Vertex C}
variable [C.Quasicategory]

lemma onlyHom {a b : Vertex C} (h : Contractible (mappingSpace a b)) (i j : mk a ⟶ mk b) :
    i = j := by
  obtain ⟨e,he⟩ := representative i
  obtain ⟨f,hf⟩ := representative j
  exact he.symm.trans ((contractUnique h e f).trans hf)


lemma zeroBranch {i : mk x ⟶ mk w} {j : mk y ⟶ mk w}
    {r : mk v ⟶ mk x} {s : mk v ⟶ mk y} {a : mk w ⟶ mk v}
    (hs : SumLegs i j) (hp : ProductLegs r s)
    (l : i ≫ a ≫ r = 𝟙 _) (k : j ≫ a ≫ s = 𝟙 _)
    (h : (Initial x ∧ Terminal x) ∨ (Initial y ∧ Terminal y)) : IsIso a := by
  rcases h with ⟨u,t⟩|⟨u,t⟩
  · refine ⟨s ≫ j,hs.ext (onlyHom (u _) _ _) ?_,hp.ext (onlyHom (t _) _ _) ?_⟩
    · rw [← Category.assoc a,← Category.assoc j,k,Category.id_comp,Category.comp_id]
    · rw [Category.assoc,Category.assoc,k,Category.comp_id,Category.id_comp]
  · refine ⟨r ≫ i,hs.ext ?_ (onlyHom (u _) _ _),hp.ext ?_ (onlyHom (t _) _ _)⟩
    · rw [← Category.assoc a,← Category.assoc i,l,Category.id_comp,Category.comp_id]
    · rw [Category.assoc,Category.assoc,l,Category.comp_id,Category.id_comp]

lemma initialIso (e : mk x ≅ mk y) (h : Initial x) : Initial y := by
  obtain ⟨a,k⟩ := representative e.hom
  apply moveUniversal 0 (encode a) (encode_src a) (encode_tgt a) _ h
  rw [encode,read_name]
  exact (good_iff a).mpr (by rw [k]; exact ⟨e.inv,e.hom_inv_id,e.inv_hom_id⟩)

open Mot.MappingCore
omit [C.Quasicategory] in
lemma evalNamed (f : A ⟶ C) (x : Vertex A) : (evaluate C x).app _ (Named f) = f.app _ x := by
  have k : name f ≫ evaluate C x = SSet.const (f.app _ x) := by
    rw [← Family.atK,name,uncurry_curry,← SSet.const_comp]
    rfl
  have l := ConcreteCategory.congr_hom (NatTrans.congr_app k (op ⦋0⦌)) PUnit.unit
  rw [constVertex] at l
  exact l

lemma pairEval (hc : HasSmallColimits.{u+1,u} C)
    (hl : ∀ g : bd ⟶ C, ∃ c, IsLimit g c)
    (k : Vertex A) (x y : Vertex (Mapping A C)) : PreservesPair (evaluate C k) x y := by
  have := MotMappingCore.exponentials.2 A C
  apply preserved
  · intro g
    obtain ⟨d,h,u⟩ := Family.jointOfFamily 0 g (hc _ (by infer_instance))
    obtain ⟨b,l,r,v⟩ := u k
    exact ⟨d,h,(imageCocone_iff _ _ _).mp ⟨b,⟨l,r⟩,v⟩⟩
  · intro g
    obtain ⟨d,h,u⟩ := Family.jointOfFamily 1 g hl
    obtain ⟨b,l,r,v⟩ := u k
    exact ⟨d,h,(imageCone_iff _ _ _).mp ⟨b,⟨l,r⟩,v⟩⟩

end GeoVolumeTwo.MotSmashRawCalculation.Binary

namespace GeoVolumeTwo.MotSmashRawCalculation
open Mot Mot.MappingCore Mot.MappingUniversal MotMappingCore Pointwise Comparison SSet
open Mot.Based MotMappingPointwise MotSmashColimits MotMappingPointwise.Border
open SSet.HomotopyCategory Binary
variable {C A : SSet.{u+1}}

lemma evaluatedZero [C.Quasicategory] [A.Quasicategory] (F : A ⟶ C)
    {x y z w v : Vertex A}
    {i : mk x ⟶ mk w} {j : mk y ⟶ mk w} {r : mk v ⟶ mk x} {s : mk v ⟶ mk y}
    (sum : SumLegs i j) (prod : ProductLegs r s)
    {a : Edge w v} {b : Edge w z} (l : i ≫ homMk a ≫ r = 𝟙 _) (k : j ≫ homMk a ≫ s = 𝟙 _)
    {g : Motivic.Span ⟶ A} {d : Vertex (CC g)}
    (br : Branches g a b) (hd : Carries g d F) (h : PreservesPair F x y)
    (hz : Initial (F.app _ z))
    (u : (Initial (F.app _ x) ∧ Terminal (F.app _ x)) ∨
      (Initial (F.app _ y) ∧ Terminal (F.app _ y))) : Initial (F.app _ d.val.1) := by
  have e : IsIso (homMk (a.map F)) := by
    apply zeroBranch (h.sum sum) (h.prod prod) _ _ u
    · rw [← send_hom,← send_comp,← send_comp,l,send_ident]
    · rw [← send_hom,← send_comp,← send_comp,k,send_ident]
  have B : Branches (g ≫ F) (a.map F) (b.map F) :=
    ⟨by rw [← Category.assoc,SSet.yonedaEquiv_comp,br.first]; rfl,
      by rw [← Category.assoc,SSet.yonedaEquiv_comp,br.second]; rfl⟩
  exact zeroSpan B e hz ((pushCC g F).app _ d) hd

lemma smashZero [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C)
    (hl : ∀ g : bd ⟶ C, ∃ c, IsLimit g c)
    (raw : C ⊗ C ⟶ C) (z : Vertex C) (hz : Initial z) (tz : Terminal z)
    {w v : Vertex (Mapping (C ⊗ C) C)}
    {i : mk (Named (fst _ _)) ⟶ mk w} {j : mk (Named (snd _ _)) ⟶ mk w}
    {r : mk v ⟶ mk (Named (fst _ _))} {s : mk v ⟶ mk (Named (snd _ _))}
    (sum : SumLegs i j) (prod : ProductLegs r s)
    {a : Edge w v} {b : Edge w (Named (SSet.const z))}
    (l : i ≫ homMk a ≫ r = 𝟙 _) (k : j ≫ homMk a ≫ s = 𝟙 _)
    {g : Motivic.Span ⟶ Mapping (C ⊗ C) C} {d : Vertex (CC g)}
    (br : Branches g a b) (hd : IsColimit g d) (e : mk d.val.1 ≅ mk (Named raw)) :
    ∀ x, Initial (raw.app _ (x,z)) ∧ Initial (raw.app _ (z,x)) := by
  have := MotMappingCore.exponentials.2 (C ⊗ C) C
  have step (u : Vertex (C ⊗ C)) (hu : u.1 = z ∨ u.2 = z) : Initial (raw.app _ u) := by
    rw [← evalNamed raw u]
    apply initialIso (sendIso (evaluate C u) e)
    apply evaluatedZero (evaluate C u) sum prod l k br
      ((pointwise (hc _ (by infer_instance)) g d).mp hd u) (pairEval hc hl u _ _)
    · rw [evalNamed,constVertex]; exact hz
    · rw [evalNamed,evalNamed]
      change (Initial u.1 ∧ Terminal u.1) ∨ (Initial u.2 ∧ Terminal u.2)
      rcases hu with h|h
      · left; rw [h]; exact ⟨hz,tz⟩
      · right; rw [h]; exact ⟨hz,tz⟩
  exact fun x => ⟨step (x,z) (.inr rfl),step (z,x) (.inl rfl)⟩

open Motivic
theorem separateRaw {k : Type u} [Field k] (M : Model k) (t : Vertex (P k)) (ht : Terminal t)
    (hl : ∀ g : bd ⟶ Based.Under t, (∃ d, IsLimit g d) ∧ ∀ d, IsLimit g d ↔
      ∃ e, MappingPointwise.imageCone (Based.forget t) g d e ∧ IsLimit _ e)
    (p : P k ⊗ P k ⟶ P k) (hp : Adj (Products.dup _) p) (hs : Separate p)
    (raw : Based.Under t ⊗ Based.Under t ⟶ Based.Under t)
    (z : Vertex (Based.Under t)) (hz : Initial z) (tz : Terminal z)
    {w v : Vertex (Mapping (Based.Under t ⊗ Based.Under t) (Based.Under t))}
    {i : mk (Named (fst _ _)) ⟶ mk w} {j : mk (Named (snd _ _)) ⟶ mk w}
    {r : mk v ⟶ mk (Named (fst _ _))} {s : mk v ⟶ mk (Named (snd _ _))}
    (sum : SumLegs i j) (prod : ProductLegs r s)
    {a : Edge w v} {b : Edge w (Named (SSet.const z))}
    (l : i ≫ homMk a ≫ r = 𝟙 _) (k' : j ≫ homMk a ≫ s = 𝟙 _)
    {g : Motivic.Span ⟶ Mapping (Based.Under t ⊗ Based.Under t) (Based.Under t)}
    {d : Vertex (CC g)} (br : Branches g a b) (hd : IsColimit g d)
    (e : mk d.val.1 ≅ mk (Named raw)) : Separate raw := by
  obtain ⟨⟨_,h⟩,_⟩ := M.ambient.1
  have : (P k).Quasicategory := h.1
  have : (Based.Under t).Quasicategory := pathsQuasi _ _
  have hc := (MotSmashColimits.colimits M t ht).1
  exact separateOfZero hc hl p hp hs raw z hz sum prod br hd e
    (smashZero hc (fun g => (hl g).1) raw z hz tz sum prod l k' br hd e)

end GeoVolumeTwo.MotSmashRawCalculation

end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotSmashRawCalculation.Free
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border Binary
variable {C : SSet.{u+1}} {t x y : Vertex C}
set_option maxHeartbeats 400000
def pointEdge (a : Vertex (Based.Under t)) : Edge t (foot a) :=
  edgeOf (SSet.const (bar a)) (by rw [(barEnds a _).1,comp_const]) (barEnds a _).2

lemma pointEdge_encode (a : Vertex (Based.Under t)) :
    encode (pointEdge a) = SSet.const (bar a) := encodeOf _ _ _

lemma pointedEdge [C.Quasicategory] {a b : Vertex (Based.Under t)} (e : Edge (foot a) (foot b))
    (h : homMk (pointEdge a) ≫ homMk e = homMk (pointEdge b)) :
    ∃ u : Edge a b, u.map (Based.forget t) = e := by
  obtain ⟨q,s,r,l,k⟩ := squareOfEq (pointEdge a) e (.id t) (pointEdge b)
    (by rw [homMk_id,Category.id_comp,h])
  rw [pointEdge_encode] at s r
  have l' : q ≫ act (src C) = encode e ≫ act (SSet.const (X := C) t) := by
    rw [l,show encode (.id t) = ident t from read_inj (by rw [encode,read_name,readIdent]; rfl)]
    apply uncurry_injective
    rw [ident,uncurry_curry,act,uncurry_natural_right,comp_const]
  obtain ⟨v,hv,kv⟩ := bundle (g := 𝟙 C) (encode e) q l' (by rw [k]; rfl)
  have p : v ≫ src _ = SSet.const a := by
    apply over_ext
    · erw [src,← ev,hv,encode_src,const_comp]; rfl
    · erw [src,← ev,kv,s,const_comp]; rfl
  have z : v ≫ tgt _ = SSet.const b := by
    apply over_ext
    · erw [tgt,← ev,hv,encode_tgt,const_comp]; rfl
    · erw [tgt,← ev,kv,r,const_comp]; rfl
  refine ⟨edgeOf v p z,?_⟩
  apply Edge.ext
  change (Based.forget t).app _ (readSimplex v) = _
  erw [← readAct,hv,encode,read_name]; rfl

lemma mkPoint {x : Vertex C} (e : Edge t x) :
    ∃ u : Vertex (Based.Under t), foot u = x ∧ (pointEdge u).edge = e.edge := by
  let a : Edge ((SSet.const (X := C) t).app _ x) x :=
    ⟨e.edge,e.src_eq.trans (constVertex _ _).symm,e.tgt_eq⟩
  let u := pathVertex (f := SSet.const t) (g := 𝟙 C) x a
  refine ⟨u,rfl,?_⟩
  change readSimplex (SSet.const ((encode a).app _ PUnit.unit)) = _
  rw [ptConst,encode,read_name]; rfl


abbrev U (a : Vertex (Based.Under t)) : Vertex C := (Based.forget t).app _ a
abbrev ptMap (a : Vertex (Based.Under t)) : mk t ⟶ mk (U a) := homMk (pointEdge a)
abbrev underlying {a b : Vertex (Based.Under t)} (p : mk a ⟶ mk b) :
    mk (U a) ⟶ mk (U b) := send (Based.forget t) p

variable [C.Quasicategory] {a b : Vertex (Based.Under t)}

lemma pointed (p : mk a ⟶ mk b) : ptMap a ≫ underlying p = ptMap b := by
  have : (Based.Under t).Quasicategory := pathsQuasi _ _
  obtain ⟨e,rfl⟩ := representative p
  let h := encode e ≫ act (sectionMap t)
  have l : h ≫ act (src C) = encode (Edge.id t) := by
    unfold h
    rw [(arrSides _).1,show encode (.id t) = ident t from read_inj (by rw [encode,read_name,readIdent]; rfl)]
    apply uncurry_injective
    rw [ident,uncurry_curry,act,uncurry_natural_right,comp_const]
  have r : h ≫ act (tgt C) = encode (e.map (Based.forget t)) := by
    unfold h
    rw [(arrSides _).2,← encode_act]; rfl
  have k := squared (pointEdge a) _ _ (pointEdge b) h
    (by erw [src,ev,encode_src,const_comp,pointEdge_encode]; rfl)
    (by erw [tgt,ev,encode_tgt,const_comp,pointEdge_encode]; rfl) l r
  rw [homMk_id,Category.id_comp] at k
  exact k

lemma liftPointed (f : mk (U a) ⟶ mk (U b)) (h : ptMap a ≫ f = ptMap b) :
    ∃ p : mk a ⟶ mk b, underlying p = f := by
  obtain ⟨e,he⟩ := representative f
  obtain ⟨d,hd⟩ := pointedEdge (a := a) (b := b) e (by erw [he]; exact h)
  exact ⟨homMk d,by unfold underlying; erw [send_hom,hd]; exact he⟩

lemma reflectIso (p : mk a ⟶ mk b) (h : IsIso (underlying p)) : IsIso p := by
  have : (Based.Under t).Quasicategory := pathsQuasi _ _
  obtain ⟨e,he⟩ := representative p
  rw [← he] at h ⊢
  exact (good_iff e).mp (pathsGood _ ((good_iff (e.map (Based.forget t))).mpr h))

def FreeAt {C : SSet.{u+1}} {t x : Vertex C} {a : Vertex (Based.Under t)}
    (η : mk x ⟶ mk (U a)) : Prop :=
  ∀ (b : Vertex (Based.Under t)) (l : mk x ⟶ mk (U b)), ∃! p : mk a ⟶ mk b, η ≫ underlying p = l

lemma freeSum {η : mk x ⟶ mk (U a)} (h : FreeAt (a := a) η) : SumLegs (ptMap a) η := by
  intro y i j
  have aux (b : Vertex (Based.Under t)) (k : mk x ⟶ mk (U b)) :
      ∃! u : mk (U a) ⟶ mk (U b), ptMap a ≫ u = ptMap b ∧ η ≫ u = k := by
    obtain ⟨p,r,q⟩ := h b k
    refine ⟨underlying p,⟨pointed p,r⟩,?_⟩
    rintro f ⟨l,m⟩
    obtain ⟨g,rfl⟩ := liftPointed f l
    rw [q g m]
  obtain ⟨e,he⟩ := representative i
  obtain ⟨b,hb,k⟩ := mkPoint (x := y) e
  change U b = y at hb
  subst y
  have z : ptMap b = i := (congrArg homMk (Edge.ext k)).trans he
  rw [← z]
  exact aux b j

lemma freeOfInitial {g : Vertex (paths (SSet.const x) (Based.forget t))}
    (h : Initial g) (η : Edge x (U (foot g))) (e : η.edge = (Binary.component g).edge) :
    FreeAt (a := foot g) (homMk η) := by
  have : (Based.Under t).Quasicategory := pathsQuasi _ _
  intro b l
  obtain ⟨v,hv⟩ := representative l
  let y : pt ⟶ C := SSet.const x
  let w : Edge ((fixed (Based.Under t) y).app _ b) (U b) :=
    ⟨v.edge,v.src_eq.trans (constVertex x b).symm,v.tgt_eq⟩
  let d := pathVertex (f := SSet.const x) (g := Based.forget t) b w
  apply uniqueOf (uniqueFactor g d (h d))
  intro p
  have k : send (SSet.const x) p = 𝟙 (mk ((SSet.const (X := Based.Under t) x).app _ (foot g))) := by
    exact fixed_map (v := y) p
  unfold send at k
  erw [k,Category.id_comp]
  have R : homMk (Binary.component g) ≫ underlying p = homMk (Binary.component d) ↔
      homMk η ≫ underlying p = l := by
    have aux {x y z x' : Vertex C} (i : Edge x y) (j : Edge x' y)
        (u : Edge x z) (v : Edge x' z) (f : mk y ⟶ mk z)
        (e : j.edge = i.edge) (k : u.edge = v.edge) :
        homMk i ≫ f = homMk u ↔ homMk j ≫ f = homMk v := by
      have a := i.src_eq.symm.trans ((congrArg (C.δ 1) e.symm).trans j.src_eq)
      subst x'
      rw [Edge.ext e,Edge.ext k]
    erw [← hv]
    exact aux (Binary.component g) η (Binary.component d) v _ e
      (by unfold d; erw [componentPath]; rfl)
  exact R

lemma freeUnit {G : C ⟶ Based.Under t} (adj : Adj G (Based.forget t)) (x : Vertex C) :
    ∃ η : mk x ⟶ mk (U (G.app _ x)), FreeAt (a := G.app _ x) η := by
  obtain ⟨_,_,_,h⟩ := adj
  obtain ⟨v,l,_,hv⟩ := h x
  change foot v = G.app _ x at l
  rw [← l]
  let e : Edge x (U (foot v)) := edgeOf (SSet.const (bar v))
    (by rw [(barEnds v _).1,comp_const]) (by rw [(barEnds v _).2,const_comp])
  exact ⟨homMk e,freeOfInitial hv e rfl⟩

lemma unitSum {G : C ⟶ Based.Under t} (adj : Adj G (Based.forget t)) (x : Vertex C) :
    ∃ η : mk x ⟶ mk (U (G.app _ x)), SumLegs (ptMap (G.app _ x)) η := by
  obtain ⟨η,h⟩ := freeUnit adj x
  exact ⟨η,freeSum h⟩

lemma freeOfSum {G : C ⟶ Based.Under t} (adj : Adj G (Based.forget t))
    {η : mk x ⟶ mk (U a)} (h : SumLegs (ptMap a) η) : FreeAt (a := a) η := by
  have : (Based.Under t).Quasicategory := pathsQuasi _ _
  obtain ⟨μ,u⟩ := freeUnit adj x
  obtain ⟨p,k,_⟩ := u a η
  obtain ⟨e,l,r⟩ := sumIso (freeSum u) h
  have j : underlying p = e.hom := (freeSum u).ext ((pointed p).trans l.symm) (k.trans r.symm)
  have hp : IsIso p := reflectIso p (by rw [j]; exact ⟨e.inv,e.hom_inv_id,e.inv_hom_id⟩)
  intro b f
  obtain ⟨q,m,n⟩ := u b f
  have law (v : mk a ⟶ mk b) : μ ≫ underlying (p ≫ v) = η ≫ underlying v := by
    rw [show underlying (p ≫ v) = underlying p ≫ underlying v from send_comp _ _ _,
      ← Category.assoc,k]
  refine ⟨inv p ≫ q,?_,?_⟩
  · change η ≫ underlying (inv p ≫ q) = f
    rw [← law,IsIso.hom_inv_id_assoc,m]
  · intro v hv
    rw [← law] at hv
    rw [← n _ hv,IsIso.inv_hom_id_assoc]

variable {z v w : Vertex C}
lemma binarySum (hc : HasSmallColimits.{u+1,u} C) (x y : Vertex C) :
    ∃ (w : Vertex C) (l : mk x ⟶ mk w) (r : mk y ⟶ mk w), SumLegs l r := by
  obtain ⟨p,rfl,rfl⟩ := Binary.pairDiagram x y
  obtain ⟨c,h⟩ := hc _ (by infer_instance) p
  exact ⟨_,_,_,sumOfColimit c h⟩

def Four {C : SSet.{u+1}} {t x y z v : Vertex C}
    (o : mk t ⟶ mk v) (i : mk x ⟶ mk v) (j : mk y ⟶ mk v) (k : mk z ⟶ mk v) :=
  ∀ (b : Vertex C) (a : mk t ⟶ mk b) (d : mk x ⟶ mk b) (e : mk y ⟶ mk b) (f : mk z ⟶ mk b),
    ∃! u : mk v ⟶ mk b, o ≫ u = a ∧ i ≫ u = d ∧ j ≫ u = e ∧ k ≫ u = f

omit [C.Quasicategory] in
lemma fourOfPairs {l : mk t ⟶ mk w} {r : mk x ⟶ mk w}
    {b : Vertex C} {i : mk y ⟶ mk b} {j : mk z ⟶ mk b}
    {m : mk w ⟶ mk v} {n : mk b ⟶ mk v}
    (h : SumLegs l r) (k : SumLegs i j) (u : SumLegs m n) :
    Four (l ≫ m) (r ≫ m) (i ≫ n) (j ≫ n) := by
  intro a f g p q
  obtain ⟨d,⟨dl,dr⟩,_⟩ := h a f g
  obtain ⟨e,⟨el,er⟩,_⟩ := k a p q
  obtain ⟨w,⟨wm,wn⟩,_⟩ := u a d e
  refine ⟨w,by simp only [Category.assoc,wm,wn,dl,dr,el,er,and_self],?_⟩
  rintro b ⟨s,t,v,z⟩
  simp only [Category.assoc] at s t v z
  rw [← dl] at s
  exact u.ext (by rw [wm]; exact h.ext s (t.trans dr.symm))
    (by rw [wn]; exact k.ext (v.trans el.symm) (z.trans er.symm))

omit [C.Quasicategory] in
lemma splitFour {o : mk t ⟶ mk v} {i : mk x ⟶ mk v} {j : mk y ⟶ mk v} {k : mk z ⟶ mk v}
    {l : mk x ⟶ mk w} {r : mk y ⟶ mk w}
    {b : Vertex C} {m : mk w ⟶ mk b} {n : mk z ⟶ mk b}
    (h : Four o i j k) (u : SumLegs l r) (s : SumLegs m n) :
    ∃ e : mk b ⟶ mk v, (l ≫ m) ≫ e = i ∧ (r ≫ m) ≫ e = j ∧ n ≫ e = k ∧ SumLegs o e := by
  obtain ⟨d,⟨a,c⟩,_⟩ := u v i j
  obtain ⟨e,⟨p,q⟩,_⟩ := s v d k
  have hi : (l ≫ m) ≫ e = i := by rw [Category.assoc,p,a]
  have hj : (r ≫ m) ≫ e = j := by rw [Category.assoc,p,c]
  refine ⟨e,hi,hj,q,?_⟩
  intro B f g
  apply uniqueOf (h B f ((l ≫ m) ≫ g) ((r ≫ m) ≫ g) (n ≫ g))
  intro z
  rw [← hi,← hj,← q]
  simp only [Category.assoc]
  exact and_congr_right fun _ => ⟨fun ⟨a,b,c⟩ => s.ext (u.ext a b) c,
    fun h => by rw [h]; exact ⟨rfl,rfl,rfl⟩⟩

variable {m d e : Vertex (Based.Under t)}

omit [C.Quasicategory] in
lemma FreeAt.ext {η : mk x ⟶ mk (U a)} (h : FreeAt (a := a) η)
    {p q : mk a ⟶ mk b} (k : η ≫ underlying p = η ≫ underlying q) : p = q :=
  (h b _).unique k rfl

lemma pointedSplit {G : C ⟶ Based.Under t} (adj : Adj G (Based.forget t))
    (hc : HasSmallColimits.{u+1,u} C)
    {η : mk x ⟶ mk (U a)} {μ : mk y ⟶ mk (U b)} {ν : mk z ⟶ mk (U d)}
    (ha : FreeAt (a := a) η) (hb : FreeAt (a := b) μ) (hd : FreeAt (a := d) ν)
    {i : mk a ⟶ mk m} {j : mk b ⟶ mk m} (hs : SumLegs i j)
    (p : mk m ⟶ mk e) (q : mk d ⟶ mk e)
    (h : Four (ptMap e) (η ≫ underlying (i ≫ p)) (μ ≫ underlying (j ≫ p)) (ν ≫ underlying q)) :
    SumLegs p q := by
  obtain ⟨w,l,r,u⟩ := binarySum hc x y
  obtain ⟨v,L,R,s⟩ := binarySum hc w z
  obtain ⟨α,a₁,a₂,a₃,H⟩ := splitFour h u s
  have F := freeOfSum adj H
  have law {B : Vertex (Based.Under t)} (g : mk e ⟶ mk B) :
      (l ≫ L) ≫ α ≫ underlying g = η ≫ underlying (i ≫ p ≫ g) ∧
      (r ≫ L) ≫ α ≫ underlying g = μ ≫ underlying (j ≫ p ≫ g) ∧
      R ≫ α ≫ underlying g = ν ≫ underlying (q ≫ g) := by
    rw [← Category.assoc (l ≫ L),← Category.assoc (r ≫ L),← Category.assoc R,a₁,a₂,a₃]
    simp only [underlying,send_comp,Category.assoc,and_self]
  intro B b₁ b₂
  obtain ⟨β,⟨lβ,rβ⟩,_⟩ := u (U B) (η ≫ underlying (i ≫ b₁)) (μ ≫ underlying (j ≫ b₁))
  obtain ⟨γ,⟨Lγ,Rγ⟩,_⟩ := s (U B) β (ν ≫ underlying b₂)
  obtain ⟨g,Gg,_⟩ := F B γ
  have key (k : mk e ⟶ mk B) : p ≫ k = b₁ ∧ q ≫ k = b₂ ↔ α ≫ underlying k = γ := by
    obtain ⟨h₁,h₂,h₃⟩ := law k
    rw [Category.assoc] at h₁ h₂
    constructor
    · rintro ⟨hp,hq⟩
      rw [hp] at h₁ h₂
      rw [hq] at h₃
      apply s.ext _ (h₃.trans Rγ.symm)
      rw [Lγ]
      exact u.ext (h₁.trans lβ.symm) (h₂.trans rβ.symm)
    · intro hk
      rw [hk,Lγ,lβ] at h₁
      rw [hk,Lγ,rβ] at h₂
      rw [hk,Rγ] at h₃
      exact ⟨hs.ext (ha.ext h₁.symm) (hb.ext h₂.symm),hd.ext h₃.symm⟩
  exact ⟨g,(key g).mpr Gg,fun k hk => F.ext (((key k).mp hk).trans Gg.symm)⟩

end GeoVolumeTwo.MotSmashRawCalculation.Free
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotSmashRawCalculation.Free
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border Binary
variable {C : SSet.{u+1}} {t x y : Vertex C}
set_option maxHeartbeats 400000
variable {A : SSet.{u+1}} {p q : A ⟶ C}

def onEdge (h : A ⟶ Arr C) (l : h ≫ src _ = p) (r : h ≫ tgt _ = q) (x : Vertex A) :
    Edge (p.app _ x) (q.app _ x) :=
  Binary.component ((pack (𝟙 A) h (by rw [l,Category.id_comp]) (by rw [r,Category.id_comp])
      (f := p) (g := q)).app _ x)

lemma naturality [A.Quasicategory] [C.Quasicategory]
    (h : A ⟶ Arr C) (l : h ≫ src _ = p) (r : h ≫ tgt _ = q)
    {x y : Vertex A} (e : mk x ⟶ mk y) :
    homMk (onEdge h l r x) ≫ send q e = send p e ≫ homMk (onEdge h l r y) := by
  obtain ⟨i,rfl⟩ := representative e
  exact commute (i.map (pack (𝟙 A) h (by rw [l,Category.id_comp]) (by rw [r,Category.id_comp])
      (f := p) (g := q)))

def NatLeg (p q : A ⟶ C) (r : ∀ x : Vertex A, mk (p.app _ x) ⟶ mk (q.app _ x)) :=
  ∀ {x y : Vertex A} (e : mk x ⟶ mk y), r x ≫ send q e = send p e ≫ r y

lemma onPost {B : SSet.{u+1}} (h : A ⟶ Arr C) (l : h ≫ src _ = p) (r : h ≫ tgt _ = q)
    (F : C ⟶ B) {p' q' : A ⟶ B} (L : p ≫ F = p') (R : q ≫ F = q') :
    ∃ a : A ⟶ Arr B, ∃ (s : a ≫ src _ = p') (t : a ≫ tgt _ = q'),
      ∀ x, (onEdge a s t x).edge = F.app _ (onEdge h l r x).edge := by
  refine ⟨h ≫ act F,by rw [src,ev,show h ≫ evalAt _ 1 0 = _ from l,L],
    by rw [tgt,ev,show h ≫ evalAt _ 1 1 = _ from r,R],fun x => ?_⟩
  change readSimplex (SSet.const ((h ≫ act F).app _ x)) =
    F.app _ (readSimplex (SSet.const (h.app _ x)))
  rw [← readAct,const_comp]; rfl

lemma productLegsAt [C.Quasicategory] {f : bd ⟶ C} {c : Vertex (cones f)}
    (hc : IsLimit f c) {x y v : Vertex C}
    (a : Edge v x) (b : Edge v y)
    (l : a.edge = (proj C 0).app _ (Binary.component c).edge)
    (r : b.edge = (proj C 1).app _ (Binary.component c).edge) :
    ProductLegs (homMk a) (homMk b) := by
  change a.edge = (outEdge c 0).edge at l
  change b.edge = (outEdge c 1).edge at r
  have hv := a.src_eq.symm.trans ((congrArg (C.δ 1) l).trans (outEdge c 0).src_eq)
  have hx := a.tgt_eq.symm.trans ((congrArg (C.δ 0) l).trans (outEdge c 0).tgt_eq)
  have hy := b.tgt_eq.symm.trans ((congrArg (C.δ 0) r).trans (outEdge c 1).tgt_eq)
  subst v x y
  rw [Edge.ext l,Edge.ext r]
  exact productOfLimit _ hc

lemma familyLegs [A.Quasicategory] [C.Quasicategory] {F : A ⟶ C}
    (h : Products.ProductFamily p q F) :
    ∃ (l : ∀ x : Vertex A, mk (F.app _ x) ⟶ mk (p.app _ x))
      (r : ∀ x : Vertex A, mk (F.app _ x) ⟶ mk (q.app _ x)),
      NatLeg F p l ∧ NatLeg F q r ∧ ∀ x, ProductLegs (l x) (r x) := by
  obtain ⟨e,L,R,h⟩ := h
  have s (i : Fin 2) : (F ≫ diagonal bd C) ≫ proj C i = F := by
    rw [Category.assoc,diag_proj,Category.comp_id]
  obtain ⟨a,l,r,u⟩ := onPost e L R _ (s 0) (pair_left p q)
  obtain ⟨b,m,n,v⟩ := onPost e L R _ (s 1) (pair_right p q)
  refine ⟨fun x => homMk (onEdge a l r x),fun x => homMk (onEdge b m n x),
    fun k => naturality a l r k,fun k => naturality b m n k,?_⟩
  intro x
  obtain ⟨f,c,_,w,hc⟩ := h x
  have k : (Binary.component c).edge = (onEdge e L R x).edge := by
    change readSimplex (SSet.const c.val.2) = readSimplex (SSet.const (e.app _ x))
    rw [w]
  apply productLegsAt hc <;> rw [k]
  · exact u _
  · exact v _

variable [C.Quasicategory]
lemma mapSumLegs {D : SSet.{u+1}} [D.Quasicategory] (hc : HasSmallColimits.{u+1,u} C) {F : C ⟶ D} (h : Relations.Preserves.{u+1,u} F)
    {w : Vertex C} {i : mk x ⟶ mk w} {j : mk y ⟶ mk w} (s : SumLegs i j) :
    SumLegs (send F i) (send F j) := by
  obtain ⟨p,rfl,rfl⟩ := Binary.pairDiagram x y
  obtain ⟨c,k⟩ := hc _ (by infer_instance) p
  obtain ⟨e,l,r⟩ := sumIso (sumOfColimit c k) s
  have v := sum_change (mapSum F c ((imageCocone_iff _ _ _).mp (h _ (by infer_instance) _ _ k))) (sendIso F e)
  change SumLegs (_ ≫ send F e.hom) (_ ≫ send F e.hom) at v
  erw [← send_comp,← send_comp,l,r] at v
  exact v

lemma timesLegs {F : C ⟶ C} (z : Vertex C)
    (h : Products.ProductFamily (SSet.const z) (𝟙 _) F) :
    ∃ (l : ∀ x : Vertex C, mk (F.app _ x) ⟶ mk z)
      (r : ∀ x : Vertex C, mk (F.app _ x) ⟶ mk x),
      (∀ x, ProductLegs (l x) (r x)) ∧
      ∀ (x y : Vertex C) (e : mk x ⟶ mk y),
      send F e ≫ l y = l x ∧ send F e ≫ r y = r x ≫ e := by
  obtain ⟨l,r,u,v,k⟩ := familyLegs h
  let Z := (SSet.const (X := C) z).app (op ⦋0⦌) z
  suffices ∃ (l : ∀ x : Vertex C, mk (F.app _ x) ⟶ mk Z)
      (r : ∀ x : Vertex C, mk (F.app _ x) ⟶ mk x),
      (∀ x, ProductLegs (l x) (r x)) ∧
      ∀ (x y : Vertex C) (e : mk x ⟶ mk y),
      send F e ≫ l y = l x ∧ send F e ≫ r y = r x ≫ e by
    rwa [show Z = z from constVertex _ _] at this
  refine ⟨l,r,k,?_⟩
  intro x y e
  have a := u e
  have b := v e
  have w : send (SSet.const z) e = 𝟙 (mk Z) :=
    fixed_map (v := SSet.const z) e
  erw [w,Category.comp_id] at a
  erw [send_id] at b
  exact ⟨a.symm,b.symm⟩

omit [C.Quasicategory] in
lemma sumPreIso {x' y' w : Vertex C} {i : mk x ⟶ mk w} {j : mk y ⟶ mk w}
    (s : SumLegs i j) (a : mk x' ≅ mk x) (b : mk y' ≅ mk y) :
    SumLegs (a.hom ≫ i) (b.hom ≫ j) := by
  intro z f g
  apply uniqueOf (s z (a.inv ≫ f) (b.inv ≫ g))
  intro u
  simp only [Category.assoc, Iso.eq_inv_comp]

lemma dist {F : C ⟶ C} (hc : HasSmallColimits.{u+1,u} C)
    (hf : Relations.Preserves.{u+1,u} F) {z : Vertex C}
    (h : Products.ProductFamily (SSet.const z) (𝟙 _) F)
    {w a b v : Vertex C} {i : mk x ⟶ mk w} {j : mk y ⟶ mk w} (s : SumLegs i j)
    {l : mk a ⟶ mk z} {r : mk a ⟶ mk x} (u : ProductLegs l r)
    {m : mk b ⟶ mk z} {n : mk b ⟶ mk y} (k : ProductLegs m n)
    {p : mk v ⟶ mk z} {q : mk v ⟶ mk w} (o : ProductLegs p q)
    {α : mk a ⟶ mk v} {β : mk b ⟶ mk v}
    (ap : α ≫ p = l) (aq : α ≫ q = r ≫ i) (bp : β ≫ p = m) (bq : β ≫ q = n ≫ j) :
    SumLegs α β := by
  obtain ⟨L,R,hp,hn⟩ := timesLegs z h
  obtain ⟨e,e₁,e₂⟩ := productIso u (hp x)
  obtain ⟨d,d₁,d₂⟩ := productIso k (hp y)
  obtain ⟨g,g₁,g₂⟩ := productIso (hp w) o
  have t := sum_change (sumPreIso (mapSumLegs hc hf s) e d) g
  have A : (e.hom ≫ send F i) ≫ g.hom = α := by
    apply o.ext
    · rw [Category.assoc,Category.assoc,g₁,(hn _ _ i).1,e₁,ap]
    · rw [Category.assoc,Category.assoc,g₂,(hn _ _ i).2,← Category.assoc,e₂,aq]
  have B : (d.hom ≫ send F j) ≫ g.hom = β := by
    apply o.ext
    · rw [Category.assoc,Category.assoc,g₁,(hn _ _ j).1,d₁,bp]
    · rw [Category.assoc,Category.assoc,g₂,(hn _ _ j).2,← Category.assoc,d₂,bq]
  rwa [A,B] at t

omit [C.Quasicategory] in
lemma swapProd {z : Vertex C} {l : mk z ⟶ mk x} {r : mk z ⟶ mk y}
    (h : ProductLegs l r) : ProductLegs r l := by
  intro b i j
  exact uniqueOf (h b j i) (fun _ => and_comm)

lemma terminalProd (ht : Terminal t) (f : mk x ⟶ mk t) : ProductLegs (𝟙 (mk x)) f := by
  intro b i j
  exact ⟨i,⟨Category.comp_id _,onlyHom (ht _) _ _⟩,fun k l => (Category.comp_id k).symm.trans l.1⟩

lemma productAt {p : C ⊗ C ⟶ C} (hp : Adj (Products.dup _) p) (x y : Vertex C) :
    ∃ (l : mk (p.app _ (x,y)) ⟶ mk x) (r : mk (p.app _ (x,y)) ⟶ mk y), ProductLegs l r := by
  have h := Products.productWith p hp (𝟙 _) (Category.comp_id _) (fst C C) (snd C C)
    (𝟙 _) (by rw [Category.comp_id]; exact lift_fst_snd.symm)
  have : (C ⊗ C).Quasicategory := productQuasi
  obtain ⟨l,r,_,_,k⟩ := familyLegs h
  exact ⟨_,_,k (x,y)⟩

omit [C.Quasicategory] in
lemma oneHom {a b : Vertex C} (h : Contractible (mappingSpace a b)) : Nonempty (mk a ⟶ mk b) := by
  obtain ⟨d,_⟩ := obtainArrow h
  exact ⟨homMk (edgeOf _ (MappingUniversal.mem d).1 (MappingUniversal.mem d).2)⟩

lemma grid (hc : HasSmallColimits.{u+1,u} C) (ht : Terminal t)
    {p : C ⊗ C ⟶ C} (hp : Adj (Products.dup _) p) (hs : Separate p)
    {a b z v : Vertex C} {o : mk t ⟶ mk a} {i : mk x ⟶ mk a} {d : mk t ⟶ mk b} {j : mk y ⟶ mk b}
    (ha : SumLegs o i) (hb : SumLegs d j)
    {l : mk z ⟶ mk x} {r : mk z ⟶ mk y} (hz : ProductLegs l r)
    {m : mk v ⟶ mk a} {n : mk v ⟶ mk b} (hv : ProductLegs m n)
    {O : mk t ⟶ mk v} {I : mk x ⟶ mk v} {J : mk y ⟶ mk v} {K : mk z ⟶ mk v}
    (O₁ : O ≫ m = o) (O₂ : O ≫ n = d)
    (I₁ : I ≫ m = i) (I₂ : ∃ f : mk x ⟶ mk t, I ≫ n = f ≫ d)
    (J₁ : ∃ f : mk y ⟶ mk t, J ≫ m = f ≫ o) (J₂ : J ≫ n = j)
    (K₁ : K ≫ m = l ≫ i) (K₂ : K ≫ n = r ≫ j) : Four O I J K := by
  have pf (X : Vertex C) := Products.productWith p hp (𝟙 _) (Category.comp_id _)
    (SSet.const X) (𝟙 C) _ (Category.comp_id _)
  obtain ⟨L,R,H⟩ := productAt hp y a
  obtain ⟨f,ef⟩ := I₂
  obtain ⟨g,eg⟩ := J₁
  obtain ⟨u,⟨ul,ur⟩,_⟩ := H y (𝟙 _) (g ≫ o)
  obtain ⟨v',⟨vl,vr⟩,_⟩ := H z r (l ≫ i)
  have h := dist hc (hs y).1 (pf y) ha (terminalProd ht g) (swapProd hz) H ul ur vl vr
  obtain ⟨w⟩ := oneHom (ht a)
  obtain ⟨α,⟨am,an⟩,_⟩ := hv a (𝟙 _) (w ≫ d)
  obtain ⟨β,⟨bm,bn⟩,_⟩ := hv _ R (L ≫ j)
  have k := dist hc (hs a).1 (pf a) hb (terminalProd ht w) (swapProd H) hv am an bm bn
  have A : o ≫ α = O := hv.ext (by rw [Category.assoc,am,Category.comp_id,O₁])
    (by rw [Category.assoc,an,← Category.assoc,onlyHom (ht t) (o ≫ w) (𝟙 _),Category.id_comp,O₂])
  have B : i ≫ α = I := hv.ext (by rw [Category.assoc,am,Category.comp_id,I₁])
    (by rw [Category.assoc,an,← Category.assoc,onlyHom (ht x) (i ≫ w) f,ef])
  have D : u ≫ β = J := hv.ext (by rw [Category.assoc,bm,ur,eg])
    (by rw [Category.assoc,bn,← Category.assoc,ul,Category.id_comp,J₂])
  have E : v' ≫ β = K := hv.ext (by rw [Category.assoc,bm,vr,K₁])
    (by rw [Category.assoc,bn,← Category.assoc,vl,K₂])
  rw [← A,← B,← D,← E]
  exact fourOfPairs ha h k

end GeoVolumeTwo.MotSmashRawCalculation.Free
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotSmashRawCalculation.Free
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border Binary MotSmashColimits Square
open Mot.MappingCore
variable {C T V : SSet.{u+1}} {w v z : Vertex C}
set_option maxHeartbeats 300000
variable [C.Quasicategory]

lemma liftLeg (b : Edge w z) (i : V ⟶ T) [Mono i]
    (y : T ⟶ C) (s : V ⟶ Arr (Arr C))
    (l : s ≫ act (src C) = i ≫ repeatEdge b T) (r : s ≫ act (tgt C) = i ≫ still y)
    (x : T ⟶ Arr C) (xs : x ≫ src C = SSet.const z) (xt : x ≫ tgt C = y)
    (k : i ≫ x = s ≫ tgt _) :
    ∃ d : T ⟶ Arr (Arr C), d ≫ act (src C) = repeatEdge b T ∧
      d ≫ act (tgt C) = still y ∧ i ≫ d = s ∧ d ≫ tgt _ = x := by
  obtain ⟨p,p₂,p₀,ip⟩ := liftSpine i (repeatEdge b T) x (tri s 1)
    (by rw [repeatEnd,xs]) ((left s).trans l) ((top s).trans k.symm)
  obtain ⟨q,q₀,q₁,iq⟩ := liftRight i (still y) (p ≫ edgeRestriction C 1) (tri s 0)
    (by rw [(faceEnds p).2.1,p₀,xt,tgt,stillEnd]) (flatGood y)
    ((right s).trans r) (by rw [← Category.assoc,ip,seam])
  obtain ⟨d,u,v⟩ := Square.glue q p q₁
  exact ⟨d,by rw [← left,v,p₂],by rw [← right,u,q₀],
    Square.ext (by rw [triPre,u,iq]) (by rw [triPre,v,ip]),by rw [← top,v,p₀]⟩

omit [C.Quasicategory] in
lemma legExt {g : Motivic.Span ⟶ C} {a : Edge w v} {b : Edge w z}
    (br : Branches g a b) :
    ∃ F : CC g ⟶ Based.Under v, F ≫ Based.forget v = base _ _ ∧
      ∀ {T : SSet.{u+1}} (c : T ⟶ CC g), (c ≫ F) ≫ sectionMap v = cell ja c ≫ tgt _ := by
  let c := 𝟙 (CC g)
  let x := cell ja c ≫ tgt _
  have l : x ≫ src C = tip c ≫ SSet.const v := by
    unfold x; rw [src,← ev,cellLeft _ _ a br.first,comp_const]; exact repeatEnd a
  have r : x ≫ tgt C = tip c ≫ 𝟙 C := by
    unfold x; rw [tgt,← ev,cellRight,stillEnd,Category.comp_id]
  refine ⟨pack _ x l r,rfl,?_⟩
  intro T k
  change k ≫ cell ja (𝟙 _) ≫ tgt _ = _
  rw [← Category.assoc,← cellPre,Category.comp_id]

lemma otherSpan {g : Motivic.Span ⟶ C} {a : Edge w v} {b : Edge w z}
    (br : Branches g a b) (h : IsIso (homMk b))
    (c : Vertex (CC g)) (hc : IsColimit g c) : Nonempty (mk c.val.1 ≅ mk v) := by
  obtain ⟨F,u,r⟩ := legExt br
  have step : Initial (F.app _ c) := by
    refine (initialIff F ?_ c).mp hc
    intro V T i _ d Y e
    let y := Y ≫ Based.forget v
    have E : tip d = i ≫ y := by
      unfold y tip
      rw [← u,← Category.assoc,e,Category.assoc]
    obtain ⟨p,pl,pr,ip,pt⟩ := liftLeg a i y (cell ja d)
      (by rw [cellLeft _ _ a br.first,repeatEdge,repeatEdge,← Category.assoc,
        show i ≫ toUnit T = toUnit V from SemiCartesianMonoidalCategory.toUnit_unique _ _])
      (by rw [cellRight,E,stillPre]) (Y ≫ sectionMap v) (bounds Y).1 (bounds Y).2
      (by rw [← Category.assoc,← e,r])
    obtain ⟨q,ql,qr,iq,hq⟩ := liftEquiv b h i (p ≫ src _) (by
        rw [src,← ev,show p ≫ act (evalAt _ 1 0) = _ from pl]; exact repeatStart a)
      y (by rw [tgt,← ev,show p ≫ act (evalAt _ 1 1) = _ from pr,stillEnd]) (cell jb d)
      (by rw [← Category.assoc,ip,cellSeam])
      (by rw [cellLeft _ _ b br.second,repeatEdge,repeatEdge,← Category.assoc,
        show i ≫ toUnit T = toUnit V from SemiCartesianMonoidalCategory.toUnit_unique _ _])
      (by rw [cellRight,E,stillPre])
    obtain ⟨k,t,l,m⟩ := joinCells y p q hq.symm br pl pr ql qr
    refine ⟨k,coneExt (by change i ≫ tip k = _; rw [t,E]) ?_,over_ext ?_ ?_⟩
    · apply (horn₂₀.isPushout.map (tensorRight V)).hom_ext
      · apply curry_injective
        change cell ja (i ≫ k) = cell ja d
        rw [cellPre,l,ip]
      · apply curry_injective
        change cell jb (i ≫ k) = cell jb d
        rw [cellPre,m,iq]
    · change (k ≫ F) ≫ Based.forget v = _
      rw [Category.assoc,u]; exact t
    · change (k ≫ F) ≫ sectionMap v = _
      rw [r,l,pt]; rfl
  have : (Based.Under v).Quasicategory := pathsQuasi _ _
  obtain ⟨f⟩ := oneHom (step (origin v))
  obtain ⟨k⟩ := oneHom (originInitial v (F.app _ c))
  let i : mk (F.app _ c) ≅ mk (origin v) := ⟨f,k,onlyHom (step _) _ _,onlyHom (originInitial v _) _ _⟩
  have e := sendIso (Based.forget v) i
  have l : (Based.forget v).app _ (F.app _ c) = c.val.1 := ConcreteCategory.congr_hom (NatTrans.congr_app u _) c
  rw [l] at e
  exact ⟨e⟩

lemma isIsoAt {A : SSet.{u+1}} {x y : Vertex (Mapping A C)} (h : mk x ⟶ mk y)
    (p : ∀ j : Vertex A, IsIso (send (evaluate C j) h)) : IsIso h := by
  have := MotMappingCore.exponentials.2 A C
  obtain ⟨e,rfl⟩ := representative h
  apply (good_iff e).mp
  apply detect
  intro j
  exact (good_iff (e.map (evaluate C j))).mpr (p j)

lemma sumDetected {A : SSet.{u+1}} (hc : HasSmallColimits.{u+1,u} C)
    {x y z : Vertex (Mapping A C)} {i : mk x ⟶ mk z} {j : mk y ⟶ mk z}
    (h : ∀ k : Vertex A, SumLegs (send (evaluate C k) i) (send (evaluate C k) j)) :
    SumLegs i j := by
  have := MotMappingCore.exponentials.2 A C
  obtain ⟨g,rfl,rfl⟩ := Binary.pairDiagram x y
  obtain ⟨d,t,u⟩ := Family.jointOfFamily 0 g (hc _ (by infer_instance))
  have m := sumOfColimit d t
  obtain ⟨f,⟨l,r⟩,_⟩ := m z i j
  have hf : IsIso f := by
    apply isIsoAt
    intro k
    obtain ⟨c,p,q,w⟩ := u k
    have s := mapSum (evaluate C k) d ((imageCocone_iff _ _ _).mp ⟨c,⟨p,q⟩,w⟩)
    obtain ⟨e,a,b⟩ := sumIso s (h k)
    have H : send (evaluate C k) f = e.hom := s.ext
      (by erw [← send_comp,l,a]; rfl) (by erw [← send_comp,r,b]; rfl)
    rw [H]; exact ⟨e.inv,e.hom_inv_id,e.inv_hom_id⟩
  have s := sum_change m (asIso f)
  change SumLegs (_ ≫ f) (_ ≫ f) at s
  rwa [l,r] at s

omit [C.Quasicategory] in
lemma transform {A : SSet.{u+1}} {p q : A ⟶ C} (h : A ⟶ Arr C) (l : h ≫ src _ = p)
    (r : h ≫ tgt _ = q) :
    ∃ d : Edge (Named p) (Named q), ∀ x : Vertex A,
      (d.map (evaluate C x)).edge = readSimplex (SSet.const (h.app _ x)) := by
  have z (a : A ⟶ C) : flip A C 0 (Named a) = a ≫ diagonal Δ[0] C := by
    rw [flip_def,yonedaEquiv_symm_zero,constName,uncurry_natural_left,name,uncurry_curry]
    apply uncurry_injective
    rw [uncurry_curry,uncurry_natural_left,diagonal,uncurry_curry]; rfl
  let d : Edge (Named p) (Named q) := Edge.mk ((flip A C 1).symm h)
    (by apply (flip A C 0).injective; rw [flip_ends,z,← Category.assoc]; exact congrArg (· ≫ _) l)
    (by apply (flip A C 0).injective; rw [flip_ends,z,← Category.assoc]; exact congrArg (· ≫ _) r)
  exact ⟨d,fun x => eval_flip h x⟩

section Horn
omit [C.Quasicategory]
open Motivic
variable {A : SSet.{u+1}}
lemma glue {w p z : Vertex C} (a : SSet.Edge w p) (b : SSet.Edge w z) :
    ∃ f : Motivic.Span ⟶ C, SSet.yonedaEquiv (branch 2 (by decide) ≫ f) = a.edge ∧
      SSet.yonedaEquiv (branch 1 (by decide) ≫ f) = b.edge := by
  obtain ⟨f,h,k⟩ := SSet.horn₂₀.isPushout.exists_desc (SSet.yonedaEquiv.symm a.edge)
    (SSet.yonedaEquiv.symm b.edge) (by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm,a.src_eq,b.src_eq])
  exact ⟨f,SSet.yonedaEquiv.eq_symm_apply.mp h,
    SSet.yonedaEquiv.eq_symm_apply.mp k⟩

def arrowPoint {x y : Vertex C} (a : Edge x y) : Vertex (Arr C) :=
  (encode a).app _ PUnit.unit

lemma compareBranch [C.Quasicategory] {x y z w : Vertex C}
    (a : Edge x y) (b : Edge z w) (l : Edge x z) (r : Edge y w)
    (h : homMk a ≫ homMk r = homMk l ≫ homMk b) :
    ∃ e : Edge (arrowPoint l) (arrowPoint r), (src C).app _ e.edge = a.edge ∧
      (tgt C).app _ e.edge = b.edge := by
  obtain ⟨q,s,t,u,v⟩ := squareOfEq l b a r h.symm
  let e := edgeOf q (s.trans (ptConst _).symm) (t.trans (ptConst _).symm)
  refine ⟨e,?_,?_⟩
  · change (src C).app _ (readSimplex q) = _
    rw [← readAct,u,encode,read_name]
  · change (tgt C).app _ (readSimplex q) = _
    rw [← readAct,v,encode,read_name]

lemma mapBranches {p : Motivic.Span ⟶ C} {w x y : Vertex C} {a : Edge w x} {b : Edge w y}
    (h : Branches p a b) (L : C ⟶ A) : Branches (p ≫ L) (a.map L) (b.map L) :=
  ⟨by rw [← Category.assoc,SSet.yonedaEquiv_comp,h.first]; rfl,
   by rw [← Category.assoc,SSet.yonedaEquiv_comp,h.second]; rfl⟩

lemma branch_ext {p q : Motivic.Span ⟶ C} {w x y w' x' y' : Vertex C}
    {a : Edge w x} {b : Edge w y} {a' : Edge w' x'} {b' : Edge w' y'}
    (h : Branches p a b) (k : Branches q a' b') (u : a.edge = a'.edge)
    (v : b.edge = b'.edge) : p = q :=
  horn₂₀.isPushout.hom_ext (SSet.yonedaEquiv.injective (h.first.trans (u.trans k.first.symm)))
    (SSet.yonedaEquiv.injective (h.second.trans (v.trans k.second.symm)))


def j0 : Vertex Motivic.Span.{u} := Motivic.Span.δ 1 (SSet.yonedaEquiv ja)
def j1 : Vertex Motivic.Span.{u} := Motivic.Span.δ 0 (SSet.yonedaEquiv ja)
def j2 : Vertex Motivic.Span.{u} := Motivic.Span.δ 0 (SSet.yonedaEquiv jb)
end Horn

lemma spanMap {p q : Motivic.Span ⟶ C} {w x y w' x' y' : Vertex C}
    {a : Edge w x} {b : Edge w y} {a' : Edge w' x'} {b' : Edge w' y'}
    (h : Branches p a b) (k : Branches q a' b')
    (i : Edge w w') (j : Edge x x') (l : Edge y y')
    (u : homMk a ≫ homMk j = homMk i ≫ homMk a')
    (v : homMk b ≫ homMk l = homMk i ≫ homMk b') :
    ∃ e : Edge (Named p) (Named q),
      (e.map (evaluate C j0)).edge = i.edge ∧ (e.map (evaluate C j1)).edge = j.edge ∧
      (e.map (evaluate C j2)).edge = l.edge := by
  obtain ⟨r,r₀,r₁⟩ := compareBranch a a' i j u
  obtain ⟨s,s₀,s₁⟩ := compareBranch b b' i l v
  obtain ⟨t,ht,kt⟩ := glue r s
  have tB : Branches t r s := ⟨ht,kt⟩
  obtain ⟨e,he⟩ := transform t (branch_ext (mapBranches tB (src C)) h r₀ s₀)
    (branch_ext (mapBranches tB (tgt C)) k r₁ s₁)
  refine ⟨e,?_,?_,?_⟩
  · rw [he,j0,δ_naturality_apply,← SSet.yonedaEquiv_comp,ht,r.src_eq,arrowPoint,ptConst,encode,read_name]
  · rw [he,j1,δ_naturality_apply,← SSet.yonedaEquiv_comp,ht,r.tgt_eq,arrowPoint,ptConst,encode,read_name]
  · rw [he,j2,δ_naturality_apply,← SSet.yonedaEquiv_comp,kt,s.tgt_eq,arrowPoint,ptConst,encode,read_name]

omit [C.Quasicategory] in
lemma sumMatch {x y z x' y' z' : Vertex C} {a : Edge x z} {b : Edge y z}
    {a' : Edge x' z'} {b' : Edge y' z'}
    (h : SumLegs (homMk a) (homMk b)) (l : a'.edge = a.edge) (r : b'.edge = b.edge) :
    SumLegs (homMk a') (homMk b') := by
  have X := a'.src_eq.symm.trans ((congrArg (C.δ 1) l).trans a.src_eq)
  have Y := b'.src_eq.symm.trans ((congrArg (C.δ 1) r).trans b.src_eq)
  have Z := b'.tgt_eq.symm.trans ((congrArg (C.δ 0) r).trans b.tgt_eq)
  subst x' y' z'
  rw [Edge.ext l,Edge.ext r]; exact h

lemma plusZero (h : Initial z) (a : Edge z w) : SumLegs (homMk (Edge.id w)) (homMk a) := by
  intro y l r
  rw [homMk_id]
  exact ⟨l,⟨Category.id_comp _,onlyHom (h _) _ _⟩,fun f p => (Category.id_comp f).symm.trans p.1⟩

lemma spanSum (hc : HasSmallColimits.{u+1,u} C)
    {g : Motivic.Span ⟶ C} {a : Edge w v} {b : Edge w z} (h : Branches g a b)
    (hz : Initial z) {y : Vertex C} {k : mk y ⟶ mk v} (s : SumLegs (homMk a) k) :
    ∃ (p q : Motivic.Span ⟶ C) (i : Edge z y) (f : mk (Named p) ⟶ mk (Named g))
      (d : mk (Named q) ⟶ mk (Named g)), Branches p (Edge.id w) b ∧
      Branches q i (Edge.id z) ∧ SumLegs f d := by
  obtain ⟨i₀⟩ := oneHom (hz y)
  obtain ⟨i,_⟩ := representative i₀
  obtain ⟨l₀⟩ := oneHom (hz w)
  obtain ⟨l,_⟩ := representative l₀
  obtain ⟨e,he⟩ := representative k
  obtain ⟨p,p₀,p₁⟩ := glue (Edge.id w) b
  obtain ⟨q,q₀,q₁⟩ := glue i (Edge.id z)
  have hp : Branches p (Edge.id w) b := ⟨p₀,p₁⟩
  have hq : Branches q i (Edge.id z) := ⟨q₀,q₁⟩
  obtain ⟨f,f₀,f₁,f₂⟩ := spanMap hp h (Edge.id w) a (Edge.id z) rfl
    (by rw [homMk_id,homMk_id,Category.id_comp,Category.comp_id])
  obtain ⟨d,d₀,d₁,d₂⟩ := spanMap hq h l e (Edge.id z)
    (onlyHom (hz _) _ _) (onlyHom (hz _) _ _)
  refine ⟨p,q,i,homMk f,homMk d,hp,hq,sumDetected hc ?_⟩
  intro j
  rw [send_hom,send_hom]
  rcases vertices j with rfl|rfl|rfl
  · exact sumMatch (plusZero hz l) f₀ d₀
  · exact sumMatch (a := a) (b := e) (by erw [he]; exact s) f₁ d₁
  · exact sumMatch (plusZero hz (Edge.id z)) f₂ d₂

lemma mappingColimits (hc : HasSmallColimits.{u+1,u} C) (A : SSet.{u+1}) :
    HasSmallColimits.{u+1,u} (Mapping A C) := by
  intro J h g
  obtain ⟨d,t,_⟩ := Family.jointOfFamily 0 g (hc _ h)
  exact ⟨d,t⟩

lemma chooseColimits (hc : HasSmallColimits.{u+1,u} C) (J : SSet.{u+1}) (hJ : Small.{u} J.N) :
    ∃ L : Mapping J C ⟶ C, Relations.Preserves.{u+1,u} L ∧
      ∀ g : J ⟶ C, ∃ c : Vertex (CC g), IsColimit g c ∧ c.val.1 = L.app _ (Named g) := by
  have := MotMappingCore.exponentials.2 J C
  obtain ⟨s,p,q,h⟩ := colimitSections (hc J hJ)
  refine ⟨_,adjointPreserves h,?_⟩
  intro g
  have aux (a : Vertex (Family.Total 0 J C)) (ha : Initial (Frame.pin a))
      (e : SSet.const (X := C) (Frame.proj.app _ a) = fixedDiagram g) :
      ∃ c : Vertex (CC g), IsColimit g c ∧ c.val.1 = Frame.tip.app _ a := by
    change ∃ c : Vertex (paths (fixedDiagram g) (diagonal J C)), Initial c ∧ c.val.1 = _
    rw [← e]
    exact ⟨Frame.pin a,ha,rfl⟩
  exact aux _ (q (Named g)) (by
    erw [show Frame.proj.app _ (s.app _ (Named g)) = Named g from
      ConcreteCategory.congr_hom (NatTrans.congr_app p _) _,constName]; rfl)

lemma sumNeutral {x y z : Vertex C} {i : mk x ⟶ mk z} {j : mk y ⟶ mk z}
    (s : SumLegs i j) (h : Initial x) : Nonempty (mk z ≅ mk y) := by
  obtain ⟨l⟩ := oneHom (h y)
  obtain ⟨k,⟨_,v⟩,_⟩ := s y l (𝟙 _)
  have w : k ≫ j = 𝟙 _ := s.ext (onlyHom (h _) _ _)
    (by rw [← Category.assoc,v,Category.id_comp,Category.comp_id])
  exact ⟨⟨k,j,w,v⟩⟩

lemma idIso (x : Vertex C) : IsIso (homMk (Edge.id x)) := by rw [homMk_id]; infer_instance

lemma splitSum (hc : HasSmallColimits.{u+1,u} C) (ht : Small.{u} T.N)
    {p q g : T ⟶ C} {y : Vertex C}
    {f : mk (Named p) ⟶ mk (Named g)} {d : mk (Named q) ⟶ mk (Named g)}
    (u : SumLegs f d)
    (hp : ∀ P : Vertex (CC p), IsColimit p P → Initial P.val.1)
    (hq : ∀ Q : Vertex (CC q), IsColimit q Q → Nonempty (mk Q.val.1 ≅ mk y))
    (c : Vertex (CC g)) (ch : IsColimit g c) : Nonempty (mk c.val.1 ≅ mk y) := by
  have := MotMappingCore.exponentials.2 T C
  obtain ⟨L,pr,t⟩ := chooseColimits hc T ht
  obtain ⟨P,hP,l⟩ := t p
  obtain ⟨Q,hQ,r⟩ := t q
  obtain ⟨G,hG,m⟩ := t g
  have h₀ := hp P hP
  obtain ⟨e⟩ := hq Q hQ
  obtain ⟨j⟩ := colimitIso ch hG
  rw [l] at h₀
  rw [r] at e
  rw [m] at j
  have a := mapSumLegs (mappingColimits hc T) pr u
  obtain ⟨b⟩ := sumNeutral a h₀
  exact ⟨j ≪≫ b ≪≫ e⟩

lemma splitQuotient (hc : HasSmallColimits.{u+1,u} C)
    {g : Motivic.Span ⟶ C} {a : Edge w v} {b : Edge w z} (h : Branches g a b)
    (hz : Initial z) {y : Vertex C} {k : mk y ⟶ mk v} (s : SumLegs (homMk a) k)
    (c : Vertex (CC g)) (ch : IsColimit g c) : Nonempty (mk c.val.1 ≅ mk y) := by
  have := MotMappingCore.exponentials.2 Motivic.Span.{u} C
  obtain ⟨p,q,i,f,d,hp,hq,u⟩ := spanSum hc h hz s
  exact splitSum hc (by infer_instance) u (zeroSpan hp (idIso _) hz) (otherSpan hq (idIso _)) c ch

end GeoVolumeTwo.MotSmashRawCalculation.Free
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotSmashRawCalculation.Free
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border Binary MotSmashColimits Mot.MappingCore
variable {A B C D J K : SSet.{u+1}}
set_option maxHeartbeats 300000
lemma evaluate_post (p : A ⟶ B) (x : Vertex K) :
    (ihom K).map p ≫ evaluate B x = evaluate A x ≫ p := by
  have h := uncurry_natural_right (𝟙 (Mapping K A)) p
  rw [Category.id_comp] at h
  have w := uncurry_natural_left ((ihom K).map p) (𝟙 (Mapping K B))
  rw [Category.comp_id] at w
  rw [w] at h
  exact congrArg (((λ_ _).inv ≫ (SSet.const x ▷ Mapping K A)) ≫ ·) h

def LimitsOf (J C : SSet.{u+1}) := ∀ f : J ⟶ C, ∃ c, Mot.IsLimit f c

def CarriesLimit (f : J ⟶ C) (c : Vertex (cones f)) (p : C ⟶ D) :=
  Mot.IsLimit _ ((mapCone f p).app _ c)

lemma carries_limit_comp (f : J ⟶ A) (c : Vertex (cones f)) (p : A ⟶ B) (q : B ⟶ C) :
    CarriesLimit (f ≫ p) ((mapCone f p).app _ c) q ↔ CarriesLimit f c (p ≫ q) := by
  have eq : mapCone f p ≫ mapCone (f ≫ p) q = mapCone f (p ≫ q) := by
    apply over_ext
    · rfl
    · change (leg _ _ ≫ act ((ihom J).map p)) ≫ act ((ihom J).map q) =
        leg _ _ ≫ act ((ihom J).map (p ≫ q))
      rw [Category.assoc,act,act,act,← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp]
  unfold CarriesLimit
  rw [← eq]
  rfl

lemma pointwise_lim [C.Quasicategory] (hc : LimitsOf J C) (f : J ⟶ Mapping K C)
    (c : Vertex (cones f)) :
    Mot.IsLimit f c ↔ ∀ k : Vertex K, CarriesLimit f c (evaluate C k) := by
  obtain ⟨d,t,w⟩ := Family.jointOfFamily 1 f hc
  have u (k : Vertex K) : CarriesLimit f d (evaluate C k) := by
    obtain ⟨b,l,r,h⟩ := w k
    exact (imageCone_iff _ _ _).mp ⟨b,⟨l,r⟩,h⟩
  rw [limitDetection f d t u c]
  exact forall_congr' fun k => imageCone_iff _ _ _

lemma postLimit [A.Quasicategory] [B.Quasicategory] (ha : LimitsOf J A) (hb : LimitsOf J B)
    (p : A ⟶ B) (hp : ∀ (f : J ⟶ A) c, Mot.IsLimit f c → CarriesLimit f c p)
    (f : J ⟶ Mapping K A) (c : Vertex (cones f)) (h : Mot.IsLimit f c) :
    CarriesLimit f c ((ihom K).map p) := by
  apply (pointwise_lim hb _ _).mpr
  intro k
  rw [carries_limit_comp,evaluate_post,← carries_limit_comp]
  exact hp _ _ ((pointwise_lim ha _ _).mp h k)

lemma preLimit [C.Quasicategory] (hc : LimitsOf J C) (p : A ⟶ K)
    (f : J ⟶ Mapping K C) (c : Vertex (cones f)) (h : Mot.IsLimit f c) :
    CarriesLimit f c ((pre p).app C) := by
  apply (pointwise_lim hc _ _).mpr
  intro k
  rw [carries_limit_comp,eval_pre]
  exact (pointwise_lim hc _ _).mp h _


lemma preCol [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C)
    (p : A ⟶ K) (hj : Small.{u} J.N) (f : J ⟶ Mapping K C) (d : Vertex (CC f))
    (hd : IsColimit f d) : Carries f d ((pre p).app C) := by
  apply (pointwise (hc J hj) _ _).mpr
  intro x
  rw [carriesComp,eval_pre]
  exact (pointwise (hc J hj) _ _).mp hd _

lemma prePair [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C)
    (hl : LimitsOf bd C) (p : A ⟶ K)
    (x y : Vertex (Mapping K C)) : PreservesPair ((pre p).app C) x y := by
  have := MotMappingCore.exponentials.2 K C
  have := MotMappingCore.exponentials.2 A C
  apply preserved
  · intro f
    obtain ⟨d,h,_⟩ := Family.jointOfFamily 0 f (hc _ (by infer_instance))
    exact ⟨d,h,preCol hc p (by infer_instance) f d h⟩
  · intro f
    obtain ⟨d,h,_⟩ := Family.jointOfFamily 1 f hl
    exact ⟨d,h,preLimit hl p f d h⟩

abbrev HomD (x y : K ⟶ C) := mk (Named x) ⟶ mk (Named y)
variable {x y z : K ⟶ C}

def move {x y x' y' : Vertex C} (l : x = x') (r : y = y') (p : mk x ⟶ mk y) :
    mk x' ⟶ mk y' := eqToHom (congrArg mk l.symm) ≫ p ≫ eqToHom (congrArg mk r)

lemma moveHom {x y x' y' : Vertex C} (l : x = x') (r : y = y') (a : Edge x y) (b : Edge x' y')
    (h : a.edge = b.edge) : move l r (homMk a) = homMk b := by
  subst x' y'
  simp [move,Edge.ext h]

def atHom (i : Vertex K) (p : HomD x y) : mk (x.app _ i) ⟶ mk (y.app _ i) :=
  move (evalNamed x i) (evalNamed y i) (send (evaluate C i) p)

def postHom (R : C ⟶ D) (p : HomD x y) : HomD (x ≫ R) (y ≫ R) :=
  move (named_post x R) (named_post y R) (send ((ihom K).map R) p)

lemma atComp (i : Vertex K) (p : HomD x y) (q : HomD y z) :
    atHom i (p ≫ q) = atHom i p ≫ atHom i q := by
  simp [atHom,move,send_comp]

lemma atId (i : Vertex K) (x : K ⟶ C) : atHom i (𝟙 (mk (Named x))) = 𝟙 _ := by
  simp [atHom,move,send_ident]

lemma transformAt (a : K ⟶ Arr C) (l : a ≫ src C = x) (r : a ≫ tgt C = y) :
    ∃ p : HomD x y, ∀ i, atHom i p = homMk (onEdge a l r i) := by
  obtain ⟨e,h⟩ := transform a l r
  exact ⟨homMk e,fun i => moveHom _ _ _ _ (h i)⟩

lemma realiseD [C.Quasicategory] (p : HomD x y) :
    ∃ a : K ⟶ Arr C, ∃ (l : a ≫ src C = x) (r : a ≫ tgt C = y),
      ∀ i, atHom i p = homMk (onEdge a l r i) := by
  have := MotMappingCore.exponentials.2 K C
  obtain ⟨e,he⟩ := representative p
  let a := (ρ_ K).inv ≫ Family.cross (encode e)
  refine ⟨a,crossEnds _ 0 x (encode_src e),crossEnds _ 1 y (encode_tgt e),?_⟩
  intro i
  have w : SSet.const (X := pt) (a.app _ i) = encode e ≫ act (evaluate C i) := by
    rw [← const_comp,← Family.atCross]; rfl
  erw [← he]
  apply moveHom _ _ (e.map (evaluate C i))
  change (evaluate C i).app _ e.edge = readSimplex (SSet.const (a.app _ i))
  rw [w,readAct,encode,read_name]

lemma sendMove {a b a' b' : Vertex C} (e : a = a') (d : b = b') (p : mk a ⟶ mk b) (F : C ⟶ D) :
    send F (move e d p) = move (congrArg (F.app _) e) (congrArg (F.app _) d) (send F p) := by
  subst a' b'
  simp [move]

lemma moveMove {a b a' b' a'' b'' : Vertex C} (e : a = a') (d : b = b') (p : mk a ⟶ mk b)
    (l : a' = a'') (r : b' = b'') :
    move l r (move e d p) = move (e.trans l) (d.trans r) p := by
  subst a' b' a'' b''
  simp [move]

lemma moveSquare [A.Quasicategory] (P : A ⟶ B) (Q : B ⟶ D) (F : A ⟶ C) (G : C ⟶ D)
    (e : P ≫ Q = F ≫ G) {a b : Vertex A} (p : mk a ⟶ mk b)
    {x y : Vertex D} (l : Q.app _ (P.app _ a) = x) (r : Q.app _ (P.app _ b) = y)
    (u : G.app _ (F.app _ a) = x) (v : G.app _ (F.app _ b) = y) :
    move l r (send Q (send P p)) = move u v (send G (send F p)) := by
  have aux (S T : A ⟶ D) (h : S = T) (l : S.app _ a = x) (r : S.app _ b = y)
      (u : T.app _ a = x) (v : T.app _ b = y) :
      move l r (send S p) = move u v (send T p) := by subst T; rfl
  erw [send_twice,send_twice]
  exact aux _ _ e l r u v

lemma atPost [C.Quasicategory] (R : C ⟶ D) (i : Vertex K) (p : HomD x y) :
    atHom i (postHom R p) = send R (atHom i p) := by
  have := MotMappingCore.exponentials.2 K C
  unfold atHom postHom
  rw [sendMove,moveMove,sendMove]
  exact moveSquare _ _ _ _ (evaluate_post R i) p _ _ _ _

lemma moveSum {x y z x' y' z' : Vertex C} (l : x = x') (r : y = y') (t : z = z')
    {i : mk x ⟶ mk z} {j : mk y ⟶ mk z} (s : SumLegs i j) :
    SumLegs (move l t i) (move r t j) := by
  subst x' y' z'; simpa [move] using s

lemma moveProd {x y z x' y' z' : Vertex C} (l : x = x') (r : y = y') (t : z = z')
    {i : mk z ⟶ mk x} {j : mk z ⟶ mk y} (s : ProductLegs i j) :
    ProductLegs (move t l i) (move t r j) := by
  subst x' y' z'; simpa [move] using s

lemma moveSumIff {x y z x' y' z' : Vertex C} (l : x = x') (r : y = y') (t : z = z')
    {i : mk x ⟶ mk z} {j : mk y ⟶ mk z} :
    SumLegs (move l t i) (move r t j) ↔ SumLegs i j := by
  subst x' y' z'; simp [move]

lemma atSum [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C)
    (hl : LimitsOf bd C) {i : HomD x z} {j : HomD y z} (s : SumLegs i j) (k : Vertex K) :
    SumLegs (atHom k i) (atHom k j) :=
  moveSum _ _ _ ((pairEval hc hl k _ _).sum s)

lemma atProd [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C)
    (hl : LimitsOf bd C) {i : HomD z x} {j : HomD z y} (s : ProductLegs i j) (k : Vertex K) :
    ProductLegs (atHom k i) (atHom k j) :=
  moveProd _ _ _ ((pairEval hc hl k _ _).prod s)

lemma sumOfAt [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C)
    {i : HomD x z} {j : HomD y z} (h : ∀ k, SumLegs (atHom k i) (atHom k j)) :
    SumLegs i j := by
  apply sumDetected hc
  intro k
  exact (moveSumIff (evalNamed x k) (evalNamed y k) (evalNamed z k)).mp (h k)

lemma postProd [C.Quasicategory] [D.Quasicategory] (hl : LimitsOf bd C) (hd : LimitsOf bd D)
    (R : C ⟶ D) (hr : ∀ (f : bd ⟶ C) c, IsLimit f c → CarriesLimit f c R)
    {i : HomD z x} {j : HomD z y} (s : ProductLegs i j) :
    ProductLegs (postHom R i) (postHom R j) := by
  have := MotMappingCore.exponentials.2 K C
  have := MotMappingCore.exponentials.2 K D
  let F := (ihom K).map R
  have aux {a b v : Vertex (Mapping K C)} {l : mk v ⟶ mk a} {r : mk v ⟶ mk b}
      (t : ProductLegs l r) : ProductLegs (send F l) (send F r) := by
    obtain ⟨p,h,k⟩ := Binary.pairDiagram a b
    subst a b
    obtain ⟨c,hc,_⟩ := Family.jointOfFamily 1 p hl
    obtain ⟨e,l',r'⟩ := productIso t (productOfLimit c hc)
    have u := product_change (mapProduct F c (postLimit hl hd R hr p c hc)) (sendIso F e)
    change ProductLegs (send F e.hom ≫ _) (send F e.hom ≫ _) at u
    erw [← send_comp,← send_comp,l',r'] at u
    exact u
  exact moveProd _ _ _ (aux s)

lemma productDetected [C.Quasicategory] (hl : LimitsOf bd C)
    {x y z : Vertex (Mapping K C)} {i : mk z ⟶ mk x} {j : mk z ⟶ mk y}
    (h : ∀ k : Vertex K, ProductLegs (send (evaluate C k) i) (send (evaluate C k) j)) :
    ProductLegs i j := by
  have := MotMappingCore.exponentials.2 K C
  obtain ⟨g,rfl,rfl⟩ := Binary.pairDiagram x y
  obtain ⟨d,t,u⟩ := Family.jointOfFamily 1 g hl
  have m := productOfLimit d t
  obtain ⟨f,⟨l,r⟩,_⟩ := m z i j
  have hf : IsIso f := by
    apply isIsoAt
    intro k
    obtain ⟨c,p,q,w⟩ := u k
    have s := mapProduct (evaluate C k) d ((imageCone_iff _ _ _).mp ⟨c,⟨p,q⟩,w⟩)
    obtain ⟨e,a,b⟩ := productIso (h k) s
    have H : send (evaluate C k) f = e.hom := s.ext
      (by erw [← send_comp,l,a]; rfl) (by erw [← send_comp,r,b]; rfl)
    rw [H]; exact ⟨e.inv,e.hom_inv_id,e.inv_hom_id⟩
  have s := product_change m (asIso f)
  change ProductLegs (f ≫ _) (f ≫ _) at s
  rwa [l,r] at s

lemma productDiagram [C.Quasicategory] (hl : LimitsOf bd C) (h : Products.ProductFamily x y z) :
    ∃ (l : HomD z x) (r : HomD z y), ProductLegs l r := by
  obtain ⟨e,L,R,h⟩ := h
  have s (i : Fin 2) : (z ≫ diagonal bd C) ≫ proj C i = z := by
    rw [Category.assoc,diag_proj,Category.comp_id]
  obtain ⟨a,l,r,u⟩ := onPost e L R _ (s 0) (pair_left x y)
  obtain ⟨b,m,n,v⟩ := onPost e L R _ (s 1) (pair_right x y)
  obtain ⟨i,hi⟩ := transformAt a l r
  obtain ⟨j,hj⟩ := transformAt b m n
  refine ⟨i,j,productDetected hl ?_⟩
  intro k
  obtain ⟨f,c,_,w,hc⟩ := h k
  have E : (Binary.component c).edge = (onEdge e L R k).edge := by
    change readSimplex (SSet.const c.val.2) = readSimplex (SSet.const (e.app _ k))
    rw [w]
  have P : ProductLegs (atHom k i) (atHom k j) := by
    rw [hi,hj]
    exact productLegsAt hc _ _ (by rw [E]; exact u _) (by rw [E]; exact v _)
  have aux {a b c a' b' c' : Vertex C} (l : a = a') (r : b = b') (t : c = c')
      {i : mk c ⟶ mk a} {j : mk c ⟶ mk b} :
      ProductLegs (move t l i) (move t r j) → ProductLegs i j := by
    subst a' b' c'; simp [move]
  exact aux (evalNamed x k) (evalNamed y k) (evalNamed z k) P

end GeoVolumeTwo.MotSmashRawCalculation.Free
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotSmashRawCalculation.Free
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border Binary MotSmashColimits Mot.MappingCore
variable {A B C D J K : SSet.{u+1}}
set_option maxHeartbeats 300000

variable {t : Vertex C} {G : C ⟶ Based.Under t}
lemma unitFree [C.Quasicategory] (η : C ⟶ Arr C) (l : η ≫ src _ = 𝟙 _)
    (r : η ≫ tgt _ = G ≫ Based.forget t) (x : Vertex C)
    (h : ∃ c : Vertex (paths (SSet.const x) (Based.forget t)),
      c.val.1 = G.app _ x ∧ c.val.2 = η.app _ x ∧ Initial c) :
    FreeAt (a := G.app _ x) (homMk (onEdge η l r x)) := by
  obtain ⟨v,a,b,hv⟩ := h
  have aux (y : Vertex (Based.Under t)) (e : Edge x (U y)) (u : foot v = y)
      (k : e.edge = (Binary.component v).edge) : FreeAt (a := y) (homMk e) := by
    subst y
    exact freeOfInitial hv e k
  exact aux _ _ a (by
    change readSimplex (SSet.const (η.app _ x)) = readSimplex (SSet.const v.val.2)
    rw [b])

lemma unitDiagram [C.Quasicategory] (adj : Adj G (Based.forget t)) (X : K ⟶ C) :
    ∃ η : HomD X (X ≫ G ≫ Based.forget t),
      ∀ k, FreeAt (a := G.app _ (X.app _ k)) (atHom k η) := by
  obtain ⟨η,l,r,h⟩ := adj
  obtain ⟨f,u⟩ := transformAt (X ≫ η) (show (X ≫ η) ≫ src _ = X by rw [Category.assoc,l,Category.comp_id])
    (show (X ≫ η) ≫ tgt _ = X ≫ G ≫ Based.forget t by rw [Category.assoc,r])
  refine ⟨f,fun k => ?_⟩
  rw [u]; exact unitFree η l r _ (h _)

lemma squareComponents {X : K ⟶ C} {A B : K ⟶ D} {R : D ⟶ C}
    {e : K ⟶ Arr C} (s : e ≫ src _ = X) (t : e ≫ tgt _ = A ≫ R)
    {f : K ⟶ Arr C} (l : f ≫ src _ = X) (r : f ≫ tgt _ = B ≫ R)
    {u : K ⟶ Arr D} (a : u ≫ src _ = A) (b : u ≫ tgt _ = B)
    (w : K ⟶ Arr (Arr C)) (d : w ≫ src _ = e) (j : w ≫ tgt _ = f)
    (m : w ≫ act (src C) = still X) (n : w ≫ act (tgt C) = u ≫ act R)
    (k : Vertex K) :
    homMk (onEdge e s t k) ≫ send R (homMk (onEdge u a b k)) = homMk (onEdge f l r k) := by
  let p := SSet.const (X := pt) k
  have E : encode (onEdge e s t k) = p ≫ e := by
    unfold p; erw [onEdge,component_encode,SSet.const_comp]; rfl
  have F : encode (onEdge f l r k) = p ≫ f := by
    unfold p; erw [onEdge,component_encode,SSet.const_comp]; rfl
  have U : encode (onEdge u a b k) = p ≫ u := by
    unfold p; erw [onEdge,component_encode,SSet.const_comp]; rfl
  have h := squared (onEdge e s t k) ((onEdge u a b k).map R) (Edge.id _) (onEdge f l r k)
    (p ≫ w) (by rw [Category.assoc,d,E]) (by rw [Category.assoc,j,F])
    (by rw [Category.assoc,m,stillPre,show p ≫ X = _ from SSet.const_comp k X]
        apply read_inj
        rw [encode,read_name]
        change readSimplex (still (SSet.const (X := pt) (X.app _ k))) = C.σ 0 (X.app _ k)
        rw [still,comp_const]; exact readIdent _)
    (by rw [Category.assoc,n,← encode_act,U,Category.assoc])
  rw [homMk_id,Category.id_comp] at h
  exact h

lemma liftFree [C.Quasicategory] (adj : Adj G (Based.forget t)) (X : K ⟶ C)
    (Y : K ⟶ Based.Under t) (f : HomD X (Y ≫ Based.forget t)) :
    ∃ u : HomD (X ≫ G) Y, ∀ k, ∃ η : mk (X.app _ k) ⟶ mk (U (G.app _ (X.app _ k))),
      FreeAt (a := G.app _ (X.app _ k)) η ∧ η ≫ underlying (atHom k u) = atHom k f := by
  have : (Based.Under t).Quasicategory := pathsQuasi _ _
  obtain ⟨η,l,r,h⟩ := adj
  obtain ⟨e,es,et,ef⟩ := realiseD f
  let R := Based.forget t
  have L : (X ≫ η) ≫ src _ = X := by rw [Category.assoc,l,Category.comp_id]
  have H : (X ≫ η) ≫ tgt _ = (X ≫ G) ≫ R := by rw [Category.assoc,r,Category.assoc]
  obtain ⟨P,pp,pt,pl⟩ := Frame.make 0 R X (X ≫ G) (X ≫ η) L H
  obtain ⟨Q,qp,qt,ql⟩ := Frame.make 0 R X Y e es et
  have loc (x y : Vertex K) : Border.Local Frame.proj (P.app _ x) (Q.app _ y) := by
    apply Frame.localOfUniversal
    obtain ⟨v,a,b,hv⟩ := h (X.app _ x)
    have aux (z : Vertex (Frame 0 R)) (w : Vertex C)
        (i : Frame.proj.app _ z = w) (c : Vertex (paths (SSet.const w) R))
        (m : Frame.tip.app _ z = c.val.1) (n : Frame.line.app _ z = c.val.2)
        (hc : Initial c) : Initial (Frame.pin z) := by
      subst w
      rwa [show Frame.pin z = c from Subtype.ext (Prod.ext m n)]
    exact aux _ _ (ConcreteCategory.congr_hom (NatTrans.congr_app pp _) x) v
      ((ConcreteCategory.congr_hom (NatTrans.congr_app pt _) x).trans a.symm)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app pl _) x).trans b.symm) hv
  have := Frame.inner 0 R
  obtain ⟨d,s,b,m,_⟩ := relArrowSub Frame.proj P Q (pp.trans qp.symm) loc ⊥
    (Subcomplex.isInitialBot.to _) (Subcomplex.isInitialBot.hom_ext _ _)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
  have a : (d ≫ act Frame.tip) ≫ src _ = X ≫ G := by rw [src,ev,s,pt]
  have v : (d ≫ act Frame.tip) ≫ tgt _ = Y := by rw [tgt,ev,b,qt]
  obtain ⟨u,k⟩ := transformAt _ a v
  refine ⟨u,fun i => ⟨homMk (onEdge _ L H i),unitFree η l r _ (h _),?_⟩⟩
  rw [k,ef]
  exact squareComponents L H es et a v (d ≫ act Frame.line)
    (by rw [src,ev,s,pl]) (by rw [tgt,ev,b,ql])
    ((Frame.arrowSides d).1.trans (by rw [m,pp])) (Frame.arrowSides d).2 i

variable [C.Quasicategory] {x y z : Vertex C} {a b d e w o : Vertex (Based.Under t)}

lemma zeroFactor (ht : Terminal t) (h : Initial o) (i : mk a ⟶ mk o) (j : mk o ⟶ mk b)
    (η : mk x ⟶ mk (U a)) : ∃ f : mk x ⟶ mk t, η ≫ underlying (i ≫ j) = f ≫ ptMap b := by
  have : (Based.Under t).Quasicategory := pathsQuasi _ _
  obtain ⟨r⟩ := oneHom (h (origin t))
  obtain ⟨s⟩ := oneHom (originInitial t b)
  have p : underlying s = ptMap b := by
    have k := pointed s
    have l : ptMap (origin t) = 𝟙 (mk t) := onlyHom (ht t) _ _
    erw [l,Category.id_comp] at k
    exact k
  refine ⟨η ≫ underlying (i ≫ r),?_⟩
  erw [onlyHom (h b) j (r ≫ s),← Category.assoc i,
    show underlying ((i ≫ r) ≫ s) = underlying (i ≫ r) ≫ underlying s from send_comp _ _ _,
    p,Category.assoc] <;> rfl

lemma freeMatrix (hc : HasSmallColimits.{u+1,u} C) (ht : Terminal t)
    (adj : Adj G (Based.forget t)) {p : C ⊗ C ⟶ C} (hp : Adj (Products.dup _) p) (hs : Separate p)
    {η : mk x ⟶ mk (U a)} {μ : mk y ⟶ mk (U b)} {ν : mk z ⟶ mk (U d)}
    (ha : FreeAt (a := a) η) (hb : FreeAt (a := b) μ) (hd : FreeAt (a := d) ν)
    {i : mk a ⟶ mk w} {j : mk b ⟶ mk w} (hw : SumLegs i j)
    {L : mk z ⟶ mk x} {R : mk z ⟶ mk y} (hZ : ProductLegs L R)
    {r : mk e ⟶ mk a} {s : mk e ⟶ mk b} (he : ProductLegs (underlying r) (underlying s))
    {α : mk w ⟶ mk e} (l : i ≫ α ≫ r = 𝟙 _) (k : j ≫ α ≫ s = 𝟙 _)
    (ho : Initial o)
    {β : mk w ⟶ mk o} {m : mk o ⟶ mk b} {n : mk o ⟶ mk a}
    (u : i ≫ α ≫ s = i ≫ β ≫ m) (v : j ≫ α ≫ r = j ≫ β ≫ n)
    {q : mk d ⟶ mk e} (A : ν ≫ underlying q ≫ underlying r = L ≫ η)
    (B : ν ≫ underlying q ≫ underlying s = R ≫ μ) : SumLegs α q := by
  apply pointedSplit adj hc ha hb hd hw
  apply grid hc ht hp hs (freeSum ha) (freeSum hb) hZ he (pointed r) (pointed s)
  · rw [Category.assoc,show underlying (i ≫ α) ≫ underlying r = underlying ((i ≫ α) ≫ r)
      from (send_comp _ _ _).symm,Category.assoc,l]
    exact (congrArg (η ≫ ·) (send_ident _ _)).trans (Category.comp_id _)
  · rw [Category.assoc,show underlying (i ≫ α) ≫ underlying s = underlying ((i ≫ α) ≫ s)
      from (send_comp _ _ _).symm,Category.assoc,u,← Category.assoc i]
    exact zeroFactor ht ho _ _ _
  · rw [Category.assoc,show underlying (j ≫ α) ≫ underlying r = underlying ((j ≫ α) ≫ r)
      from (send_comp _ _ _).symm,Category.assoc,v,← Category.assoc j]
    exact zeroFactor ht ho _ _ _
  · rw [Category.assoc,show underlying (j ≫ α) ≫ underlying s = underlying ((j ≫ α) ≫ s)
      from (send_comp _ _ _).symm,Category.assoc,k]
    exact (congrArg (μ ≫ ·) (send_ident _ _)).trans (Category.comp_id _)
  · rw [Category.assoc,A]
  · rw [Category.assoc,B]

end GeoVolumeTwo.MotSmashRawCalculation.Free
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotSmashRawCalculation.Free
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border Binary MotSmashColimits Mot.MappingCore
variable {A B C D J K : SSet.{u+1}}
set_option maxHeartbeats 700000

variable {t : Vertex C} {G : C ⟶ Based.Under t}
variable [C.Quasicategory]
lemma freeFamily
    (hc : HasSmallColimits.{u+1,u} C) (hl : LimitsOf bd C) (ht : Terminal t)
    (hu : HasSmallColimits.{u+1,u} (Based.Under t)) (hL : LimitsOf bd (Based.Under t))
    (hr : ∀ (g : bd ⟶ Based.Under t) c, IsLimit g c → CarriesLimit g c (Based.forget t))
    (adj : Adj G (Based.forget t)) {p : C ⊗ C ⟶ C} (hp : Adj (Products.dup _) p) (hs : Separate p)
    {X Y Z : K ⟶ C} {L : HomD Z X} {R : HomD Z Y} (hZ : ProductLegs L R)
    {W V O : K ⟶ Based.Under t} {i : HomD (X ≫ G) W} {j : HomD (Y ≫ G) W}
    {r : HomD V (X ≫ G)} {s : HomD V (Y ≫ G)} (hw : SumLegs i j) (hv : ProductLegs r s)
    {α : HomD W V} {β : HomD W O} {m : HomD O (Y ≫ G)} {n : HomD O (X ≫ G)}
    (l : i ≫ α ≫ r = 𝟙 _) (d : j ≫ α ≫ s = 𝟙 _)
    (u : i ≫ α ≫ s = i ≫ β ≫ m) (v : j ≫ α ≫ r = j ≫ β ≫ n)
    (ho : ∀ k, Initial (O.app _ k)) : ∃ q : HomD (Z ≫ G) V, SumLegs α q := by
  have : (Based.Under t).Quasicategory := pathsQuasi _ _
  obtain ⟨η,ha⟩ := unitDiagram adj X
  obtain ⟨μ,hb⟩ := unitDiagram adj Y
  have hprod := postProd hL hl (Based.forget t) hr hv
  obtain ⟨f,⟨f₁,f₂⟩,_⟩ := hprod (Named Z) (L ≫ η) (R ≫ μ)
  obtain ⟨q,hq⟩ := liftFree adj Z V f
  refine ⟨q,sumOfAt hu ?_⟩
  intro k
  obtain ⟨ν,hν,eq⟩ := hq k
  have he := atProd hc hl hprod k
  rw [atPost,atPost] at he
  refine freeMatrix hc ht adj hp hs (ha k) (hb k) hν (atSum hu hL hw k)
    (atProd hc hl hZ k) (r := atHom k r) (s := atHom k s) he
    (α := atHom k α) ?_ ?_ (ho k) (β := atHom k β) (m := atHom k m) (n := atHom k n)
    ?_ ?_ (q := atHom k q) ?_ ?_
  · rw [← atComp,← atComp,l,atId]; rfl
  · rw [← atComp,← atComp,d,atId]; rfl
  · rw [← atComp,← atComp,u,atComp,atComp]
  · rw [← atComp,← atComp,v,atComp,atComp]
  · have F := congrArg (atHom (x:=Z) (y:=(X≫G)≫Based.forget t) k) f₁
    rw [atComp,atPost,atComp] at F
    rw [← Category.assoc,eq]
    exact F
  · have F := congrArg (atHom (x:=Z) (y:=(Y≫G)≫Based.forget t) k) f₂
    rw [atComp,atPost,atComp] at F
    rw [← Category.assoc,eq]
    exact F
open MotMappingPointwise MotMappingPointwise.Border MotMappingPointwise.Family
variable {T K : SSet.{u+1}}

lemma crossEnd (e : T ⟶ Arr (Mapping K C)) (i : Fin 2) :
    cross e ≫ evalAt C 1 i = uncurry (e ≫ evalAt _ 1 i) := by
  rw [← end_uncurry,← end_uncurry,cross,uncurry_curry,uncurry_natural_left]; rfl

lemma endIff (e : T ⟶ Arr (Mapping K C)) (i : Fin 2) (f : K ⟶ C) :
    cross e ≫ evalAt C 1 i = fst _ _ ≫ f ↔ e ≫ evalAt _ 1 i = SSet.const (Named f) := by
  have h : uncurry (SSet.const (X := T) (Named f)) = fst _ _ ≫ f := by
    rw [constName,uncurry_natural_left,name,uncurry_curry]; rfl
  rw [crossEnd,← h,uncurry_injective.eq_iff]

lemma namedInitial (K : SSet.{u+1}) {x : Vertex C} (h : Initial x) :
    Initial (Named (SSet.const (X := K) x)) := by
  intro b
  obtain ⟨f,rfl⟩ := namedOnto b
  intro n a
  let j := ∂Δ[n].ι
  have : Mono (K ◁ j) := (tensorLeft K).map_mono j
  let d := a ≫ forgetEndpoints _ _
  obtain ⟨s,t⟩ := MappingUniversal.mem a
  obtain ⟨q,l,r,hq⟩ := fromInitial h (K ◁ j) (fst K Δ[n] ≫ f) (cross d)
    (by rw [← comp_const (fst K (∂Δ[n] : SSet)) x]; exact (endIff d 0 _).mpr s)
    ((endIff d 1 f).mpr t)
  obtain ⟨e,rfl⟩ := crossSurj q
  refine ⟨restrictTo e ((endIff e 0 _).mp (by rw [comp_const]; exact l))
    ((endIff e 1 f).mp r),mapExt ?_⟩
  change j ≫ e = d
  exact crossInj ((crossPre _ _).trans hq)
lemma freeQuotient
    (hc : HasSmallColimits.{u+1,u} C) (hl : LimitsOf bd C) (ht : Terminal t)
    (hu : HasSmallColimits.{u+1,u} (Based.Under t)) (hL : LimitsOf bd (Based.Under t))
    (hr : ∀ (g : bd ⟶ Based.Under t) c, IsLimit g c → CarriesLimit g c (Based.forget t))
    (adj : Adj G (Based.forget t)) {p : C ⊗ C ⟶ C} (hp : Adj (Products.dup _) p) (hs : Separate p)
    {X Y Z : K ⟶ C} {L : HomD Z X} {R : HomD Z Y} (hZ : ProductLegs L R)
    {x y z raw w v : Vertex (Mapping K (Based.Under t))}
    {o : Vertex (Based.Under t)} (ho : Initial o)
    (hx : x = Named (X ≫ G)) (hy : y = Named (Y ≫ G)) (hz : z = Named (SSet.const o))
    {i : mk x ⟶ mk w} {j : mk y ⟶ mk w} {r : mk v ⟶ mk x} {s : mk v ⟶ mk y}
    (hw : SumLegs i j) (hv : ProductLegs r s)
    {a : Edge w v} {b : Edge w z}
    (l : i ≫ homMk a ≫ r = 𝟙 _) (k : j ≫ homMk a ≫ s = 𝟙 _)
    (crosses : ∃ (n : mk z ⟶ mk x) (m : mk z ⟶ mk y),
      i ≫ homMk a ≫ s = i ≫ homMk b ≫ m ∧ j ≫ homMk a ≫ r = j ≫ homMk b ≫ n)
    {g : Motivic.Span ⟶ Mapping K (Based.Under t)} {d : Vertex (CC g)}
    (br : Branches g a b) (hd : IsColimit g d) (e : mk d.val.1 ≅ mk raw) :
    Nonempty (mk raw ≅ mk (Named (Z ≫ G))) := by
  have : (Based.Under t).Quasicategory := pathsQuasi _ _
  have := MotMappingCore.exponentials.2 K (Based.Under t)
  subst x y z
  obtain ⟨W,rfl⟩ := namedOnto w
  obtain ⟨V,rfl⟩ := namedOnto v
  obtain ⟨n,m,u,v⟩ := crosses
  obtain ⟨q,h⟩ := freeFamily hc hl ht hu hL hr adj hp hs hZ hw hv l k
    (β := homMk b) (m := m) (n := n) u v (by intro j; rw [constVertex]; exact ho)
  obtain ⟨j⟩ := splitQuotient (mappingColimits hu K) br (namedInitial K ho) h d hd
  exact ⟨e.symm ≪≫ j⟩

end GeoVolumeTwo.MotSmashRawCalculation.Free
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotSmashRawCalculation.Free
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border Binary MotSmashColimits Mot.MappingCore
variable {A B C D J K : SSet.{u+1}}
set_option maxHeartbeats 700000

variable {t : Vertex C} {G : C ⟶ Based.Under t}
variable [C.Quasicategory]
lemma freeRaw
    (hc : HasSmallColimits.{u+1,u} C) (hl : LimitsOf bd C) (ht : Terminal t)
    (hu : HasSmallColimits.{u+1,u} (Based.Under t)) (hL : LimitsOf bd (Based.Under t))
    (hr : ∀ (g : bd ⟶ Based.Under t) c, IsLimit g c → CarriesLimit g c (Based.forget t))
    (adj : Adj G (Based.forget t)) {p : C ⊗ C ⟶ C} (hp : Adj (Products.dup _) p) (hs : Separate p)
    (raw : Based.Under t ⊗ Based.Under t ⟶ Based.Under t)
    {z : Vertex (Based.Under t)} (hz : Initial z)
    {w v : Vertex (Mapping (Based.Under t ⊗ Based.Under t) (Based.Under t))}
    {i : mk (Named (fst _ _)) ⟶ mk w} {j : mk (Named (snd _ _)) ⟶ mk w}
    {r : mk v ⟶ mk (Named (fst _ _))} {s : mk v ⟶ mk (Named (snd _ _))}
    (sum : SumLegs i j) (prod : ProductLegs r s)
    {a : Edge w v} {b : Edge w (Named (SSet.const z))}
    (l : i ≫ homMk a ≫ r = 𝟙 _) (k : j ≫ homMk a ≫ s = 𝟙 _)
    (crosses : ∃ (n : mk (Named (SSet.const z)) ⟶ mk (Named (fst _ _)))
      (m : mk (Named (SSet.const z)) ⟶ mk (Named (snd _ _))),
      i ≫ homMk a ≫ s = i ≫ homMk b ≫ m ∧ j ≫ homMk a ≫ r = j ≫ homMk b ≫ n)
    {g : Motivic.Span ⟶ Mapping (Based.Under t ⊗ Based.Under t) (Based.Under t)}
    {d : Vertex (CC g)} (br : Branches g a b) (hd : IsColimit g d)
    (e : mk d.val.1 ≅ mk (Named raw)) :
    NaturallyEquivalent ((G ⊗ₘ G) ≫ raw) (p ≫ G) := by
  have : (Based.Under t).Quasicategory := pathsQuasi _ _
  have h := Products.productWith p hp (𝟙 _) (Category.comp_id _) (fst C C) (snd C C)
    (𝟙 _) (by rw [Category.comp_id]; exact lift_fst_snd.symm)
  obtain ⟨L,R,hZ⟩ := productDiagram hl h
  let F := (pre (G ⊗ₘ G)).app (Based.Under t)
  have H := prePair hu hL (G ⊗ₘ G) (Named (fst _ _)) (Named (snd _ _))
  unfold NaturallyEquivalent
  rw [← named_pre]
  refine freeQuotient hc hl ht hu hL hr adj hp hs hZ hz ?_ ?_ ?_ (H.sum sum) (H.prod prod)
    ?_ ?_ ?_ (mapBranches br F) (preCol hu (G ⊗ₘ G) (by infer_instance) g d hd) (sendIso F e)
  · rw [named_pre]; rfl
  · rw [named_pre]; rfl
  · unfold F; rw [named_pre,comp_const]
  · rw [← send_hom,← send_comp,← send_comp,l,send_ident]
  · rw [← send_hom,← send_comp,← send_comp,k,send_ident]
  · obtain ⟨n,m,u,v⟩ := crosses
    exact ⟨send F n,send F m,by simp only [← send_hom,← send_comp,u,F],
      by simp only [← send_hom,← send_comp,v,F]⟩

open Motivic
lemma ambientLimits (k : Type u) [Field k] : LimitsOf bd (P k) := by
  have := MotMappingCore.spaces.{u}.1
  intro f
  obtain ⟨c,hc,_⟩ := Family.jointOfFamily 1 f (MotMappingExistence.completeSpaces.1 bd (by infer_instance))
  exact ⟨c,hc⟩

end GeoVolumeTwo.MotSmashRawCalculation.Free
namespace GeoVolumeTwo.MotSmashRawCalculation
open Mot Mot.Based Mot.Motivic Free MotMappingPointwise MotMappingCore Binary

theorem rawCalculation : Mot.Based.Expected.rawCalculation.{u} := by
  intro k _ M t ht A hl p hp hs G adj raw z hz tz C x y Z w v i j r q sum prod a b f c l d cross f₂ f₁ hd he
  obtain ⟨e⟩ := he
  have br : Branches f a b := ⟨f₂,f₁⟩
  obtain ⟨⟨_,h⟩,hc⟩ := M.ambient.1
  have : (P k).Quasicategory := h.1
  exact ⟨separateRaw M t ht hl p hp hs raw z hz tz sum prod l d br hd e,
    freeRaw hc (ambientLimits k) ht (MotSmashColimits.colimits M t ht).1
      (fun g => (hl g).1) (fun g c H => (imageCone_iff _ _ _).mp (((hl g).2 c).mp H))
      adj hp hs raw hz sum prod l d cross br hd e⟩

end GeoVolumeTwo.MotSmashRawCalculation
end
