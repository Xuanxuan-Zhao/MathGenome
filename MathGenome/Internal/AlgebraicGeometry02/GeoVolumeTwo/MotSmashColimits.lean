import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSmashColimits
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompactReflection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingPointwise

/-!
# Colimits under an object

For a diagram of arrows from t, collapse the source end of the cylinder
on the index to one point. The resulting diagram in C includes all the
sections. Its cocones and the original pointed cocones have different
square conventions. Match compares the two squares by keeping their
first triangle and introducing a tetrahedron for the second. The two
relative inner horn lifts allow transfer of initiality.

For the span, lift the legs with their source fixed. Contracting the horn
compares the varying target with its value at the origin. A relative
outer horn lift then makes the target constant along the span.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotSmashColimits
open Mot Mot.MappingCore Mot.MappingUniversal MotMappingCore Pointwise Comparison SSet
open Mot.Based MotMappingPointwise
set_option maxHeartbeats 800000
variable {J C D T U : SSet.{u+1}} {t : Vertex C}

abbrev CC (f : J ⟶ C) := paths (fixedDiagram f) (diagonal J C)
abbrev tip {f : J ⟶ C} (a : T ⟶ CC f) := a ≫ base _ _
def line {f : J ⟶ C} (a : T ⟶ CC f) : J ⊗ T ⟶ Arr C :=
  curry (MotMappingCore.swap J T ≫ uncurry (uncurry (a ≫ leg _ _)))

lemma side {f : J ⟶ C} (a : T ⟶ CC f) :
    line a ≫ src C = fst _ _ ≫ f ∧ line a ≫ tgt C = snd _ _ ≫ tip a := by
  have e (i : Fin 2) : line a ≫ evalAt C 1 i =
      uncurry ((a ≫ leg _ _) ≫ evalAt _ 1 i) := by
    rw [← end_uncurry,line,uncurry_curry,← end_uncurry,uncurry_natural_left]
    rfl
  constructor
  · rw [src,e,show (a ≫ leg _ _) ≫ evalAt _ 1 0 = _ from (endsOf a).1]; unfold fixedDiagram name; rw [uncurry_natural_left,uncurry_natural_left,uncurry_curry]; rfl
  · rw [tgt,e,show (a ≫ leg _ _) ≫ evalAt _ 1 1 = _ from (endsOf a).2]; unfold diagonal; rw [uncurry_natural_left,uncurry_curry]; rfl

lemma preLine {f : J ⟶ C} (a : T ⟶ CC f) (i : U ⟶ T) :
    line (i ≫ a) = (J ◁ i) ≫ line a := by
  apply uncurry_injective
  rw [uncurry_natural_left,line,line,uncurry_curry,uncurry_curry,Category.assoc,
    uncurry_natural_left,uncurry_natural_left]
  rfl

abbrev pushCC (f : J ⟶ C) (p : C ⟶ D) : CC f ⟶ CC (f ≫ p) := mapCocone f p

lemma mapLine {f : J ⟶ C} (a : T ⟶ CC f) (p : C ⟶ D) :
    line (a ≫ pushCC f p) = line a ≫ act p := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,line,line,uncurry_curry,uncurry_curry,Category.assoc]
  change _ ≫ uncurry (uncurry ((a ≫ leg _ _) ≫ (ihom Δ[1]).map ((ihom J).map p))) = _
  rw [uncurry_natural_right,uncurry_natural_right,Category.assoc]

lemma coneExt {f : J ⟶ C} {a b : T ⟶ CC f} (x : tip a = tip b)
    (y : line a = line b) : a = b := by
  apply over_ext x
  apply uncurry_injective
  apply uncurry_injective
  have h := congrArg uncurry y
  rw [line,line,uncurry_curry,uncurry_curry] at h
  exact congrArg (MotMappingPointwise.Family.inter J Δ[1] T ≫ ·) h

lemma build {f : J ⟶ C} (x : T ⟶ C) (e : J ⊗ T ⟶ Arr C)
    (s : e ≫ src C = fst _ _ ≫ f) (r : e ≫ tgt C = snd _ _ ≫ x) :
    ∃ a : T ⟶ CC f, tip a = x ∧ line a = e := by
  let z := curry (curry (MotMappingPointwise.Family.inter J Δ[1] T ≫ uncurry e))
  have w (i : Fin 2) : uncurry (z ≫ evalAt _ 1 i) = e ≫ evalAt _ 1 i := by
    rw [← end_uncurry,← end_uncurry,uncurry_natural_left]; unfold z; rw [uncurry_curry,uncurry_curry]; rfl
  have h : z ≫ src _ = x ≫ fixedDiagram f := by
    apply uncurry_injective
    rw [src,w,show e ≫ evalAt _ 1 0 = _ from s,fixedDiagram,name,uncurry_natural_left,
      uncurry_natural_left,uncurry_curry]; rfl
  have k : z ≫ tgt _ = x ≫ diagonal J C := by
    apply uncurry_injective
    rw [tgt,w,show e ≫ evalAt _ 1 1 = _ from r,diagonal,uncurry_natural_left,uncurry_curry]; rfl
  refine ⟨pack x z h k,rfl,?_⟩
  apply uncurry_injective
  rw [line,uncurry_curry]
  change _ ≫ uncurry (uncurry z) = _
  unfold z; rw [uncurry_curry,uncurry_curry]; rfl


abbrev I := (Δ[1] : SSet.{u+1})
abbrev one := 𝟙_ SSet.{u+1}
abbrev K (J : SSet.{u+1}) := Limits.pushout (atEnd 0 J) (toUnit J)
abbrev wall (J : SSet.{u+1}) : I ⊗ J ⟶ K J := Limits.pushout.inl _ _
abbrev pin (J : SSet.{u+1}) : one ⟶ K J := Limits.pushout.inr _ _
lemma po (J : SSet.{u+1}) : IsPushout (atEnd 0 J) (toUnit J) (wall J) (pin J) :=
  IsPushout.of_hasPushout _ _

lemma bounds (a : T ⟶ Based.Under t) :
    (a ≫ sectionMap t) ≫ src C = SSet.const t ∧ (a ≫ sectionMap t) ≫ tgt C = a ≫ Based.forget t := by
  have h := endsOf a
  rw [comp_const,Category.comp_id] at h
  exact h

variable (f : J ⟶ Based.Under t)
def wide : K J ⟶ C :=
  (po J).desc (uncurry (f ≫ sectionMap t)) (SSet.const t)
    (by rw [end_uncurry,comp_const]; exact (bounds f).1)
lemma wideWall : wall J ≫ wide f = uncurry (f ≫ sectionMap t) := (po J).inl_desc _ _ _
lemma widePin : pin J ≫ wide f = SSet.const t := (po J).inr_desc _ _ _

def cut (w : (I ⊗ J) ⊗ T ⟶ Arr C) : J ⊗ T ⟶ Arr (Arr C) :=
  curry (curry (MotMappingPointwise.Family.inter I I (J ⊗ T) ≫ (I ◁ (α_ I J T).inv) ≫ uncurry w))

lemma cutEnd (w : (I ⊗ J) ⊗ T ⟶ Arr C) (i : Fin 2) :
    uncurry (cut w ≫ evalAt _ 1 i) = (α_ I J T).inv ≫ w ≫ evalAt _ 1 i := by
  rw [← end_uncurry,← end_uncurry,uncurry_natural_left,cut,uncurry_curry,uncurry_curry]; rfl

lemma cutAt (w : (I ⊗ J) ⊗ T ⟶ Arr C) (i : Fin 2) :
    cut w ≫ act (evalAt _ 1 i) = (atEnd i J ▷ T) ≫ w := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,← end_uncurry,cut,uncurry_curry,uncurry_curry,uncurry_natural_left]; rfl

lemma sectionSides (t : Vertex C) :
    sectionMap t ≫ src C = SSet.const t ∧ sectionMap t ≫ tgt C = Based.forget t := by
  simpa only [Category.id_comp] using bounds (𝟙 (Based.Under t))

open Square
abbrev cube (C : SSet.{u+1}) := Mapping Δ[3] C
abbrev face (i : Fin 4) (C : SSet.{u+1}) : cube C ⟶ Tri C :=
  (pre (stdSimplex.δ i)).app C
lemma flip3 (z : T ⟶ cube C) (i : Fin 4) :
    (Mapping T C).δ i ((flip T C 3).symm z) = (flip T C 2).symm (z ≫ face i C) := by
  apply (flip T C 2).injective
  rw [flip_face,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

lemma faces (z : T ⟶ cube C) (i j : Fin 3) (h : i ≤ j) :
    (z ≫ face j.succ C) ≫ edgeRestriction C i =
    (z ≫ face i.castSucc C) ≫ edgeRestriction C j := by
  apply (flip T C 1).symm.injective
  rw [← face_flip,← face_flip,← flip3,← flip3]
  exact δ_comp_δ_apply h _

lemma fill31 [C.Quasicategory] (i : U ⟶ T) [Mono i] (a b c : T ⟶ Tri C)
    (p : a ≫ edgeRestriction C 1 = b ≫ edgeRestriction C 0)
    (q : a ≫ edgeRestriction C 2 = c ≫ edgeRestriction C 0)
    (r : b ≫ edgeRestriction C 2 = c ≫ edgeRestriction C 2)
    (y : U ⟶ cube C) (s : i ≫ a = y ≫ face 0 C) (t : i ≫ b = y ≫ face 2 C)
    (w : i ≫ c = y ≫ face 3 C) :
    ∃ z : T ⟶ cube C, z ≫ face 0 C = a ∧ z ≫ face 2 C = b ∧ z ≫ face 3 C = c ∧ i ≫ z = y := by
  obtain ⟨z,l,m,n,o⟩ := lift31 ((pre i).app C) ((flip U C 3).symm y)
    ((flip T C 2).symm a) ((flip T C 2).symm b) ((flip T C 2).symm c)
    (by rw [face_flip,face_flip,p]) (by rw [face_flip,face_flip,q])
    (by rw [face_flip,face_flip,r]) (by rw [pre_flip,flip3,s])
    (by rw [pre_flip,flip3,t]) (by rw [pre_flip,flip3,w])
  refine ⟨flip T C 3 z,?_,?_,?_,?_⟩
  · apply (flip T C 2).symm.injective; rw [← flip3,Equiv.symm_apply_apply,l]
  · apply (flip T C 2).symm.injective; rw [← flip3,Equiv.symm_apply_apply,m]
  · apply (flip T C 2).symm.injective; rw [← flip3,Equiv.symm_apply_apply,n]
  · rw [← flip_pre,o,Equiv.apply_symm_apply]

lemma fill32 [C.Quasicategory] (i : U ⟶ T) [Mono i] (a b c : T ⟶ Tri C)
    (p : a ≫ edgeRestriction C 0 = b ≫ edgeRestriction C 0)
    (q : a ≫ edgeRestriction C 2 = c ≫ edgeRestriction C 0)
    (r : b ≫ edgeRestriction C 2 = c ≫ edgeRestriction C 1)
    (y : U ⟶ cube C) (s : i ≫ a = y ≫ face 0 C) (t : i ≫ b = y ≫ face 1 C)
    (w : i ≫ c = y ≫ face 3 C) :
    ∃ z : T ⟶ cube C, z ≫ face 0 C = a ∧ z ≫ face 1 C = b ∧ z ≫ face 3 C = c ∧ i ≫ z = y := by
  obtain ⟨z,l,m,n,o⟩ := lift32 ((pre i).app C) ((flip U C 3).symm y)
    ((flip T C 2).symm a) ((flip T C 2).symm b) ((flip T C 2).symm c)
    (by rw [face_flip,face_flip,p]) (by rw [face_flip,face_flip,q])
    (by rw [face_flip,face_flip,r]) (by rw [pre_flip,flip3,s])
    (by rw [pre_flip,flip3,t]) (by rw [pre_flip,flip3,w])
  refine ⟨flip T C 3 z,?_,?_,?_,?_⟩
  · apply (flip T C 2).symm.injective; rw [← flip3,Equiv.symm_apply_apply,l]
  · apply (flip T C 2).symm.injective; rw [← flip3,Equiv.symm_apply_apply,m]
  · apply (flip T C 2).symm.injective; rw [← flip3,Equiv.symm_apply_apply,n]
  · rw [← flip_pre,o,Equiv.apply_symm_apply]

def flat (x : T ⟶ C) : T ⟶ Arr C := curry (snd I T ≫ x)
lemma degEdge (x : T ⟶ Arr C) (i : Fin 2) (j : Fin 3)
    (h : (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0)) :
    deg i x ≫ edgeRestriction C j = flat (x ≫ evalAt _ 1 i) := by
  have w : stdSimplex.δ j ≫ stdSimplex.σ.{u+1} i =
      SSet.const (stdSimplex.const 1 i _) := by
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      apply SSet.yonedaEquiv.injective <;> apply stdSimplex.objEquiv.injective <;> decide
  apply uncurry_injective
  rw [degFace,w,flat,uncurry_curry,← end_uncurry]; rfl

def px (a : T ⟶ CC f) := tip a ≫ sectionMap t
def ps (a : T ⟶ CC f) := line a ≫ act (sectionMap t)
def wx (b : T ⟶ CC (wide f)) := (λ_ T).inv ≫ (pin J ▷ T) ≫ line b
def ws (b : T ⟶ CC (wide f)) := cut ((wall J ▷ T) ≫ line b)
def root {J : SSet.{u+1}} (x : T ⟶ Arr C) := snd J T ≫ x
def initLeg (T : SSet.{u+1}) := fst J T ≫ f ≫ sectionMap t

lemma psSides (a : T ⟶ CC f) :
    ps f a ≫ src _ = initLeg f T ∧ ps f a ≫ tgt _ = root (J := J) (px f a) ∧
    ps f a ≫ act (src C) = flat (SSet.const t) := by
  refine ⟨?_,?_,?_⟩
  · rw [ps,src,ev,show line a ≫ evalAt _ 1 0 = _ from (side a).1,Category.assoc]; rfl
  · rw [ps,tgt,ev,show line a ≫ evalAt _ 1 1 = _ from (side a).2,Category.assoc]; rfl
  · rw [ps,(arrSides (line a)).1]
    apply uncurry_injective
    rw [act,uncurry_natural_right,comp_const,flat,uncurry_curry,comp_const]

lemma wxSides (b : T ⟶ CC (wide f)) :
    wx f b ≫ src C = SSet.const t ∧ wx f b ≫ tgt C = tip b := by
  constructor
  · rw [wx,Category.assoc,Category.assoc,(side b).1,whiskerRight_fst_assoc,widePin,
      comp_const,comp_const]
  · rw [wx,Category.assoc,Category.assoc,(side b).2]; rfl

lemma wsSides (b : T ⟶ CC (wide f)) :
    ws f b ≫ src _ = initLeg f T ∧ ws f b ≫ act (src C) = root (J := J) (wx f b) ∧
    ws f b ≫ tgt _ = flat (snd _ _ ≫ tip b) := by
  refine ⟨?_,?_,?_⟩
  · apply uncurry_injective
    rw [ws,src,cutEnd,Category.assoc,show line b ≫ evalAt _ 1 0 = _ from (side b).1,
      whiskerRight_fst_assoc,wideWall,initLeg,uncurry_natural_left]; rfl
  · rw [ws,src,cutAt,← Category.assoc,← comp_whiskerRight,(po J).w,comp_whiskerRight,
      Category.assoc]; rfl
  · apply uncurry_injective
    rw [ws,tgt,cutEnd,Category.assoc,show line b ≫ evalAt _ 1 1 = _ from (side b).2,
      flat,uncurry_curry]; rfl

lemma makeP (x : T ⟶ Arr C) (hx : x ≫ src C = SSet.const t)
    (s : J ⊗ T ⟶ Arr (Arr C)) (a : s ≫ src _ = initLeg f T)
    (b : s ≫ tgt _ = root x) (c : s ≫ act (src C) = flat (SSet.const t)) :
    ∃ d : T ⟶ CC f, px f d = x ∧ ps f d = s := by
  let y : T ⟶ Based.Under t := pack (x ≫ tgt C) x (by rw [comp_const,hx]) (by rw [Category.comp_id])
  obtain ⟨e,l,r⟩ := bundle (f := SSet.const t) (g := 𝟙 C) (s ≫ act (tgt C)) s
    (by rw [c]; apply uncurry_injective; rw [flat,uncurry_curry,act,uncurry_natural_right,
        comp_const,comp_const]) (by rw [act,act,(ihom Δ[1]).map_id,Category.comp_id])
  have u : e ≫ src _ = fst _ _ ≫ f := by
    apply over_ext
    · change (e ≫ evalAt _ 1 0) ≫ Based.forget t = _ ≫ Based.forget t
      rw [← ev,show e ≫ act (Based.forget t) = _ from l,ev,show s ≫ evalAt _ 1 0 = _ from a,
        initLeg,Category.assoc,Category.assoc,(sectionSides t).2,Category.assoc]
    · change (e ≫ evalAt _ 1 0) ≫ sectionMap t = _ ≫ sectionMap t
      rw [← ev,show e ≫ act (sectionMap t) = _ from r,show s ≫ evalAt _ 1 0 = _ from a]; rfl
  have v : e ≫ tgt _ = snd _ _ ≫ y := by
    apply over_ext
    · change (e ≫ evalAt _ 1 1) ≫ Based.forget t = _ ≫ Based.forget t
      rw [← ev,show e ≫ act (Based.forget t) = _ from l,ev,show s ≫ evalAt _ 1 1 = _ from b,
        root,Category.assoc]; rfl
    · change (e ≫ evalAt _ 1 1) ≫ sectionMap t = _ ≫ sectionMap t
      rw [← ev,show e ≫ act (sectionMap t) = _ from r,show s ≫ evalAt _ 1 1 = _ from b]; rfl
  obtain ⟨d,h,k⟩ := build y e u v
  exact ⟨d,by rw [px,h]; rfl, by rw [ps,k]; exact r⟩

def uncut (s : J ⊗ T ⟶ Arr (Arr C)) : (I ⊗ J) ⊗ T ⟶ Arr C :=
  curry ((I ◁ (α_ I J T).hom) ≫ MotMappingPointwise.Family.inter I I (J ⊗ T) ≫ uncurry (uncurry s))

lemma cancelCut (s : J ⊗ T ⟶ Arr (Arr C)) : cut (uncut s) = s := by
  apply uncurry_injective
  apply uncurry_injective
  rw [cut,uncurry_curry,uncurry_curry,uncut,uncurry_curry]; rfl

lemma makeW (x : T ⟶ Arr C) (hx : x ≫ src C = SSet.const t)
    (s : J ⊗ T ⟶ Arr (Arr C)) (a : s ≫ src _ = initLeg f T)
    (b : s ≫ act (src C) = root x) (c : s ≫ tgt _ = flat (snd _ _ ≫ x ≫ tgt C)) :
    ∃ d : T ⟶ CC (wide f), wx f d = x ∧ ws f d = s := by
  let p := (po J).map (tensorRight T)
  have h : (atEnd 0 J ▷ T) ≫ uncut s = (toUnit J ▷ T) ≫ (λ_ T).hom ≫ x := by
    rw [← cutAt,cancelCut,show s ≫ act (evalAt _ 1 0) = _ from b]; rfl
  let e := p.desc _ _ h
  have L : (wall J ▷ T) ≫ e = uncut s := p.inl_desc _ _ _
  have R : (pin J ▷ T) ≫ e = (λ_ T).hom ≫ x := p.inr_desc _ _ _
  have k : e ≫ src C = fst _ _ ≫ wide f := by
    apply p.hom_ext
    · change (wall J ▷ T) ≫ _ = (wall J ▷ T) ≫ _
      rw [← Category.assoc,L,whiskerRight_fst_assoc,wideWall]
      apply (cancel_epi (α_ I J T).inv).mp
      rw [src,← cutEnd,cancelCut,show s ≫ evalAt _ 1 0 = _ from a,initLeg,uncurry_natural_left]; rfl
    · change (pin J ▷ T) ≫ _ = (pin J ▷ T) ≫ _
      rw [← Category.assoc,R,Category.assoc,hx,comp_const,whiskerRight_fst_assoc,widePin,comp_const]
  have r : e ≫ tgt C = snd _ _ ≫ x ≫ tgt C := by
    apply p.hom_ext
    · change (wall J ▷ T) ≫ _ = (wall J ▷ T) ≫ _
      rw [← Category.assoc,L]
      apply (cancel_epi (α_ I J T).inv).mp
      rw [tgt,← cutEnd,cancelCut,show s ≫ evalAt _ 1 1 = _ from c,flat,uncurry_curry]; rfl
    · change (pin J ▷ T) ≫ _ = (pin J ▷ T) ≫ _
      rw [← Category.assoc,R]; rfl
  obtain ⟨d,_,y⟩ := build _ e k r
  exact ⟨d,by rw [wx,y,R,Iso.inv_hom_id_assoc],by rw [ws,y,L,cancelCut]⟩

lemma extP {a b : T ⟶ CC f} (x : px f a = px f b) (s : ps f a = ps f b) : a = b := by
  apply coneExt
  · apply over_ext _ x
    exact (bounds (tip a)).2.symm.trans ((congrArg (· ≫ tgt C) x).trans (bounds (tip b)).2)
  · apply arrExt _ s
    have h := (arrSides (line a)).2.symm.trans
      ((congrArg (· ≫ act (tgt C)) s).trans (arrSides (line b)).2)
    unfold act at h
    rw [(ihom Δ[1]).map_id,Category.comp_id,Category.comp_id] at h
    exact h

lemma extW {a b : T ⟶ CC (wide f)} (x : wx f a = wx f b) (s : ws f a = ws f b) : a = b := by
  apply coneExt
  · rw [← (wxSides f a).2,x,(wxSides f b).2]
  · apply ((po J).map (tensorRight T)).hom_ext
    · have k (w : (I ⊗ J) ⊗ T ⟶ Arr C) : uncut (cut w) = w := by
        apply uncurry_injective
        rw [uncut,uncurry_curry,cut,uncurry_curry,uncurry_curry]; rfl
      exact (k _).symm.trans ((congrArg uncut s).trans (k _))
    · exact (cancel_epi (λ_ T).inv).mp x

lemma pxPre (a : T ⟶ CC f) (i : U ⟶ T) : px f (i ≫ a) = i ≫ px f a := rfl
lemma psPre (a : T ⟶ CC f) (i : U ⟶ T) : ps f (i ≫ a) = (J ◁ i) ≫ ps f a := by
  rw [ps,preLine,Category.assoc]; rfl
lemma wxPre (a : T ⟶ CC (wide f)) (i : U ⟶ T) : wx f (i ≫ a) = i ≫ wx f a := by
  rw [wx,preLine]; rfl
lemma wsPre (a : T ⟶ CC (wide f)) (i : U ⟶ T) : ws f (i ≫ a) = (J ◁ i) ≫ ws f a := by
  apply uncurry_injective
  apply uncurry_injective
  rw [ws,ws,uncurry_natural_left,uncurry_natural_left,cut,cut,uncurry_curry,uncurry_curry,
    uncurry_curry,uncurry_curry,preLine,uncurry_natural_left,uncurry_natural_left,uncurry_natural_left]
  rfl

lemma degPre (x : T ⟶ Arr C) (i : U ⟶ T) (k : Fin 2) : deg k (i ≫ x) = i ≫ deg k x := by
  apply uncurry_injective
  rw [deg,uncurry_curry,uncurry_natural_left,uncurry_natural_left,deg,uncurry_curry]; rfl

/-- Faces 1 and 2 encode the two conventions for a homotopy from the
section to the diagonal. Faces 0 and 3 are degeneracies of the section. -/
structure Match (a : T ⟶ CC f) (b : T ⟶ CC (wide f)) (z : J ⊗ T ⟶ cube C) : Prop where
  pt : px f a = wx f b
  low : tri (ps f a) 0 = tri (ws f b) 0
  z0 : z ≫ face 0 C = deg 1 (root (px f a))
  z1 : z ≫ face 1 C = tri (ws f b) 1
  z2 : z ≫ face 2 C = tri (ps f a) 1
  z3 : z ≫ face 3 C = deg 0 (root (px f a))

variable {f}
lemma rootPre (x : T ⟶ Arr C) (i : U ⟶ T) :
    root (J := J) (i ≫ x) = (J ◁ i) ≫ root x := rfl

lemma Match.pull {a : T ⟶ CC f} {b : T ⟶ CC (wide f)} {z : J ⊗ T ⟶ cube C}
    (h : Match f a b z) (i : U ⟶ T) : Match f (i ≫ a) (i ≫ b) ((J ◁ i) ≫ z) := by
  constructor <;> simp only [pxPre,psPre,wxPre,wsPre,rootPre,degPre,triPre,Category.assoc,
    h.z0,h.z1,h.z2,h.z3,h.pt,h.low]

lemma monoJ (i : U ⟶ T) [Mono i] : Mono (J ◁ i) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  intro x y e
  exact Prod.ext (congrArg (fun z : (J ⊗ T).obj m => z.1) e)
    ((mono_iff_injective (i.app m)).mp inferInstance (congrArg (fun z : (J ⊗ T).obj m => z.2) e))

variable [C.Quasicategory]
lemma toWide (i : U ⟶ T) [Mono i] (a : T ⟶ CC f)
    (b : U ⟶ CC (wide f)) (y : J ⊗ U ⟶ cube C) (h : Match f (i ≫ a) b y) :
    ∃ d z, Match f a d z ∧ i ≫ d = b ∧ (J ◁ i) ≫ z = y := by
  have := monoJ (J := J) i
  let x := root (J := J) (px f a)
  have xs : x ≫ src C = SSet.const t := by
    unfold x root px
    rw [Category.assoc,(bounds (tip a)).1,comp_const]
  obtain ⟨u,v,w⟩ := psSides f a
  obtain ⟨z,z0,z2,z3,iz⟩ := fill31 (J ◁ i) (deg 1 x) (tri (ps f a) 1) (deg 0 x)
    (by rw [degId 1 x 1 (by decide),top,v])
    (by rw [degId 1 x 2 (by decide),degId 0 x 0 (by decide)])
    (by rw [left,w,degEdge _ _ _ (by decide),show x ≫ evalAt _ 1 0 = _ from xs])
    y (by rw [h.z0,pxPre,rootPre,degPre]) (by rw [h.z2,psPre,triPre])
    (by rw [h.z3,pxPre,rootPre,degPre])
  obtain ⟨s,l,r⟩ := Square.glue (tri (ps f a) 0) (z ≫ face 1 C)
    (by rw [seam,← z2]; exact faces z 1 1 (by decide))
  obtain ⟨d,dx,ds⟩ := makeW f (px f a) (bounds (tip a)).1 s
    (by rw [← bottom,l,bottom,u])
    (by rw [← left,r,← show (z ≫ face 3 C) ≫ edgeRestriction C 1 =
        (z ≫ face 1 C) ≫ edgeRestriction C 2 from faces z 1 2 (by decide),z3,degId 0 x 1 (by decide)])
    (by rw [← top,r,show (z ≫ face 1 C) ≫ edgeRestriction C 0 =
        (z ≫ face 0 C) ≫ edgeRestriction C 0 from faces z 0 0 (by decide),z0,
        degEdge _ _ _ (by decide)]; rfl)
  refine ⟨d,z,⟨dx.symm,by rw [ds,l],z0,by rw [ds,r],z2,z3⟩,?_,iz⟩
  apply extW f
  · rw [wxPre,dx,← h.pt,pxPre]
  · rw [wsPre,ds]
    apply Square.ext
    · rw [triPre,l,← h.low,psPre,triPre]
    · rw [triPre,r,← Category.assoc,iz,h.z1]

lemma toPoint (i : U ⟶ T) [Mono i] (b : T ⟶ CC (wide f))
    (a : U ⟶ CC f) (y : J ⊗ U ⟶ cube C) (h : Match f a (i ≫ b) y) :
    ∃ d z, Match f d b z ∧ i ≫ d = a ∧ (J ◁ i) ≫ z = y := by
  have := monoJ (J := J) i
  let x := root (J := J) (wx f b)
  have xs : x ≫ src C = SSet.const t := by
    unfold x root
    rw [Category.assoc,(wxSides f b).1,comp_const]
  have xt : x ≫ tgt C = snd _ _ ≫ tip b := by
    unfold x root
    rw [Category.assoc,(wxSides f b).2]
  obtain ⟨u,v,w⟩ := wsSides f b
  obtain ⟨z,z0,z1,z3,iz⟩ := fill32 (J ◁ i) (deg 1 x) (tri (ws f b) 1) (deg 0 x)
    (by rw [degEdge _ _ _ (by decide),show x ≫ evalAt _ 1 1 = _ from xt,top,w])
    (by rw [degId 1 x 2 (by decide),degId 0 x 0 (by decide)])
    (by rw [left,v,degId 0 x 1 (by decide)])
    y (by rw [h.z0,h.pt,wxPre,rootPre,degPre]) (by rw [h.z1,wsPre,triPre])
    (by rw [h.z3,h.pt,wxPre,rootPre,degPre])
  obtain ⟨s,l,r⟩ := Square.glue (tri (ws f b) 0) (z ≫ face 2 C)
    (by rw [seam,← z1]; exact (faces z 1 1 (by decide)).symm)
  obtain ⟨d,dx,ds⟩ := makeP f (wx f b) (wxSides f b).1 s
    (by rw [← bottom,l,bottom,u])
    (by rw [← top,r,show (z ≫ face 2 C) ≫ edgeRestriction C 0 =
        (z ≫ face 0 C) ≫ edgeRestriction C 1 from faces z 0 1 (by decide),z0,degId 1 x 1 (by decide)])
    (by rw [← left,r,← show (z ≫ face 3 C) ≫ edgeRestriction C 2 =
        (z ≫ face 2 C) ≫ edgeRestriction C 2 from faces z 2 2 (by decide),z3,
        degEdge _ _ _ (by decide),show x ≫ evalAt _ 1 0 = _ from xs])
  refine ⟨d,z,⟨dx,by rw [ds,l],by rw [dx]; exact z0,z1,by rw [ds,r],by rw [dx]; exact z3⟩,?_,iz⟩
  apply extP f
  · rw [pxPre,dx,h.pt,wxPre]
  · rw [psPre,ds]
    apply Square.ext
    · rw [triPre,l,h.low,wsPre,triPre]
    · rw [triPre,r,← Category.assoc,iz,h.z2]


open MotCompact.Forward (turn back turned turnPre turnPost start finish turnInj)
open Subcomplex.unionProd

/-- To reflect initiality it suffices to extend the boundary in the source
whenever its image extends. No compatibility of the two extensions is needed. -/
lemma reflect {A B : SSet.{u+1}} (F : A ⟶ B)
    (liftBack : ∀ {U T : SSet.{u+1}} (i : U ⟶ T) [Mono i] (a : U ⟶ A) (b : T ⟶ B),
      a ≫ F = i ≫ b → ∃ d, i ≫ d = a)
    (x : Vertex A) (h : ∀ y, Contractible (mappingSpace (F.app _ x) y)) :
    ∀ y, Contractible (mappingSpace x y) := by
  intro y n e
  let U := ∂Δ[n]
  let a := e ≫ forgetEndpoints x y
  obtain ⟨z,l,r⟩ := MotCompact.Forward.join U (SSet.const x) (SSet.const y) (turn a)
    (by rw [MotCompact.Forward.start,comp_const]; exact (mem e).1)
    (by rw [MotCompact.Forward.finish,comp_const]; exact (mem e).2)
  obtain ⟨d,s,t,k⟩ := extendFixed (h (F.app _ y)) (a ≫ act F)
    (by rw [src,ev,show a ≫ evalAt _ 1 0 = _ from (mem e).1,const_comp])
    (by rw [tgt,ev,show a ≫ evalAt _ 1 1 = _ from (mem e).2,const_comp])
  have w : z ≫ F = (U.unionProd ∂Δ[1]).ι ≫ turn d := by
    apply (isPushout U ∂Δ[1]).hom_ext
    · rw [← Category.assoc,l,ι₁_ι_assoc]
      apply MotKan.both_ext
      · change SSet.const x ≫ F = ι₀ ≫ turn d
        rw [const_comp,MotCompact.Forward.start,s]
      · change SSet.const y ≫ F = ι₁ ≫ turn d
        rw [const_comp,MotCompact.Forward.finish,t]
    · rw [← Category.assoc,r,ι₂_ι_assoc,← turnPost,← turnPre,k]
  obtain ⟨g,hg⟩ := liftBack _ z _ w
  have v : (Δ[n] ◁ ∂Δ[1].ι) ≫ g = MotKan.both (SSet.const x) (SSet.const y) := by
    rw [← l,← hg,ι₁_ι_assoc]
  have gs : back g ≫ src _ = SSet.const x := by
    rw [← MotCompact.Forward.start,turned]
    exact congrArg (MotKan.ins _ 0 ≫ ·) v
  have gt : back g ≫ tgt _ = SSet.const y := by
    rw [← MotCompact.Forward.finish,turned]
    exact congrArg (MotKan.ins _ 1 ≫ ·) v
  refine ⟨restrictTo (back g) gs gt,mapExt ?_⟩
  change U.ι ≫ back g = a
  apply turnInj
  rw [turnPre,turned,← r,← hg,ι₂_ι_assoc]

lemma transfer (b : Vertex (CC (wide f))) (hb : IsColimit _ b) : ∃ a, IsColimit f a := by
  let m : one ⟶ CC (wide f) := SSet.const b
  let U : one.Subcomplex := ⊥
  have e : Limits.IsInitial (U : SSet) := Subcomplex.isInitialBot
  have j : Limits.IsInitial (J ⊗ (U : SSet)) := e.isInitialObj (tensorLeft J) _
  obtain ⟨a,z,h,_,_⟩ := toPoint U.ι m (e.to _) (j.to _)
    ⟨e.hom_ext _ _,j.hom_ext _ _,j.hom_ext _ _,j.hom_ext _ _,j.hom_ext _ _,j.hom_ext _ _⟩
  have : Mono a := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    exact fun _ _ _ => Subsingleton.elim (α := PUnit) _ _
  obtain ⟨F,w,k,l,_⟩ := toWide a (𝟙 _) m z h
  refine ⟨a.app _ PUnit.unit,reflect F ?_ _ ?_⟩
  · intro V W i _ x y xy
    have p := k.pull x
    rw [Category.comp_id,xy] at p
    obtain ⟨d,_,_,hd,_⟩ := toPoint i y x _ p
    exact ⟨d,hd⟩
  · have q : F.app _ (a.app _ PUnit.unit) = b :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app l _) PUnit.unit).trans (constVertex b _)
    rw [q]
    exact hb

lemma smallK (h : Small.{u} J.N) : Small.{u} (K J).N := by
  have lev (m : SimplexCategoryᵒᵖ) : Small.{u} ((K J).obj m) := by
    have := MotMappingExistence.smallLevels h m
    have : Small.{u} (I.obj m) := small_of_injective stdSimplex.objEquiv.injective
    have : Small.{u} ((I ⊗ J).obj m) := inferInstanceAs (Small.{u} (I.obj m × J.obj m))
    have : Small.{u} (one.obj m) := inferInstanceAs (Small.{u} PUnit.{u+2})
    apply small_of_surjective (f := Sum.elim ((wall J).app m) ((pin J).app m))
    intro x
    rcases Limits.Types.eq_or_eq_of_isPushout ((po J).map ((evaluation _ _).obj m)) x with
      ⟨w,rfl⟩ | ⟨w,rfl⟩
    · exact ⟨Sum.inl w,rfl⟩
    · exact ⟨Sum.inr w,rfl⟩
  apply small_of_injective (f := fun a : (K J).N => (⟨a.dim,a.simplex⟩ : Σ n : ℕ, (K J) _⦋n⦌))
  intro a b e
  obtain ⟨a,p,rfl⟩ := SSet.N.mk'_surjective a
  obtain ⟨b,q,rfl⟩ := SSet.N.mk'_surjective b
  cases a; cases b; cases e; rfl

theorem basedColimits (hc : HasSmallColimits.{u+1,u} C) (t : Vertex C) :
    HasSmallColimits.{u+1,u} (Based.Under t) := by
  intro J h f
  obtain ⟨b,hb⟩ := hc _ (smallK h) (wide f)
  exact transfer b hb

open MotMappingPointwise.Border
/-- Replace the target of g along a vertical equivalence, keeping the
prescribed restriction and the entire projection to B fixed. -/
lemma adjust {A B : SSet.{u+1}} [A.Quasicategory] [B.Quasicategory]
    (p : A ⟶ B) [InnerFibration p] (i : U ⟶ T) [Mono i]
    (g e : T ⟶ Arr A) (h : Good ((flip T A 1).symm e))
    (k : g ≫ tgt A = e ≫ tgt A)
    (u : i ≫ e = i ≫ flat (g ≫ tgt A))
    (v : e ≫ act p = flat (g ≫ tgt A) ≫ act p) :
    ∃ d : T ⟶ Arr A, d ≫ src A = g ≫ src A ∧ d ≫ tgt A = e ≫ src A ∧
      i ≫ d = i ≫ g ∧ d ≫ act p = g ≫ act p := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom i p
  let π : Mapping T A ⟶ q.pt := q.π
  have : InnerFibration π := innerFibration_pullbackObjObjπ q
  have : q.pt.Quasicategory := relInner i p q
  have pf : π ≫ q.fst = (pre i).app A := q.π_fst
  have ps : π ≫ q.snd = (ihom T).map p := q.π_snd
  have eq (a b : T ⟶ Arr A) :
      π.app _ ((flip T A 1).symm a) = π.app _ ((flip T A 1).symm b) ↔
      i ≫ a = i ≫ b ∧ a ≫ act p = b ≫ act p := by
    rw [← SSet.yonedaEquiv.symm.injective.eq_iff,← yonedaEquiv_symm_comp,← yonedaEquiv_symm_comp]
    have ef : ∀ x y : Δ[1] ⟶ q.pt, x = y ↔ x ≫ q.fst = y ≫ q.fst ∧ x ≫ q.snd = y ≫ q.snd :=
      fun _ _ => ⟨by rintro rfl; exact ⟨rfl,rfl⟩,fun z => q.isPullback.hom_ext z.1 z.2⟩
    rw [ef,Category.assoc,Category.assoc,pf,Category.assoc,Category.assoc,ps]
    have eq1 (a : T ⟶ Arr A) : SSet.yonedaEquiv.symm ((flip T A 1).symm a) ≫ (pre i).app A =
        SSet.yonedaEquiv.symm ((flip U A 1).symm (i ≫ a)) :=
      (yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm (pre_flip i a))
    have eq2 (a : T ⟶ Arr A) : SSet.yonedaEquiv.symm ((flip T A 1).symm a) ≫ (ihom T).map p =
        SSet.yonedaEquiv.symm ((flip T B 1).symm (a ≫ act p)) :=
      (yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm (flip_map a p).symm)
    exact and_congr ((congrArg₂ Eq (eq1 a) (eq1 b)).to_iff.trans (SSet.yonedaEquiv.symm.injective.eq_iff.trans (flip U A 1).symm.injective.eq_iff))
      ((congrArg₂ Eq (eq2 a) (eq2 b)).to_iff.trans (SSet.yonedaEquiv.symm.injective.eq_iff.trans (flip T B 1).symm.injective.eq_iff))
  let z := (flip T A 2).symm (deg 1 g)
  obtain ⟨r,l,m,n⟩ := relativeRight π ((flip T A 1).symm e) ((flip T A 1).symm g)
    h ((endpoint_iff _ _ 0 0).mpr k) (π.app _ z)
    (by unfold z; rw [← δ_naturality_apply,face_flip,degEdge _ _ _ (by decide),eq]
        exact ⟨u.symm,v.symm⟩)
    (by unfold z; rw [← δ_naturality_apply,face_flip,degId _ _ _ (by decide)])
  let a := flip T A 2 r
  have b (j : Fin 3) : (flip T A 1).symm (a ≫ edgeRestriction A j) = (Mapping T A).δ j r := by
    rw [← face_flip]; simp [a]
  have l' : a ≫ edgeRestriction A 0 = e := (flip T A 1).symm.injective ((b 0).trans l)
  have m' : a ≫ edgeRestriction A 1 = g := (flip T A 1).symm.injective ((b 1).trans m)
  refine ⟨a ≫ edgeRestriction A 2,by rw [← (faceEnds a).1,m'],by rw [(faceEnds a).2.2,l'],?_⟩
  rw [← eq,b,δ_naturality_apply,n,← δ_naturality_apply]
  unfold z
  rw [face_flip,degId _ _ _ (by decide)]


lemma overGood (e : T ⟶ Arr (Based.Under t)) (x : T ⟶ C)
    (h : e ≫ act (Based.forget t) = flat x) :
    Good ((flip T (Based.Under t) 1).symm e) := by
  have : (Based.Under t).Quasicategory := pathsQuasi _ _
  apply detect
  intro j
  apply pathsGood
  change Good ((Based.forget t).app _ (((evaluate _ j).app _ ((flip T _ 1).symm e))))
  have w : evaluate (Based.Under t) j ≫ Based.forget t =
      (ihom T).map (Based.forget t) ≫ evaluate C j := by
    rw [← MotMappingPointwise.Family.atK ,← Category.id_comp ((ihom T).map (Based.forget t)),uncurry_natural_right]
    have h0 := MotMappingPointwise.Family.atK j (𝟙 (Mapping T (Based.Under t)))
    rw [Category.id_comp] at h0
    rw [← h0,Category.assoc]
  change Good (((evaluate _ j ≫ Based.forget t).app _) _)
  rw [w,NatTrans.comp_app,ConcreteCategory.comp_apply,← flip_map,
    show e ≫ (ihom Δ[1]).map (Based.forget t) = _ from h,eval_flip]
  change Good (readSimplex (SSet.const ((still x).app _ j)))
  rw [stillVertex]
  have k : SSet.const (X := pt) (frozen Δ[1] (x.app _ j)) = ident (x.app _ j) := by
    apply uncurry_injective
    rw [frozenEq,ident,uncurry_curry]
  rw [k,readIdent]
  exact goodConstant _ _

lemma forward (i : U ⟶ T) [Mono i] (x : T ⟶ Based.Under t)
    (g : T ⟶ Arr C) (w : U ⟶ Arr (Based.Under t))
    (s : g ≫ src C = x ≫ Based.forget t) (l : w ≫ src _ = i ≫ x)
    (r : w ≫ act (Based.forget t) = i ≫ g) :
    ∃ d : T ⟶ Arr (Based.Under t), d ≫ src _ = x ∧ i ≫ d = w ∧ d ≫ act (Based.forget t) = g := by
  obtain ⟨a,b,c,d,e⟩ := fillCol i g t (𝟙 C) (x ≫ sectionMap t) (w ≫ act (sectionMap t))
    (by rw [src,ev,comp_const]; exact (bounds x).1)
    (by rw [src,ev,Category.comp_id]; exact (bounds x).2.trans s.symm)
    (by rw [src,ev,show w ≫ evalAt _ 1 0 = _ from l,Category.assoc])
    (by rw [(arrSides w).1,show w ≫ act (base _ _) = _ from r,Category.assoc])
    (by rw [(arrSides w).2,show w ≫ act (base _ _) = _ from r,Category.assoc])
  obtain ⟨v,m,n⟩ := bundle g a b c
  refine ⟨v,?_,arrExt (by rw [Category.assoc,m]; exact r.symm)
    (by rw [Category.assoc,n]; exact e),m⟩
  apply over_ext
  · exact (ev v (base _ _) 0).symm.trans ((congrArg (· ≫ src C) m).trans s)
  · exact (ev v (leg _ _) 0).symm.trans ((congrArg (· ≫ src _) n).trans d)

abbrev S := Motivic.Span.{u}
abbrev insS (T : SSet.{u+1}) : T ⟶ S ⊗ T := MotMappingPointwise.Family.insert (MotKan.origin 1) T

def motion (T : SSet.{u+1}) : (S ⊗ T) ⊗ I ⟶ S ⊗ T :=
  ((α_ _ _ _).hom ≫ (_ ◁ (β_ _ _).hom) ≫ (α_ _ _ _).inv) ≫ (MotKan.contractHorn 1 ▷ T)

lemma motionZero : ι₀ ≫ motion T = snd _ _ ≫ insS T := by
  change (ι₀ ▷ T) ≫ (MotKan.contractHorn 1 ▷ T) = _
  rw [← comp_whiskerRight,MotKan.contractZero]; rfl

lemma motionOne : ι₁ ≫ motion T = 𝟙 _ := by
  change (ι₁ ▷ T) ≫ (MotKan.contractHorn 1 ▷ T) = _
  rw [← comp_whiskerRight,MotKan.contractOne,id_whiskerRight]

lemma correct (i : U ⟶ T) [Mono i] (g : S ⊗ T ⟶ Arr (Based.Under t))
    (x : U ⟶ Based.Under t) (y : T ⟶ C)
    (w : (S ◁ i) ≫ g ≫ tgt _ = snd _ _ ≫ x)
    (k : (g ≫ tgt _) ≫ Based.forget t = snd _ _ ≫ y) :
    ∃ d : S ⊗ T ⟶ Arr (Based.Under t), d ≫ src _ = g ≫ src _ ∧
      d ≫ tgt _ = snd _ _ ≫ insS T ≫ g ≫ tgt _ ∧ (S ◁ i) ≫ d = (S ◁ i) ≫ g ∧
      d ≫ act (Based.forget t) = g ≫ act (Based.forget t) := by
  let e := back (motion T ≫ g ≫ tgt _)
  have r : g ≫ tgt _ = e ≫ tgt _ := by
    unfold e
    rw [← MotCompact.Forward.finish (back _),turned,← Category.assoc,motionOne,Category.id_comp]
  have l : e ≫ src _ = snd _ _ ≫ insS T ≫ g ≫ tgt _ := by
    unfold e
    rw [← MotCompact.Forward.start,turned,← Category.assoc,motionZero,Category.assoc]
  have b : (S ◁ i) ≫ e = (S ◁ i) ≫ flat (g ≫ tgt _) := by
    apply turnInj
    unfold e
    rw [turnPre,turned,turnPre,turn,flat,uncurry_curry]
    change motion U ≫ (S ◁ i) ≫ g ≫ tgt _ = fst _ _ ≫ (S ◁ i) ≫ g ≫ tgt _
    rw [w]; rfl
  have v : e ≫ act (Based.forget t) = flat (snd _ _ ≫ y) := by
    apply turnInj
    unfold e
    rw [turnPost,turned,Category.assoc,k,turn,flat,uncurry_curry]; rfl
  have : (Based.Under t).Quasicategory := pathsQuasi _ _
  have : InnerFibration (Based.forget t) := by
    have := endsInner C
    exact Dec.baseInner _ _
  have := monoJ (J := S) i
  obtain ⟨d,ds,dt,a,p⟩ := adjust (Based.forget t) (S ◁ i) g e (overGood e _ v) r b
    (by rw [v]; exact (show still (snd _ _ ≫ y) = still (g ≫ tgt _) ≫ act (Based.forget t) by
          rw [stillPost,k]))
  exact ⟨d,ds,dt.trans l,a,p⟩

lemma liftSpan (f : S ⟶ Based.Under t) (i : U ⟶ T) [Mono i]
    (a : U ⟶ CC f) (b : T ⟶ CC (f ≫ Based.forget t))
    (e : a ≫ pushCC f (Based.forget t) = i ≫ b) :
    ∃ d : T ⟶ CC f, i ≫ d = a ∧ d ≫ pushCC f (Based.forget t) = b := by
  have := monoJ (J := S) i
  have h : line a ≫ act (Based.forget t) = (S ◁ i) ≫ line b := by
    rw [← mapLine,e,preLine]
  obtain ⟨g,s,r,k⟩ := forward (S ◁ i) (fst S T ≫ f) (line b) (line a)
    (by rw [(side b).1,Category.assoc]) (by rw [(side a).1]; rfl) h
  have v : (g ≫ tgt _) ≫ Based.forget t = snd _ _ ≫ tip b := by
    rw [tgt,← ev,k]; exact (side b).2
  obtain ⟨d,l,m,p,q⟩ := correct i g (tip a) (tip b)
    (by rw [← Category.assoc,r,(side a).2]) v
  obtain ⟨z,x,y⟩ := build _ d (l.trans s) m
  refine ⟨z,coneExt ?_ (by rw [preLine,y,p,r]),coneExt ?_ (by rw [mapLine,y,q,k])⟩
  · change i ≫ tip z = _
    rw [x]
    change insS U ≫ (S ◁ i) ≫ g ≫ tgt _ = _
    rw [← Category.assoc (S ◁ i),r,(side a).2]; rfl
  · change tip z ≫ Based.forget t = _
    rw [x,Category.assoc,v]; rfl

lemma preserveSpan (f : S ⟶ Based.Under t) (c : Vertex (CC f)) (hc : IsColimit f c) :
    ∃ d, Diagram.imageCocone (Based.forget t) f c d ∧ IsColimit _ d := by
  apply (imageCocone_iff f (Based.forget t) c).mpr
  let F := pushCC f (Based.forget t)
  let i : one ⟶ CC (f ≫ Based.forget t) := SSet.const (F.app _ c)
  have : Mono i := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    exact fun _ _ _ => Subsingleton.elim (α := PUnit) _ _
  obtain ⟨G,l,r⟩ := liftSpan f i (SSet.const c) (𝟙 _) (by rw [const_comp,Category.comp_id])
  refine reflect G ?_ (F.app _ c) ?_
  · intro U T j _ a b w
    exact ⟨b ≫ F,by unfold F; rw [← Category.assoc,← w,Category.assoc,r,Category.comp_id]⟩
  · have h : G.app _ (F.app _ c) = c := by
      have a : G.app (op ⦋0⦌) (i.app (op ⦋0⦌) PUnit.unit) = (SSet.const (X := one) c).app (op ⦋0⦌) PUnit.unit :=
        ConcreteCategory.congr_hom (NatTrans.congr_app l (op ⦋0⦌)) PUnit.unit
      unfold i at a
      rwa [constVertex,constVertex] at a
    rw [h]
    exact hc

theorem colimits : Specs.GeoVolumeTwo.MotSmashColimits.colimits.{u} := by
  intro k _ M t _
  obtain ⟨⟨κ,hκ⟩,hc⟩ := M.ambient.1
  have : (Motivic.P k).Quasicategory := hκ.1
  exact ⟨basedColimits hc t,fun f c h => preserveSpan f c h⟩

end GeoVolumeTwo.MotSmashColimits
