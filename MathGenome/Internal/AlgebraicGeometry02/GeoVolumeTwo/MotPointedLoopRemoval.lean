import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedLoopRemoval
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingPointwise
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaClassifierLocal
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.Based.Generation.Fat
open GeoVolumeTwo Mot MappingCore MappingUniversal MotMappingCore MotMappingCore.Pointwise Comparison SSet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open MotMappingPointwise
variable {A B C D T U J K : SSet.{u+1}}

/-- A trivial fibration allows a specified family of arrows to be lifted
with both endpoints and its restriction to a subcomplex prescribed. -/
lemma liftArrows (p : A ⟶ B) (hp : Kan.Trivial p) (S : T.Subcomplex)
    (a : (S : SSet) ⟶ Arr A) (f g : T ⟶ A) (b : T ⟶ Arr B)
    (s : a ≫ src _ = S.ι ≫ f) (t : a ≫ tgt _ = S.ι ≫ g)
    (l : b ≫ src _ = f ≫ p) (r : b ≫ tgt _ = g ≫ p)
    (w : a ≫ act p = S.ι ≫ b) :
    ∃ d : T ⟶ Arr A, d ≫ src _ = f ∧ d ≫ tgt _ = g ∧ S.ι ≫ d = a ∧ d ≫ act p = b := by
  let P := (∂Δ[1]).unionProd S
  let E := (β_ _ _).hom ≫ MotKan.both f g
  have h : (∂Δ[1].ι ▷ (S : SSet)) ≫ uncurry a = (∂Δ[1] : SSet) ◁ S.ι ≫ E := by
    apply (cancel_epi (β_ (S : SSet) (∂Δ[1] : SSet)).hom).mp
    apply MotKan.both_ext
    · exact (end_uncurry a 0).trans s
    · exact (end_uncurry a 1).trans t
  obtain ⟨z,hz,kz⟩ := (Subcomplex.unionProd.isPushout ∂Δ[1] S).exists_desc _ _ h
  have : HasLiftingProperty P.ι p := hp _ (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq z P.ι p (uncurry b) := by
    constructor
    apply (Subcomplex.unionProd.isPushout ∂Δ[1] S).hom_ext
    · rw [← Category.assoc,hz,Subcomplex.unionProd.ι₁_ι_assoc,← uncurry_natural_right]
      exact (congrArg uncurry w).trans (uncurry_natural_left _ _)
    rw [← Category.assoc,kz,Subcomplex.unionProd.ι₂_ι_assoc]
    apply (cancel_epi (β_ T (∂Δ[1] : SSet)).hom).mp
    apply MotKan.both_ext
    · exact ((end_uncurry b 0).trans l).symm
    · exact ((end_uncurry b 1).trans r).symm
  have il := sq.fac_left
  change (∂Δ[1].unionProd S).ι ≫ sq.lift = z at il
  rw [← il,Subcomplex.unionProd.ι₁_ι_assoc] at hz
  rw [← il,Subcomplex.unionProd.ι₂_ι_assoc] at kz
  refine ⟨curry sq.lift,?_,?_,?_,?_⟩
  · rw [src,← end_uncurry,uncurry_curry]
    exact congrArg ((MotKan.ins T 0 ≫ (β_ _ _).hom) ≫ ·) kz
  · rw [tgt,← end_uncurry,uncurry_curry]
    exact congrArg ((MotKan.ins T 1 ≫ (β_ _ _).hom) ≫ ·) kz
  · exact uncurry_injective (by rw [uncurry_natural_left,uncurry_curry,hz])
  · exact uncurry_injective (by rw [act,uncurry_natural_right,uncurry_curry,sq.fac_right])

lemma initialLift (p : A ⟶ B) (hp : Kan.Trivial p) {x : Vertex A}
    (h : Initial (p.app _ x)) : Initial x := by
  intro y n a
  let e := (a ≫ forgetEndpoints _ _) ≫ act p
  have es : e ≫ src B = SSet.const (p.app _ x) := by
    unfold e; rw [src,ev,(mem a).1,const_comp]
  have et : e ≫ tgt B = SSet.const (p.app _ y) := by
    unfold e; rw [tgt,ev,(mem a).2,const_comp]
  obtain ⟨b,l,r,k⟩ := extendFixed (h (p.app _ y)) e es et
  obtain ⟨d,ds,dt,m,_⟩ := liftArrows p hp ∂Δ[n] (a ≫ forgetEndpoints _ _)
    (SSet.const x) (SSet.const y) b (by rw [comp_const,(mem a).1])
    (by rw [comp_const,(mem a).2]) (by rw [const_comp,l]) (by rw [const_comp,r]) k.symm
  exact ⟨restrictTo d ds dt,mapExt m⟩

lemma initialDown (p : A ⟶ B) (hp : Kan.Trivial p) {x : Vertex A}
    (h : Initial x) : Initial (p.app _ x) := by
  have : HasLiftingProperty (SSet.const (X := pt) (p.app _ x)) p :=
    hp _ (show Mono _ by constructor; intros; exact SemiCartesianMonoidalCategory.toUnit_unique _ _)
  have sq : CommSq (SSet.const (X := pt) x) (SSet.const (p.app _ x)) p (𝟙 B) :=
    ⟨by rw [const_comp,Category.comp_id]⟩
  intro y n a
  let f := a ≫ forgetEndpoints _ _
  have s : f ≫ act sq.lift ≫ src A = SSet.const x := by
    rw [← Category.assoc,src,ev,show f ≫ evalAt B 1 0 = _ from (mem a).1]
    have w := sq.fac_left
    rw [const_comp] at w
    rw [const_comp,← comp_const (toUnit _) (sq.lift.app _ (p.app _ x)),w,comp_const]
  have t : (f ≫ act sq.lift) ≫ tgt A = SSet.const (sq.lift.app _ y) := by
    rw [tgt,ev,show f ≫ evalAt B 1 1 = _ from (mem a).2,const_comp]
  obtain ⟨b,l,r,k⟩ := extendFixed (h (sq.lift.app _ y)) (f ≫ act sq.lift)
    ((Category.assoc ..).trans s) t
  refine ⟨restrictTo (b ≫ act p) (by rw [src,ev,l,const_comp])
    (by rw [tgt,ev,r,← const_comp,Category.assoc,sq.fac_right,Category.comp_id]),mapExt ?_⟩
  change ∂Δ[n].ι ≫ b ≫ act p = f
  rw [← Category.assoc,k,Category.assoc,act,act,← CategoryTheory.Functor.map_comp,
    sq.fac_right,CategoryTheory.Functor.map_id,Category.comp_id]

open MotMappingPointwise Border
abbrev tip (f : J ⟶ C) := base (fixedDiagram f) (diagonal J C)
def arm {f : J ⟶ C} (a : T ⟶ cocones f) : J ⊗ T ⟶ Arr C :=
  Border.swap (a ≫ leg _ _)

lemma armPre {f : J ⟶ C} (a : T ⟶ cocones f) (i : U ⟶ T) :
    arm (i ≫ a) = (J ◁ i) ≫ arm a := by rw [arm,Category.assoc,swapLeft]; rfl

lemma armEnds {f : J ⟶ C} (a : T ⟶ cocones f) :
    arm a ≫ src C = fst _ _ ≫ f ∧ arm a ≫ tgt C = snd _ _ ≫ a ≫ tip f := by
  unfold arm
  constructor
  · rw [src,swapEnd,(endsOf a).1]
    unfold fixedDiagram Mot.name
    rw [uncurry_natural_left,uncurry_natural_left,uncurry_curry]; rfl
  · rw [tgt,swapEnd,(endsOf a).2]
    change uncurry ((a ≫ tip f) ≫ Mot.diagonal J C) = _
    rw [Mot.diagonal,uncurry_natural_left,uncurry_curry]; rfl

lemma coneExt {f : J ⟶ C} {a b : T ⟶ cocones f} (ha : a ≫ tip f = b ≫ tip f)
    (hb : arm a = arm b) : a = b := over_ext ha (swapInj hb)

lemma realize (f : J ⟶ C) (b : T ⟶ C) (e : J ⊗ T ⟶ Arr C)
    (s : e ≫ src C = fst _ _ ≫ f) (t : e ≫ tgt C = snd _ _ ≫ b) :
    ∃ a : T ⟶ cocones f, a ≫ tip f = b ∧ arm a = e := by
  obtain ⟨w,rfl⟩ := swapSurj e
  have l : w ≫ src _ = b ≫ fixedDiagram f := by
    apply uncurry_injective
    rw [src,← swapEnd]
    unfold fixedDiagram Mot.name
    rw [uncurry_natural_left,uncurry_natural_left,uncurry_curry]
    exact s
  have r : w ≫ tgt _ = b ≫ Mot.diagonal J C := by
    apply uncurry_injective
    rw [tgt,← swapEnd,Mot.diagonal,uncurry_natural_left,uncurry_curry]
    exact t
  refine ⟨pack b w l r,rfl,?_⟩
  unfold arm
  rw [show pack b w l r ≫ leg _ _ = w from rfl]

def strip (w : J ⊗ T ⟶ Arr (Arr C)) : (Δ[1] ⊗ J) ⊗ T ⟶ Arr C :=
  (α_ _ _ _).hom ≫ Border.swap w

lemma stripEnd (w : J ⊗ T ⟶ Arr (Arr C)) (i : Fin 2) :
    strip w ≫ evalAt _ 1 i = (α_ _ _ _).hom ≫ uncurry (w ≫ evalAt _ 1 i) := by
  rw [strip,Category.assoc,swapEnd]

lemma stripSide (w : J ⊗ T ⟶ Arr (Arr C)) (i : Fin 2) :
    (atEnd i J ▷ T) ≫ strip w = w ≫ act (evalAt _ 1 i) := by
  apply uncurry_injective
  rw [strip,uncurry_natural_left,uncurry_natural_left,Border.swap,uncurry_curry,act,
    uncurry_natural_right,← end_uncurry]
  rfl

lemma stripInj {w z : J ⊗ T ⟶ Arr (Arr C)} (e : strip w = strip z) : w = z :=
  swapInj ((cancel_epi (α_ _ _ _).hom).mp e)

lemma stripPre (w : J ⊗ T ⟶ Arr (Arr C)) (i : U ⟶ T) :
    strip ((J ◁ i) ≫ w) = ((Δ[1] ⊗ J) ◁ i) ≫ strip w := by
  rw [strip,swapLeft,strip]; rfl
open MotYoneda.Pointed.Classifier.Transport
lemma liftOther [C.Quasicategory] (j : U ⟶ T) [Mono j] (v : U ⟶ Tet C)
    (a c d : T ⟶ Tri C)
    (ac : a ≫ edgeRestriction C 1 = c ≫ edgeRestriction C 0)
    (ad : a ≫ edgeRestriction C 2 = d ≫ edgeRestriction C 0)
    (cd : c ≫ edgeRestriction C 2 = d ≫ edgeRestriction C 2)
    (u : v ≫ side C 0 = j ≫ a) (m : v ≫ side C 2 = j ≫ c)
    (n : v ≫ side C 3 = j ≫ d) :
    ∃ z : T ⟶ Tet C, z ≫ side C 0 = a ∧ z ≫ side C 2 = c ∧ z ≫ side C 3 = d ∧ j ≫ z = v := by
  obtain ⟨z,l,r,s,t⟩ := lift31 ((pre j).app C) ((Pointwise.flip U C 3).symm v)
    ((Pointwise.flip T C 2).symm a) ((Pointwise.flip T C 2).symm c)
    ((Pointwise.flip T C 2).symm d) (by rw [face_flip,face_flip,ac])
    (by rw [face_flip,face_flip,ad]) (by rw [face_flip,face_flip,cd])
    (by rw [pre_flip,sideFlip,u]) (by rw [pre_flip,sideFlip,m]) (by rw [pre_flip,sideFlip,n])
  refine ⟨Pointwise.flip T C 3 z,?_,?_,?_,?_⟩
  · apply (Pointwise.flip T C 2).symm.injective; rw [← sideFlip,Equiv.symm_apply_apply,l]
  · apply (Pointwise.flip T C 2).symm.injective; rw [← sideFlip,Equiv.symm_apply_apply,r]
  · apply (Pointwise.flip T C 2).symm.injective; rw [← sideFlip,Equiv.symm_apply_apply,s]
  · rw [← flip_pre,t,Equiv.apply_symm_apply]
end GeoVolumeTwo.Mot.Based.Generation.Fat

namespace GeoVolumeTwo.Mot.Based.Generation.Loop
open GeoVolumeTwo Mot MappingCore MappingUniversal MotMappingCore MotMappingCore.Pointwise Comparison SSet
open MotMappingPointwise Border Square Fat MotYoneda.Pointed.Classifier.Transport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {A B C D T U J K : SSet.{u+1}}
lemma tinyFace (a : T ⟶ Arr C) (i : Fin 2) :
    uncurry (a ≫ (pre (stdSimplex.δ i)).app C) =
      snd Δ[0] T ≫ a ≫ evalAt C 1 i.rev := by
  have e : stdSimplex.δ.{u+1} i = SSet.const (X := Δ[0]) (stdSimplex.const 1 i.rev _) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    fin_cases i <;> decide
  rw [uncurry_pre_app,e,← end_uncurry]
  rfl

lemma adjust [C.Quasicategory] (i : U ⟶ T) [Mono i] (r : T ⟶ Tri C)
    (H : I ⊗ T ⟶ Arr C)
    (s : H ≫ src _ = snd _ _ ≫ (r ≫ edgeRestriction C 1) ≫ src _)
    (d : H ≫ tgt _ = snd _ _ ≫ (r ≫ edgeRestriction C 1) ≫ tgt _)
    (k : atEnd 1 _ ≫ H = r ≫ edgeRestriction C 1)
    (g : (I ◁ i) ≫ H = snd _ _ ≫ i ≫ r ≫ edgeRestriction C 1) :
    ∃ z : T ⟶ Tri C, i ≫ z = i ≫ r ∧ z ≫ edgeRestriction C 2 = r ≫ edgeRestriction C 2 ∧
      z ≫ edgeRestriction C 1 = atEnd 0 _ ≫ H ∧ z ≫ edgeRestriction C 0 = r ≫ edgeRestriction C 0 := by
  let f (m : Fin 3) := snd I T ≫ r ≫ edgeRestriction C m
  let F := ![f 0,H,f 2]
  have h01 : f 0 ≫ tgt C = H ≫ tgt C := by
    rw [d,(faceEnds r).2.1]; exact Category.assoc _ _ _
  have h02 : f 0 ≫ src C = f 2 ≫ tgt C := by
    unfold f
    rw [Category.assoc,Category.assoc _ (r ≫ _), (faceEnds r).2.2]
  have h12 : H ≫ src C = f 2 ≫ src C := by
    rw [s,(faceEnds r).1]; exact (Category.assoc _ _ _).symm
  obtain ⟨z,l,m,_⟩ := GeoVolumeTwo.MotYoneda.Pointed.Classifier.Transport.move (n := 0) i r F
    (by
      intro a b h
      have w : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) := by revert h; fin_cases a <;> fin_cases b <;> decide
      apply uncurry_injective
      unfold GeoVolumeTwo.MotYoneda.Pointed.Classifier.Transport.face
      rw [tinyFace,tinyFace]
      rcases w with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact congrArg (snd Δ[0] _ ≫ ·) h01
      · exact congrArg (snd Δ[0] _ ≫ ·) h02
      · exact congrArg (snd Δ[0] _ ≫ ·) h12)
    (by intro a; fin_cases a; rfl; exact k; rfl)
    (by intro a; fin_cases a; rfl; exact g; rfl) (.inl rfl)
  have m' (a : Fin 3) : (atEnd 0 T ≫ z) ≫ edgeRestriction C a = atEnd 0 T ≫ F a := by
    rw [Category.assoc]; exact congrArg (atEnd 0 T ≫ ·) (m a)
  refine ⟨atEnd 0 T ≫ z,?_,(m' 2).trans ?_,m' 1,(m' 0).trans ?_⟩
  · change atEnd 0 U ≫ (I ◁ i) ≫ z = _
    rw [l]; rfl
  · rfl
  · rfl

lemma unitTrivial (h : Contractible A) : Kan.Trivial (toUnit A) := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro a b sq
  obtain ⟨d, e⟩ := h n a
  exact ⟨⟨d, e, SemiCartesianMonoidalCategory.toUnit_unique _ _⟩⟩

lemma extendZero [C.Quasicategory] {z : Vertex C} (hz : Initial z)
    (j : U ⟶ J) [Mono j] (g : J ⟶ C) (a : U ⟶ Arr C)
    (s : a ≫ src C = SSet.const z) (t : a ≫ tgt C = j ≫ g) :
    ∃ b : J ⟶ Arr C, b ≫ src C = SSet.const z ∧ b ≫ tgt C = g ∧ j ≫ b = a := by
  let f : J ⟶ C := SSet.const z
  have h (x y : Vertex J) : Contractible (mappingSpace (f.app _ x) (g.app _ y)) := by
    unfold f; rw [MappingUniversal.constVertex]; exact hz _
  have := unitKan.{u+1}
  have : SSet.InnerFibration (toUnit C) :=
    (SSet.quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).mp inferInstance
  have hl (a b : Vertex J) : Border.Local (toUnit C) (f.app _ a) (g.app _ b) := by
    intro T U e d s t _ _ _
    have : HasLiftingProperty U.ι (toUnit (mappingSpace (f.app _ a) (g.app _ b))) :=
      unitTrivial (h a b) _ (MorphismProperty.monomorphisms.infer_property _)
    have sq : CommSq (restrictTo e s t) U.ι (toUnit _) (toUnit T) :=
      ⟨SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
    refine ⟨_,(mem sq.lift).1,(mem sq.lift).2,?_,?_⟩
    · rw [← Category.assoc,sq.fac_left]; rfl
    · exact uncurry_injective (SemiCartesianMonoidalCategory.toUnit_unique _ _)
  obtain ⟨e,l,r,_,k⟩ := Border.relArrow (toUnit C) f g
    (SemiCartesianMonoidalCategory.toUnit_unique _ _) hl j a (by rw [s]; exact (comp_const _ _).symm) t
    (uncurry_injective (SemiCartesianMonoidalCategory.toUnit_unique _ _))
  exact ⟨e,l,r,k⟩

lemma slideSub [C.Quasicategory] {z : Vertex C} (hz : Initial z)
    (S : T.Subcomplex) (a b : T ⟶ Arr C)
    (s : a ≫ src C = SSet.const z) (t : b ≫ src C = SSet.const z)
    (d : a ≫ tgt C = b ≫ tgt C) (e : S.ι ≫ a = S.ι ≫ b) :
    ∃ H : I ⊗ T ⟶ Arr C, H ≫ src C = snd _ _ ≫ b ≫ src C ∧
      H ≫ tgt C = snd _ _ ≫ b ≫ tgt C ∧ atEnd 0 _ ≫ H = a ∧ atEnd 1 _ ≫ H = b ∧
      (I ◁ S.ι) ≫ H = snd _ _ ≫ S.ι ≫ b := by
  let q := Subcomplex.unionProd.isPushout ∂Δ[1] S
  let L := (∂Δ[1]).unionProd S
  let E := (β_ _ _).hom ≫ MotKan.both a b
  have h : (∂Δ[1].ι ▷ (S : SSet)) ≫ snd I _ ≫ S.ι ≫ b = (∂Δ[1] : SSet) ◁ S.ι ≫ E := by
    apply (cancel_epi (β_ (S : SSet) (∂Δ[1] : SSet)).hom).mp
    exact MotKan.both_ext e.symm rfl
  obtain ⟨w,l,r⟩ := q.exists_desc _ _ h
  obtain ⟨H,p,k,m⟩ := extendZero hz L.ι (snd I T ≫ b ≫ tgt C) w
    (by
      apply q.hom_ext
      · rw [← Category.assoc,l,Category.assoc,Category.assoc,t,comp_const,comp_const,comp_const]
      · rw [← Category.assoc,r,comp_const]
        apply (cancel_epi (β_ T (∂Δ[1] : SSet)).hom).mp
        apply MotKan.both_ext
        · exact s.trans (comp_const _ _).symm
        · exact t.trans (comp_const _ _).symm)
    (by
      apply q.hom_ext
      · rw [← Category.assoc,l]; rfl
      · rw [← Category.assoc,r]
        apply (cancel_epi (β_ T (∂Δ[1] : SSet)).hom).mp
        exact MotKan.both_ext d rfl)
  change (∂Δ[1].unionProd S).ι ≫ H = w at m
  rw [← m,Subcomplex.unionProd.ι₁_ι_assoc] at l
  rw [← m,Subcomplex.unionProd.ι₂_ι_assoc] at r
  exact ⟨H,by rw [p,t,comp_const],k,congrArg ((MotKan.ins T 0 ≫ (β_ _ _).hom) ≫ ·) r,
    congrArg ((MotKan.ins T 1 ≫ (β_ _ _).hom) ≫ ·) r,l⟩

lemma triangle [C.Quasicategory] {z : Vertex C} (hz : Initial z)
    (i : U ⟶ T) [Mono i] (a b c : T ⟶ Arr C) (v : U ⟶ Tri C)
    (s : a ≫ src C = SSet.const z) (t : c ≫ src C = SSet.const z)
    (d : c ≫ tgt C = b ≫ tgt C) (h : a ≫ tgt C = b ≫ src C)
    (l : v ≫ edgeRestriction C 2 = i ≫ a) (m : v ≫ edgeRestriction C 1 = i ≫ c)
    (r : v ≫ edgeRestriction C 0 = i ≫ b) :
    ∃ w : T ⟶ Tri C, w ≫ edgeRestriction C 2 = a ∧ w ≫ edgeRestriction C 1 = c ∧
      w ≫ edgeRestriction C 0 = b ∧ i ≫ w = v := by
  obtain ⟨q,u,y,k⟩ := liftSpine i a b v h l r
  let S := Subcomplex.range i
  have e : i ≫ c = i ≫ q ≫ edgeRestriction C 1 := by rw [← Category.assoc,k,m]
  obtain ⟨H,p,g,o,n,j⟩ := slideSub hz S c (q ≫ edgeRestriction C 1) t
    (by rw [(faceEnds q).1,u,s]) (by rw [(faceEnds q).2.1,y,d])
    (by rw [← cancel_epi (Subcomplex.toRange i),← Category.assoc,← Category.assoc]; exact e)
  obtain ⟨w,ww,wl,wm,wr⟩ := adjust i q H p g n (by
    change (I ◁ Subcomplex.toRange i) ≫ (I ◁ S.ι) ≫ H = _
    rw [j]; rfl)
  exact ⟨w,wl.trans u,wm.trans o,wr.trans y,ww.trans k⟩

/-- A cylinder with its left end attached to K. -/
structure Cylinder (J K C W : SSet.{u+1}) where
  i : J ⟶ K
  k : K ⟶ W
  l : I ⊗ J ⟶ W
  f : W ⟶ C
  e : J ⟶ Arr C
  start : atEnd 0 J ≫ l = i ≫ k
  run : l ≫ f = uncurry e

variable {W S : SSet.{u+1}}

namespace Cylinder
variable (P : Cylinder J K C W)
abbrev stem (a : T ⟶ cocones P.f) := (P.k ▷ T) ≫ arm a
abbrev root (a : T ⟶ cocones P.f) := (P.i ▷ T) ≫ P.stem a
abbrev peak (a : T ⟶ cocones P.f) := a ≫ tip P.f

lemma stemPre (a : T ⟶ cocones P.f) (j : U ⟶ T) :
    P.stem (j ≫ a) = (K ◁ j) ≫ P.stem a := by rw [stem,armPre]; rfl

lemma rootPre (a : T ⟶ cocones P.f) (j : U ⟶ T) :
    P.root (j ≫ a) = (J ◁ j) ≫ P.root a := by rw [root,stemPre]; rfl

lemma getBox (a : T ⟶ cocones P.f) :
    ∃ w : J ⊗ T ⟶ Arr (Arr C), strip w = (P.l ▷ T) ≫ arm a := by
  obtain ⟨w,h⟩ := swapSurj ((α_ _ _ _).inv ≫ (P.l ▷ T) ≫ arm a)
  exact ⟨w,by rw [strip,h,Iso.hom_inv_id_assoc]⟩

def box (a : T ⟶ cocones P.f) := (P.getBox a).choose
lemma stripBox (a : T ⟶ cocones P.f) :
    strip (P.box a) = (P.l ▷ T) ≫ arm a := (P.getBox a).choose_spec

lemma boxPre (a : T ⟶ cocones P.f) (j : U ⟶ T) :
    P.box (j ≫ a) = (J ◁ j) ≫ P.box a := by
  apply stripInj
  rw [stripBox,armPre,stripPre,stripBox]; rfl

lemma sides (a : T ⟶ cocones P.f) :
    P.box a ≫ src _ = fst J T ≫ P.e ∧
    P.box a ≫ tgt _ = still (snd J T ≫ P.peak a) ∧
    P.box a ≫ act (src C) = P.root a := by
  refine ⟨?_,?_,?_⟩
  · apply uncurry_injective
    apply (cancel_epi (α_ Δ[1] J T).hom).mp
    rw [src,← stripEnd,stripBox,Category.assoc,(armEnds a).1,← Category.assoc,
      show (P.l ▷ T) ≫ fst _ _ = fst _ _ ≫ P.l from rfl,
      Category.assoc,P.run,uncurry_natural_left]; rfl
  · apply uncurry_injective
    apply (cancel_epi (α_ Δ[1] J T).hom).mp
    rw [tgt,← stripEnd,stripBox,Category.assoc,(armEnds a).2,still,uncurry_curry]; rfl
  · rw [src,← stripSide,stripBox,← Category.assoc,← comp_whiskerRight,P.start,comp_whiskerRight]
    rfl

lemma make (z : T ⟶ C) (v : K ⊗ T ⟶ Arr C) (w : J ⊗ T ⟶ Arr (Arr C))
    (vs : v ≫ src C = fst K T ≫ P.k ≫ P.f) (vt : v ≫ tgt C = snd K T ≫ z)
    (s : w ≫ src _ = fst J T ≫ P.e) (t : w ≫ tgt _ = still (snd J T ≫ z))
    (d : W ⊗ T ⟶ Arr C) (k : (P.k ▷ T) ≫ d = v) (l : (P.l ▷ T) ≫ d = strip w)
    (R : (W ⊗ T ⟶ C) → (W ⊗ T ⟶ C) → Prop)
    (rs : R (d ≫ src C) (fst W T ≫ P.f)) (rt : R (d ≫ tgt C) (snd W T ≫ z))
    (extn : ∀ (a b : W ⊗ T ⟶ C), R a b → (P.k ▷ T) ≫ a = (P.k ▷ T) ≫ b →
      (P.l ▷ T) ≫ a = (P.l ▷ T) ≫ b → a = b) :
    ∃ a : T ⟶ cocones P.f, arm a = d ∧ P.peak a = z ∧ P.stem a = v ∧ P.box a = w := by
  obtain ⟨a,h,e⟩ := realize P.f z d
    (extn _ _ rs (by rw [← Category.assoc,k,vs]; rfl)
      (by rw [← Category.assoc,l,src,stripEnd,s,uncurry_natural_left,
        ← Category.assoc (P.l ▷ T),show (P.l ▷ T) ≫ fst _ _ = fst _ _ ≫ P.l from rfl,
        Category.assoc,P.run]; rfl))
    (extn _ _ rt (by rw [← Category.assoc,k,vt]; rfl)
      (by rw [← Category.assoc,l,tgt,stripEnd,t,still,uncurry_curry]; rfl))
  exact ⟨a,e,h,by rw [stem,e,k],stripInj (by rw [stripBox,e,l])⟩
end Cylinder

structure Setup (J K B W S C : SSet.{u+1}) where
  i : J ⟶ K
  z : Vertex C
  hz : Initial z
  o : pt ⟶ B
  l : I ⊗ J ⟶ B
  k : K ⟶ W
  m : B ⟶ W
  pb : IsPushout (toUnit J) (atEnd 1 J) o l
  pw : IsPushout i (atEnd 0 J ≫ l) k m
  D : W ⟶ C
  zero : o ≫ m ≫ D = SSet.const z
  b : K ⟶ S
  r : I ⊗ J ⟶ S
  ps : IsPushout (snd (∂Δ[1] : SSet) J ≫ i) (∂Δ[1].ι ▷ J) b r
  g : S ⟶ C
  same : k ≫ D = b ≫ g
  w : J ⟶ Tri C
  runD : l ≫ m ≫ D = uncurry (w ≫ edgeRestriction C 2)
  runG : r ≫ g = uncurry (w ≫ edgeRestriction C 1)
  wz : (w ≫ edgeRestriction C 2) ≫ tgt C = SSet.const z
  we : (w ≫ edgeRestriction C 1) ≫ tgt C = i ≫ k ≫ D

namespace Setup
variable (H : Setup J K B W S C)
lemma loopEnd (n : Fin 2) : atEnd n J ≫ H.r = H.i ≫ H.b := by
  exact congrArg ((MotKan.ins J n ≫ (β_ _ _).hom) ≫ ·) H.ps.w.symm

abbrev P : Cylinder J K C W :=
  ⟨H.i,H.k,H.l ≫ H.m,H.D,H.w ≫ edgeRestriction C 2,
    by rw [← Category.assoc,H.pw.w],by rw [Category.assoc,H.runD]⟩
abbrev Q : Cylinder J K C S :=
  ⟨H.i,H.b,H.r,H.g,H.w ≫ edgeRestriction C 1,H.loopEnd 0,H.runG⟩

abbrev pin (a : T ⟶ cocones H.D) : T ⟶ Arr C :=
  (λ_ T).inv ≫ ((H.o ≫ H.m) ▷ T) ≫ arm a

lemma pinPre (a : T ⟶ cocones H.D) (j : U ⟶ T) :
    H.pin (j ≫ a) = j ≫ H.pin a := by rw [pin,armPre]; rfl

lemma pinEnds (a : T ⟶ cocones H.D) :
    H.pin a ≫ src C = SSet.const H.z ∧ H.pin a ≫ tgt C = H.P.peak a := by
  unfold pin
  constructor
  · rw [Category.assoc,Category.assoc,(armEnds a).1]
    change toUnit T ≫ H.o ≫ H.m ≫ H.D = _
    rw [H.zero,comp_const]
  · rw [Category.assoc,Category.assoc,(armEnds a).2]; rfl

lemma rightP (a : T ⟶ cocones H.D) :
    H.P.box a ≫ act (tgt C) = snd J T ≫ H.pin a := by
  rw [tgt,← stripSide,H.P.stripBox,← Category.assoc,← comp_whiskerRight]
  change ((atEnd 1 J ≫ H.l ≫ H.m) ▷ T) ≫ arm a = _
  rw [← Category.assoc,H.pb.w.symm]; rfl

lemma rightQ (a : T ⟶ cocones H.g) :
    H.Q.box a ≫ act (tgt C) = H.Q.root a := by
  rw [tgt,← stripSide,H.Q.stripBox,← Category.assoc,← comp_whiskerRight]
  change ((atEnd 1 J ≫ H.r) ▷ T) ≫ arm a = _
  rw [H.loopEnd]; rfl

lemma extP {Y : SSet.{u+1}} {a b : W ⊗ T ⟶ Y}
    (v : ((H.o ≫ H.m) ▷ T) ≫ a = ((H.o ≫ H.m) ▷ T) ≫ b)
    (k : (H.k ▷ T) ≫ a = (H.k ▷ T) ≫ b)
    (l : ((H.l ≫ H.m) ▷ T) ≫ a = ((H.l ≫ H.m) ▷ T) ≫ b) : a = b := by
  apply (H.pw.map (tensorRight T)).hom_ext k
  apply (H.pb.map (tensorRight T)).hom_ext
  · exact v
  · exact l

lemma extQ {Y : SSet.{u+1}} {a b : S ⊗ T ⟶ Y}
    (k : (H.b ▷ T) ≫ a = (H.b ▷ T) ≫ b) (l : (H.r ▷ T) ≫ a = (H.r ▷ T) ≫ b) :
    a = b := (H.ps.map (tensorRight T)).hom_ext k l

lemma makeP (v : T ⟶ Arr C) (vs : v ≫ src C = SSet.const H.z)
    (a : T ⟶ cocones H.g) (vt : v ≫ tgt C = H.Q.peak a)
    (w : J ⊗ T ⟶ Arr (Arr C))
    (s : w ≫ src _ = fst J T ≫ H.P.e) (t : w ≫ tgt _ = still (snd J T ≫ H.Q.peak a))
    (l : w ≫ act (src C) = H.Q.root a) (r : w ≫ act (tgt C) = snd J T ≫ v) :
    ∃ d : T ⟶ cocones H.D, H.pin d = v ∧ H.P.peak d = H.Q.peak a ∧
      H.P.stem d = H.Q.stem a ∧ H.P.box d = w := by
  have e : (toUnit J ▷ T) ≫ snd pt T ≫ v = (atEnd 1 J ▷ T) ≫ strip w := by
    rw [stripSide]; exact r.symm
  obtain ⟨q,hq,eq⟩ := (H.pb.map (tensorRight T)).exists_desc _ _ e
  change (H.o ▷ T) ≫ q = _ at hq
  change (H.l ▷ T) ≫ q = _ at eq
  have f : (H.i ▷ T) ≫ H.Q.stem a = ((atEnd 0 J ≫ H.l) ▷ T) ≫ q := by
    rw [comp_whiskerRight,Category.assoc,eq,stripSide]; exact l.symm
  obtain ⟨d,k,m⟩ := (H.pw.map (tensorRight T)).exists_desc _ _ f
  change (H.m ▷ T) ≫ d = q at m
  have o : ((H.o ≫ H.m) ▷ T) ≫ d = snd pt T ≫ v := by
    rw [comp_whiskerRight,Category.assoc,m,hq]
  obtain ⟨c,hc,y,u,j⟩ := H.P.make (H.Q.peak a) (H.Q.stem a) w
    (by
      change ((H.b ▷ T) ≫ arm a) ≫ src C = fst K T ≫ H.k ≫ H.D
      rw [Category.assoc,(armEnds a).1,H.same]; rfl)
    (by rw [Cylinder.stem,Category.assoc,(armEnds a).2]; rfl)
    s t d k (by
      change ((H.l ≫ H.m) ▷ T) ≫ d = _
      rw [comp_whiskerRight,Category.assoc,m,eq])
    (fun x y => ((H.o ≫ H.m) ▷ T) ≫ x = ((H.o ≫ H.m) ▷ T) ≫ y)
    (by
      rw [← Category.assoc,o,Category.assoc,vs,comp_const]
      change _ = fst pt T ≫ H.o ≫ H.m ≫ H.D
      rw [H.zero,comp_const])
    (by rw [← Category.assoc,o,Category.assoc,vt]; rfl)
    (fun _ _ => H.extP)
  exact ⟨c,by rw [pin,hc,o]; rfl,y,u,j⟩

lemma makeQ (a : T ⟶ cocones H.D) (w : J ⊗ T ⟶ Arr (Arr C))
    (s : w ≫ src _ = fst J T ≫ H.Q.e) (t : w ≫ tgt _ = still (snd J T ≫ H.P.peak a))
    (l : w ≫ act (src C) = H.P.root a) (r : w ≫ act (tgt C) = H.P.root a) :
    ∃ d : T ⟶ cocones H.g, H.Q.peak d = H.P.peak a ∧
      H.Q.stem d = H.P.stem a ∧ H.Q.box d = w := by
  have e : ((snd (∂Δ[1] : SSet) J ≫ H.i) ▷ T) ≫ H.P.stem a =
      ((∂Δ[1].ι ▷ J) ▷ T) ≫ strip w := by
    apply (cancel_epi ((β_ (J ⊗ T) (∂Δ[1] : SSet)).hom ≫ (α_ _ _ _).inv)).mp
    apply MotKan.both_ext
    · exact (l.symm.trans (stripSide w 0).symm)
    · exact (r.symm.trans (stripSide w 1).symm)
  obtain ⟨d,k,m⟩ := (H.ps.map (tensorRight T)).exists_desc _ _ e
  obtain ⟨c,_,y,u,j⟩ := H.Q.make (H.P.peak a) (H.P.stem a) w
    (by
      change ((H.k ▷ T) ≫ arm a) ≫ src C = fst K T ≫ H.b ≫ H.g
      rw [Category.assoc,(armEnds a).1,← H.same]; rfl)
    (by rw [Cylinder.stem,Category.assoc,(armEnds a).2]; rfl)
    s t d k m (fun _ _ => True) trivial trivial (fun _ _ _ => H.extQ)
  exact ⟨c,y,u,j⟩

/-- The tetrahedron has vertices the restricted diagram, zero, the restricted
diagram again, and the apex. We keep the upper triangle of the square. -/
structure Data (a : T ⟶ cocones H.D) (v : J ⊗ T ⟶ Tet C) : Prop where
  baseEq : v ≫ side C 3 = fst J T ≫ H.w
  faceEq : v ≫ side C 2 = tri (H.P.box a) 0
  legEq : (v ≫ side C 0) ≫ edgeRestriction C 0 = H.P.root a

structure Match (a : T ⟶ cocones H.D) (b : T ⟶ cocones H.g) (v : J ⊗ T ⟶ Tet C) : Prop where
  data : H.Data a v
  peak : H.P.peak a = H.Q.peak b
  stem : H.P.stem a = H.Q.stem b
  upper : tri (H.P.box a) 1 = tri (H.Q.box b) 1
  lower : v ≫ side C 1 = tri (H.Q.box b) 0

lemma Match.pre {H : Setup J K B W S C} {a : T ⟶ cocones H.D} {b : T ⟶ cocones H.g}
    {v : J ⊗ T ⟶ Tet C} (h : H.Match a b v) (j : U ⟶ T) :
    H.Match (j ≫ a) (j ≫ b) ((J ◁ j) ≫ v) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · rw [Category.assoc,h.data.baseEq]; rfl
  · rw [Category.assoc,h.data.faceEq,Cylinder.boxPre,triPre]
  · rw [Category.assoc,Category.assoc,← Category.assoc v,h.data.legEq,Cylinder.rootPre]
  · exact congrArg (j ≫ ·) h.peak
  · rw [Cylinder.stemPre,Cylinder.stemPre,h.stem]
  · rw [Cylinder.boxPre,Cylinder.boxPre,triPre,triPre,h.upper]
  · rw [Category.assoc,h.lower,Cylinder.boxPre,triPre]

lemma uniqueQ {a : T ⟶ cocones H.D} {b b' : T ⟶ cocones H.g}
    {v : J ⊗ T ⟶ Tet C} (h : H.Match a b v) (k : H.Match a b' v) : b = b' := by
  apply coneExt (h.peak.symm.trans k.peak)
  apply H.extQ (h.stem.symm.trans k.stem)
  exact (H.Q.stripBox b).symm.trans ((congrArg strip (Square.ext
    (h.lower.symm.trans k.lower) (h.upper.symm.trans k.upper))).trans (H.Q.stripBox b'))

lemma uniqueP {a a' : T ⟶ cocones H.D} {b : T ⟶ cocones H.g}
    {v : J ⊗ T ⟶ Tet C} (h : H.Match a b v) (k : H.Match a' b v)
    (e : H.pin a = H.pin a') : a = a' := by
  apply coneExt (h.peak.trans k.peak.symm)
  apply H.extP ((cancel_epi (λ_ T).inv).mp e) (h.stem.trans k.stem.symm)
  exact (H.P.stripBox a).symm.trans ((congrArg strip (Square.ext
    (h.data.faceEq.symm.trans k.data.faceEq) (h.upper.trans k.upper.symm))).trans (H.P.stripBox a'))

lemma toLoop {a : T ⟶ cocones H.D} {v : J ⊗ T ⟶ Tet C} (h : H.Data a v) :
    ∃ b, H.Match a b v := by
  have seamEq : (v ≫ side C 1) ≫ edgeRestriction C 1 =
      (v ≫ side C 2) ≫ edgeRestriction C 1 := overlapSide v 1 2 (by decide)
  rw [h.faceEq,seam] at seamEq
  obtain ⟨q,u,y⟩ := Square.glue _ _ seamEq
  have bot : (v ≫ side C 1) ≫ edgeRestriction C 2 =
      (v ≫ side C 3) ≫ edgeRestriction C 1 := overlapSide v 1 3 (by decide)
  have rt : (v ≫ side C 0) ≫ edgeRestriction C 0 =
      (v ≫ side C 1) ≫ edgeRestriction C 0 := overlapSide v 0 1 (by decide)
  obtain ⟨b,p,k,e⟩ := H.makeQ a q
    (by rw [← bottom,u,bot,h.baseEq]; rfl)
    (by rw [← Square.top,y,Square.top,(H.P.sides a).2.1])
    (by rw [← Square.left,y,Square.left,(H.P.sides a).2.2])
    (by rw [← Square.right,u,← rt,h.legEq])
  exact ⟨b,h,p.symm,k.symm,by rw [e,y],by rw [e,u]⟩

lemma rootEnds (a : T ⟶ cocones H.D) :
    H.P.root a ≫ src C = fst J T ≫ H.i ≫ H.k ≫ H.D ∧
    H.P.root a ≫ tgt C = snd J T ≫ H.P.peak a := by
  unfold Cylinder.root Cylinder.stem
  constructor
  · rw [Category.assoc,Category.assoc,(armEnds a).1]; rfl
  · rw [Category.assoc,Category.assoc,(armEnds a).2]; rfl

lemma baseEnds (T : SSet.{u+1}) :
    ((fst J T ≫ H.w) ≫ edgeRestriction C 0) ≫ src C = SSet.const H.z ∧
    ((fst J T ≫ H.w) ≫ edgeRestriction C 0) ≫ tgt C = fst J T ≫ H.i ≫ H.k ≫ H.D := by
  constructor
  · rw [Category.assoc (fst J T),Category.assoc,← (faceEnds H.w).2.2,H.wz,comp_const]
  · rw [Category.assoc (fst J T),Category.assoc,← (faceEnds H.w).2.1,H.we]

private lemma tensorMono (J : SSet.{u+1}) (i : U ⟶ T) [Mono i] : Mono (J ◁ i) := by
  constructor
  intro V g h e
  apply CartesianMonoidalCategory.hom_ext
  · exact congrArg (· ≫ fst J T) e
  · apply (cancel_mono i).mp
    exact congrArg (· ≫ snd J T) e

lemma liftP [C.Quasicategory] (j : U ⟶ T) [Mono j] (a : T ⟶ cocones H.D)
    (v : J ⊗ U ⟶ Tet C) (h : H.Data (j ≫ a) v) :
    ∃ w, H.Data a w ∧ (J ◁ j) ≫ w = v := by
  have := tensorMono J j
  have l : (v ≫ side C 0) ≫ edgeRestriction C 2 =
      (v ≫ side C 3) ≫ edgeRestriction C 0 := overlapSide v 0 3 (by decide)
  have m : (v ≫ side C 0) ≫ edgeRestriction C 1 =
      (v ≫ side C 2) ≫ edgeRestriction C 0 := overlapSide v 0 2 (by decide)
  obtain ⟨q,u,y,r,k⟩ := triangle H.hz (J ◁ j) _ (H.P.root a) (snd J T ≫ H.pin a)
    (v ≫ side C 0) (H.baseEnds T).1
    (by rw [Category.assoc,(H.pinEnds a).1,comp_const])
    (by rw [Category.assoc,(H.pinEnds a).2,(H.rootEnds a).2])
    ((H.baseEnds T).2.trans (H.rootEnds a).1.symm)
    (by rw [l,h.baseEq]; rfl)
    (by rw [m,h.faceEq,Square.right,H.rightP,H.pinPre]; rfl)
    (by rw [h.legEq,Cylinder.rootPre])
  obtain ⟨w,wa,wb,wc,wd⟩ := liftOther (J ◁ j) v q (tri (H.P.box a) 0) (fst J T ≫ H.w)
    (by rw [y,Square.right,H.rightP]) u (by rw [bottom,(H.P.sides a).1]; rfl)
    k.symm (by rw [h.faceEq,Cylinder.boxPre,triPre]) (by rw [h.baseEq]; rfl)
  exact ⟨w,⟨wc,wb,by rw [wa,r]⟩,wd⟩

lemma liftQ [C.Quasicategory] (j : U ⟶ T) [Mono j] (b : T ⟶ cocones H.g)
    (a : U ⟶ cocones H.D) (v : J ⊗ U ⟶ Tet C) (h : H.Match a (j ≫ b) v) :
    ∃ (d : T ⟶ cocones H.D) (w : J ⊗ T ⟶ Tet C),
      H.Match d b w ∧ j ≫ d = a ∧ (J ◁ j) ≫ w = v := by
  have := tensorMono J j
  obtain ⟨p,s,t,e⟩ := extendZero H.hz j (H.Q.peak b) (H.pin a)
    (H.pinEnds a).1 ((H.pinEnds a).2.trans h.peak)
  have l : (v ≫ side C 0) ≫ edgeRestriction C 2 =
      (v ≫ side C 3) ≫ edgeRestriction C 0 := overlapSide v 0 3 (by decide)
  have m : (v ≫ side C 0) ≫ edgeRestriction C 1 =
      (v ≫ side C 2) ≫ edgeRestriction C 0 := overlapSide v 0 2 (by decide)
  have st : H.Q.root b ≫ src C = fst J T ≫ H.i ≫ H.k ≫ H.D := by
    change ((H.i ▷ T) ≫ (H.b ▷ T) ≫ arm b) ≫ src C = _
    rw [Category.assoc,Category.assoc,(armEnds b).1,H.same]; rfl
  have en : H.Q.root b ≫ tgt C = snd J T ≫ H.Q.peak b := by
    rw [Cylinder.root,Cylinder.stem,Category.assoc,Category.assoc,(armEnds b).2]; rfl
  obtain ⟨q,u,y,r,k⟩ := triangle H.hz (J ◁ j) _ (H.Q.root b) (snd J T ≫ p)
    (v ≫ side C 0) (H.baseEnds T).1 (by rw [Category.assoc,s,comp_const])
    (by rw [Category.assoc,t,en]) ((H.baseEnds T).2.trans st.symm)
    (by rw [l,h.data.baseEq]; rfl)
    (by rw [m,h.data.faceEq,Square.right,H.rightP,← e]; rfl)
    (by rw [h.data.legEq,← Cylinder.rootPre,Cylinder.root,h.stem])
  obtain ⟨w,wa,wb,wc,wd⟩ := liftMiddle (J ◁ j) v q (tri (H.Q.box b) 0) (fst J T ≫ H.w)
    (by rw [r,Square.right,H.rightQ]) u (by rw [bottom,(H.Q.sides b).1]; rfl)
    k.symm (by rw [h.lower,Cylinder.boxPre,triPre]) (by rw [h.data.baseEq]; rfl)
  have seamEq : (w ≫ side C 1) ≫ edgeRestriction C 1 =
      (w ≫ side C 2) ≫ edgeRestriction C 1 := overlapSide w 1 2 (by decide)
  rw [wb,seam] at seamEq
  obtain ⟨x,xl,xr⟩ := Square.glue _ _ seamEq.symm
  have bot : (w ≫ side C 2) ≫ edgeRestriction C 2 =
      (w ≫ side C 3) ≫ edgeRestriction C 2 := overlapSide w 2 3 (by decide)
  have rt : (w ≫ side C 0) ≫ edgeRestriction C 1 =
      (w ≫ side C 2) ≫ edgeRestriction C 0 := overlapSide w 0 2 (by decide)
  obtain ⟨d,dp,dz,dk,dx⟩ := H.makeP p s b t x
    (by rw [← bottom,xl,bot,wc]; rfl)
    (by rw [← Square.top,xr,Square.top,(H.Q.sides b).2.1])
    (by rw [← Square.left,xr,Square.left,(H.Q.sides b).2.2])
    (by rw [← Square.right,xl,← rt,wa,y])
  have hd : H.Match d b w :=
    ⟨⟨wc,by rw [dx,xl],by rw [wa,r,Cylinder.root,← dk]⟩,
      dz,dk,by rw [dx,xr],wb⟩
  have hj := hd.pre j
  rw [wd] at hj
  exact ⟨d,w,hd,H.uniqueP hj h (by rw [pinPre,dp,e]),wd⟩

private lemma pairEq {a b : T ⟶ A} {c d : T ⟶ B} :
    CartesianMonoidalCategory.lift a c = CartesianMonoidalCategory.lift b d ↔
      a = b ∧ c = d := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (· ≫ fst _ _) h,by simpa using congrArg (· ≫ snd _ _) h⟩
  rintro ⟨rfl,rfl⟩; rfl

/-- Record the two specified faces and the remaining edge of the tetrahedron. -/
def boundaryData :=
  curry (CartesianMonoidalCategory.lift (fst J (cocones H.D) ≫ H.w)
    (CartesianMonoidalCategory.lift (tri (H.P.box (𝟙 _)) 0) (H.P.root (𝟙 _))))

def readData (J C : SSet.{u+1}) :=
  (ihom J).map (CartesianMonoidalCategory.lift (side C 3)
    (CartesianMonoidalCategory.lift (side C 2) (side C 0 ≫ edgeRestriction C 0)))

lemma dataIff (a : T ⟶ cocones H.D) (v : T ⟶ Mapping J (Tet C)) :
    a ≫ H.boundaryData = v ≫ readData J C ↔ H.Data a (uncurry v) := by
  rw [← uncurry_injective.eq_iff,boundaryData,readData,uncurry_natural_left,uncurry_curry,
    uncurry_natural_right,eq_comm]
  have f : (J ◁ a) ≫ fst J (cocones H.D) = fst J T := rfl
  have b : (J ◁ a) ≫ H.P.box (𝟙 _) = H.P.box a := by rw [← Cylinder.boxPre,Category.comp_id]
  have r : (J ◁ a) ≫ H.P.root (𝟙 _) = H.P.root a := by rw [← Cylinder.rootPre,Category.comp_id]
  rw [comp_lift,comp_lift,comp_lift,comp_lift,pairEq,pairEq,← triPre,b,r,
    ← Category.assoc (J ◁ a),f,← Category.assoc (uncurry v)]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.baseEq,h.faceEq,h.legEq⟩⟩

abbrev Refinement := fiberProduct H.boundaryData (readData J C)
abbrev proj : H.Refinement ⟶ cocones H.D := first _ _
abbrev tet : H.Refinement ⟶ Mapping J (Tet C) := second _ _

lemma universal : H.Data H.proj (uncurry H.tet) := by
  apply (H.dataIff _ _).mp
  ext n x
  exact x.property

def other : H.Refinement ⟶ cocones H.g := (H.toLoop H.universal).choose

lemma compatible (p : T ⟶ H.Refinement) :
    H.Match (p ≫ H.proj) (p ≫ H.other) (uncurry (p ≫ H.tet)) := by
  rw [uncurry_natural_left]
  exact (H.toLoop H.universal).choose_spec.pre p

lemma build {a : T ⟶ cocones H.D} {v : J ⊗ T ⟶ Tet C} (h : H.Data a v) :
    ∃ p : T ⟶ H.Refinement, p ≫ H.proj = a ∧ uncurry (p ≫ H.tet) = v := by
  have m := (H.dataIff a (curry v)).mpr (by rw [uncurry_curry]; exact h)
  exact ⟨pairOver a (curry v) m,rfl,uncurry_curry v⟩

lemma refExt {p q : T ⟶ H.Refinement} (e : p ≫ H.proj = q ≫ H.proj)
    (w : uncurry (p ≫ H.tet) = uncurry (q ≫ H.tet)) : p = q :=
  over_ext e (uncurry_injective w)

lemma projTrivial [C.Quasicategory] : Kan.Trivial H.proj := by
  intro U T i hi
  have : Mono i := hi
  refine ⟨fun {p a} sq => ?_⟩
  have h := (H.compatible p).data
  rw [sq.w] at h
  obtain ⟨z,hz,k⟩ := H.liftP i a _ h
  obtain ⟨g,hg,r⟩ := H.build hz
  refine ⟨⟨g,H.refExt ?_ ?_,hg⟩⟩
  · rw [Category.assoc,hg,sq.w]
  · rw [Category.assoc,uncurry_natural_left,r,k]

lemma otherTrivial [C.Quasicategory] : Kan.Trivial H.other := by
  intro U T i hi
  have : Mono i := hi
  refine ⟨fun {p b} sq => ?_⟩
  have h := H.compatible p
  rw [sq.w] at h
  obtain ⟨a,z,hz,l,k⟩ := H.liftQ i b _ _ h
  obtain ⟨g,hg,r⟩ := H.build hz.data
  refine ⟨⟨g,H.refExt ?_ ?_,?_⟩⟩
  · rw [Category.assoc,hg,l]
  · rw [Category.assoc,uncurry_natural_left,r,k]
  · have q := H.compatible g
    rw [hg,r] at q
    exact H.uniqueQ q hz

lemma transfer [C.Quasicategory] (a : Vertex (cocones H.D)) (ha : IsColimit H.D a) :
    ∃ b, IsColimit H.g b ∧ apex H.g b = apex H.D a := by
  have : HasLiftingProperty (Limits.initial.to pt.{u+1}) H.proj :=
    H.projTrivial _ (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Limits.initial.to _) (Limits.initial.to pt.{u+1}) H.proj (SSet.const a) :=
    ⟨Limits.initial.hom_ext _ _⟩
  let x : Vertex H.Refinement := sq.lift.app _ PUnit.unit
  have ex : H.proj.app _ x = a := by
    change (sq.lift ≫ H.proj).app _ PUnit.unit = _
    rw [sq.fac_right,MappingUniversal.constVertex]
  have hx : Initial x := initialLift H.proj H.projTrivial (by rw [ex]; exact ha)
  refine ⟨_,initialDown H.other H.otherTrivial hx,?_⟩
  have eq := (H.toLoop H.universal).choose_spec.peak
  rw [← ex]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app eq.symm _) x

end Setup
end GeoVolumeTwo.Mot.Based.Generation.Loop

namespace GeoVolumeTwo.Mot.Based.Generation
theorem loopRemoval : Expected.loopRemoval.{u} := by
  intro C J K B W S hC _ i _ _ f z hz _ o l k m pb pw α _ t D dk do' dl
    x c hc ax e _ et w w2 w1 b r ps g gb gr
  let H : Loop.Setup J K B W S C :=
    ⟨i,z,hz,o,l,k,m,pb,pw,D,do',b,r,ps,g,dk.trans gb.symm,w,
      by rw [w2,dl],by rw [w1,gr],by rw [w2]; exact t,by rw [w1,dk]; exact et⟩
  obtain ⟨d,hd,eq⟩ := H.transfer c hc
  exact ⟨d,hd,eq.trans ax⟩
end GeoVolumeTwo.Mot.Based.Generation
