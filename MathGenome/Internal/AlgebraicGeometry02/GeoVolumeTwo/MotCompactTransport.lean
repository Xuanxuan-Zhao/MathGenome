import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompactTransport
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompactTests

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotCompactTransport
open Mot Mot.MappingUniversal MotMappingCore Pointwise Comparison Mot.Kan SSet
open MotMappingPointwise MotMappingPointwise.Border MotFilteredCompactClosure
open MotCompactTests.Expected
variable {J C K U W T A B : SSet.{u}} (f : J ⟶ C) (c : Vertex (cocones f))
set_option maxHeartbeats 400000

lemma namedEq (D : K ⟶ C) (T : SSet.{u}) :
    uncurry (SSet.const (X := T) (Named D)) = fst _ _ ≫ D := by
  rw [constName,name,uncurry_natural_left,uncurry_curry]; rfl

lemma diagEq (D : T ⟶ C) (K : SSet.{u}) :
    uncurry (D ≫ diagonal K C) = snd _ _ ≫ D := by
  rw [diagonal,uncurry_natural_left,uncurry_curry]; rfl

lemma idEnd (C : SSet.{u}) (i : Fin 2) :
    diagonal Δ[1] C ≫ evalAt C 1 i = 𝟙 _ := by
  rw [← end_uncurry,diagonal,uncurry_curry]; rfl

lemma cutName (D : K ⟶ C) (i : U ⟶ K) :
    SSet.const (X := T) (Named D) ≫ (pre i).app C = SSet.const (Named (i ≫ D)) := by
  apply uncurry_injective
  rw [uncurry_pre_app,namedEq,namedEq]; rfl

lemma cutDiag (D : T ⟶ C) (i : U ⟶ K) :
    (D ≫ diagonal K C) ≫ (pre i).app C = D ≫ diagonal U C := by
  apply uncurry_injective
  rw [uncurry_pre_app,diagEq,diagEq]; rfl

lemma cutFrozen (x : Vertex C) (i : U ⟶ K) :
    SSet.const (X := T) (frozen K x) ≫ (pre i).app C = SSet.const (frozen U x) := by
  apply uncurry_injective
  rw [uncurry_pre_app,frozenEq,frozenEq,comp_const]

lemma projName (D : K ⟶ C) :
    SSet.const (X := T) (startD D) ≫ proj K C = SSet.const (Named D) := by
  apply uncurry_injective
  rw [proj,startD,uncurry_natural_right,namedEq,namedEq,Category.assoc,Category.assoc,idEnd,Category.comp_id]

lemma projFinish (K : SSet.{u}) :
    finishD f c K ≫ proj K C = SSet.const (frozen K (apex f c)) := by
  apply uncurry_injective
  rw [finishD,proj,uncurry_natural_right,diagEq,frozenEq,Category.assoc,(legEnds f c).2,comp_const]

lemma oneEnds {g h : A ⟶ B} :
    leg g h ≫ src B = base g h ≫ g ∧ leg g h ≫ tgt B = base g h ≫ h := by
  simpa only [Category.id_comp] using endsOf (𝟙 (paths g h))

def coreData : Data f c where
  q D := restrictTo (edge f c D ≫ act (proj _ _))
    (by rw [src,ev,oneEnds.1,comp_const,projName])
    (by rw [tgt,ev,oneEnds.2,Category.assoc,projFinish,comp_const]; rfl)
  inc D j := enter (startD D) (finishD f c _) j
  rx D i := mapPaths (𝟙 _) ((pre i).app _)
    (by rw [Category.id_comp]; exact (cutName (D ≫ diagonal Δ[1] C) i).symm)
    (by rw [Category.id_comp]; exact (cutDiag (legs f c) i).symm)
  rv D i j := mapPaths (𝟙 _) ((pre i).app _)
    (by rw [Category.id_comp]; exact (cutName (D ≫ diagonal Δ[1] C) i).symm)
    (by rw [Category.id_comp]; exact (cutFrozen ((legs f c).app _ j) i).symm)
  ry D i := mapPaths (𝟙 _) ((pre i).app _)
    (by rw [Category.id_comp]; exact (cutName D i).symm)
    (by rw [Category.id_comp]; exact (cutFrozen (apex f c) i).symm)

variable (D : K ⟶ C) (i : U ⟶ K) (j : Vertex J)
lemma qE : (coreData f c).q D ≫ forgetY f c D = edge f c D ≫ post (proj K C) := rfl
lemma incE : (coreData f c).inc D j ≫ edge f c D = forgetV f c D j := rfl
lemma incP : (coreData f c).inc D j ≫ π f c D = SSet.const j := rfl
lemma rxE : (coreData f c).rx D i ≫ edge f c (i ≫ D) = edge f c D ≫ post ((pre i).app (E C)) := rfl
lemma rxP : (coreData f c).rx D i ≫ π f c (i ≫ D) = π f c D := rfl
lemma rvE : (coreData f c).rv D i j ≫ forgetV f c (i ≫ D) j = forgetV f c D j ≫ post ((pre i).app (E C)) := rfl
lemma ryE : (coreData f c).ry D i ≫ forgetY f c (i ≫ D) = forgetY f c D ≫ post ((pre i).app C) := rfl
lemma stageE : (coreData f c).stage D j ≫ forgetY f c D = forgetV f c D j ≫ post (proj K C) := rfl

lemma xExt {a b : T ⟶ X f c D} (h : a ≫ π f c D = b ≫ π f c D)
    (k : a ≫ edge f c D = b ≫ edge f c D) : a = b := over_ext h k
lemma vExt {a b : T ⟶ V f c D j} (h : a ≫ forgetV f c D j = b ≫ forgetV f c D j) : a = b := mapExt h
lemma yExt {a b : T ⟶ Y f c D} (h : a ≫ forgetY f c D = b ≫ forgetY f c D) : a = b := mapExt h

lemma naturalData : Natural (coreData f c) := by
  constructor
  · intro K D
    refine ⟨qE _ _ _,xExt _ _ _ ?_ ?_,yExt _ _ _ ?_,fun j =>
      ⟨incP _ _ _ _,incE _ _ _ _,vExt _ _ _ _ ?_,?_⟩⟩
    · rw [rxP,Category.id_comp]; rfl
    · rw [rxE,pre_id,NatTrans.id_app,post,CategoryTheory.Functor.map_id,Category.comp_id,Category.id_comp]; rfl
    · rw [ryE,pre_id,NatTrans.id_app,post,CategoryTheory.Functor.map_id,Category.comp_id,Category.id_comp]; rfl
    · rw [rvE,pre_id,NatTrans.id_app,post,CategoryTheory.Functor.map_id,Category.comp_id,Category.id_comp]; rfl
    · intro T a ha
      let b : T ⟶ V f c D j := restrictTo (a ≫ edge f c D)
        (by erw [(endsOf a).1,comp_const])
        (by erw [(endsOf a).2,ha,const_comp])
      refine ⟨b,xExt _ _ _ ?_ ?_,?_⟩
      · rw [Category.assoc,incP,comp_const,ha]
      · rw [Category.assoc,incE]; rfl
      · intro z hz
        apply vExt
        rw [← incE,← Category.assoc,hz]; rfl
  · intro K U D i
    refine ⟨rxP _ _ _ _,rxE _ _ _ _,ryE _ _ _ _,yExt _ _ _ ?_,?_,?_⟩
    · rw [Category.assoc,qE,← Category.assoc,rxE,Category.assoc,Category.assoc,ryE,
        ← Category.assoc ((coreData f c).q D),qE,Category.assoc,post,post,post,post,← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Functor.map_comp,proj,proj,pre_comm_ihom_map]
    · intro j
      apply xExt
      · rw [Category.assoc,incP,comp_const,Category.assoc,rxP,incP]
      · rw [Category.assoc,incE,rvE,Category.assoc,rxE,← Category.assoc,incE]
    · intro W h
      refine ⟨xExt f c ((h ≫ i) ≫ D) ?_ ?_,yExt f c ((h ≫ i) ≫ D) ?_,fun j => vExt f c ((h ≫ i) ≫ D) j ?_⟩
      · rfl
      · rw [rxE f c D (h ≫ i),pre_map,NatTrans.comp_app,
          post,CategoryTheory.Functor.map_comp]; rfl
      · rw [ryE f c D (h ≫ i),pre_map,NatTrans.comp_app,
          post,CategoryTheory.Functor.map_comp]; rfl
      · rw [rvE f c D (h ≫ i),pre_map,NatTrans.comp_app,
          post,CategoryTheory.Functor.map_comp]; rfl

lemma switch (K C : SSet.{u}) :
    ∃ e : E (Mapping K C) ≅ Mapping K (E C),
      ∀ {T : SSet.{u}} (a : T ⟶ E (Mapping K C)), uncurry (a ≫ e.hom) = swap a := by
  let g := curry (swap (𝟙 (E (Mapping K C))))
  have w {T : SSet.{u}} (a : T ⟶ E (Mapping K C)) : uncurry (a ≫ g) = swap a := by
    unfold g; rw [uncurry_natural_left,uncurry_curry,← swapLeft,Category.comp_id]
  obtain ⟨h,he⟩ := swapSurj (uncurry (𝟙 (Mapping K (E C))))
  refine ⟨⟨g,h,?_,?_⟩,fun a => w a⟩
  · apply swapInj
    rw [swapLeft,he,← uncurry_natural_left,Category.comp_id]
    exact uncurry_curry _
  · apply uncurry_injective
    rw [w,he]

lemma pathIso {g h : J ⟶ A} {g' h' : J ⟶ B} (e : A ≅ B)
    (a : g ≫ e.hom = g') (b : h ≫ e.hom = h') :
    ∃ z : paths g h ≅ paths g' h', z.hom ≫ base _ _ = base _ _ ∧
      z.hom ≫ leg _ _ = leg _ _ ≫ act e.hom := by
  subst g' h'
  let m := mapPaths (𝟙 J) e.hom (Category.id_comp (g ≫ e.hom)) (Category.id_comp (h ≫ e.hom))
  let n := mapPaths (f := g ≫ e.hom) (g := h ≫ e.hom) (h := g) (k := h)
    (𝟙 J) e.inv (by simp) (by simp)
  refine ⟨⟨m,n,over_ext rfl ?_,over_ext rfl ?_⟩,rfl,rfl⟩
  · change (leg g h ≫ act e.hom) ≫ act e.inv = 𝟙 _ ≫ leg g h
    rw [Category.assoc,act,act,← CategoryTheory.Functor.map_comp,e.hom_inv_id,
      CategoryTheory.Functor.map_id,Category.comp_id,Category.id_comp]
  · change (leg _ _ ≫ act e.inv) ≫ act e.hom = 𝟙 _ ≫ leg (g ≫ e.hom) (h ≫ e.hom)
    rw [Category.assoc,act,act,← CategoryTheory.Functor.map_comp,e.inv_hom_id,
      CategoryTheory.Functor.map_id,Category.comp_id,Category.id_comp]

lemma legImage (g : C ⟶ A) :
    legs (f ≫ g) ((mapCocone f g).app _ c) = legs f c ≫ act g := by
  let h := (ihom J).map g
  change curry ((β_ _ _).hom ≫ uncurry ((ρ_ _).inv ≫ uncurry
    (SSet.const (X := 𝟙_ SSet) ((act h).app _ c.val.2)))) = _
  rw [← const_comp,act,uncurry_natural_right,← Category.assoc]
  unfold h
  rw [uncurry_natural_right,← Category.assoc,curry_natural_right]
  rfl

abbrev mapped (K : SSet.{u}) := (mapCocone f (diagonal K C)).app _ c
abbrev SqModel := Slices.squares (Named D) (f ≫ diagonal K C) (mapped f c K)
abbrev SqEdge : SqModel f c D ⟶ Arr (Arr (Mapping K C)) := second _ _
abbrev SqPos : SqModel f c D ⟶ J := first _ _
def exchange (K C : SSet.{u}) := Classical.choose (switch K C)

lemma exchangeNatural (C : SSet.{u}) (i : U ⟶ K) :
    (pre i).app (E C) = (exchange K C).inv ≫ act ((pre i).app C) ≫ (exchange U C).hom := by
  apply (cancel_epi (exchange K C).hom).mp
  rw [Iso.hom_inv_id_assoc]
  apply uncurry_injective
  unfold exchange
  rw [uncurry_pre_app,Classical.choose_spec (switch U C)]
  have e := Classical.choose_spec (switch K C) (𝟙 _)
  rw [Category.id_comp] at e
  rw [e]; simpa only [Category.id_comp] using (swapPre (𝟙 (E (Mapping K C))) i).symm

lemma squareIso :
    ∃ z : SqModel f c D ≅ X f c D,
      z.hom ≫ π f c D = SqPos f c D ∧
      z.hom ≫ edge f c D = SqEdge f c D ≫ act (exchange K C).hom ∧
      z.hom ≫ (coreData f c).q D ≫ forgetY f c D =
        SqEdge f c D ≫ post (evalAt (Mapping K C) 1 1) := by
  let e := exchange K C
  have w : ∀ {T : SSet.{u}} (a : T ⟶ E (Mapping K C)), uncurry (a ≫ e.hom) =
      MotMappingPointwise.Border.swap a := Classical.choose_spec (switch K C)
  let d := (mapCocone f (diagonal K C)).app _ c
  have a : SSet.const (X := J) (frozen Δ[1] (Named D)) ≫ e.hom = SSet.const (startD D) := by
    apply uncurry_injective
    rw [w,startD,namedEq]
    apply uncurry_injective
    rw [MotMappingPointwise.Border.swap,uncurry_curry,frozenEq,namedEq,uncurry_natural_left,diagEq]
    rfl
  have b : legs (f ≫ diagonal K C) d ≫ e.hom = finishD f c K := by
    apply uncurry_injective
    unfold d; rw [w,legImage,finishD,diagEq]
    apply uncurry_injective
    rw [MotMappingPointwise.Border.swap,uncurry_curry,act,uncurry_natural_right,diagEq,uncurry_natural_left]
    rfl
  have p : e.hom ≫ proj K C = tgt (Mapping K C) := by
    apply uncurry_injective
    have l := w (𝟙 _)
    rw [Category.id_comp] at l
    rw [proj,uncurry_natural_right,l,swapEnd,Category.id_comp]
  obtain ⟨z,u,v⟩ := pathIso e a b
  refine ⟨z,u,v,?_⟩
  rw [qE,← Category.assoc]
  erw [v,Category.assoc,act,post,← CategoryTheory.Functor.map_comp,p]

lemma bridgeData : Bridge (coreData f c) D := by
  obtain ⟨z,h,_,k⟩ := squareIso f c D
  exact ⟨mapped f c K,⟨rfl,rfl⟩,z,h,k⟩

/-- On the square model, the transported restriction is precomposition on both
arrow coordinates and leaves the index unchanged. -/
lemma squareNatural (z : SqModel f c D ≅ X f c D)
    (v : SqModel f c (i ≫ D) ≅ X f c (i ≫ D))
    (zp : z.hom ≫ π f c D = SqPos f c D)
    (ze : z.hom ≫ edge f c D = SqEdge f c D ≫ act (exchange K C).hom)
    (vp : v.hom ≫ π f c (i ≫ D) = SqPos f c (i ≫ D))
    (ve : v.hom ≫ edge f c (i ≫ D) = SqEdge f c (i ≫ D) ≫ act (exchange U C).hom) :
    let r := z.hom ≫ (coreData f c).rx D i ≫ v.inv
    r ≫ SqPos f c (i ≫ D) = SqPos f c D ∧
    r ≫ SqEdge f c (i ≫ D) = SqEdge f c D ≫ act (act ((pre i).app C)) := by
  dsimp only
  constructor
  · rw [← vp,Category.assoc,Category.assoc,v.inv_hom_id_assoc,rxP,zp]
  · have : IsIso (act (exchange U C).hom) := inferInstanceAs
      (IsIso ((ihom Δ[1]).map (exchange U C).hom))
    apply (cancel_mono (act (exchange U C).hom)).mp
    rw [Category.assoc,← ve,Category.assoc,Category.assoc,v.inv_hom_id_assoc,rxE,
      ← Category.assoc,ze,exchangeNatural (C := C) i]
    rw [Category.assoc,act,post,← CategoryTheory.Functor.map_comp,Iso.hom_inv_id_assoc,CategoryTheory.Functor.map_comp,Category.assoc]

lemma squarePreserves [C.Quasicategory] :
    PreservesAt (Named D) (f ≫ diagonal K C) (mapped f c K) ↔
      Mot.WeakEquivalence ((coreData f c).q D) := by
  obtain ⟨z,_,_,h⟩ := squareIso f c D
  have he : z.hom ≫ (coreData f c).q D =
      Slices.image (Named D) (f ≫ diagonal K C) (mapped f c K) := by
    apply mapExt
    exact h
  rw [Slices.squareCriterion,← weakPre z.hom (anodyneExtensions.of_isIso _) ((coreData f c).q D),he]
  rfl

lemma targetInner (C : SSet.{u}) [C.Quasicategory] : InnerFibration (tgt C) := by
  have : Mono (atVertex.{u} 1 1) := ⟨fun _ _ h => SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
  constructor
  rintro _ _ _ ⟨i,l,r⟩
  refine ⟨fun {a b} sq => ?_⟩
  let q := (pre (atVertex 1 1)).app C
  have : HasLiftingProperty Λ[_,i].ι q := mem_innerFibrations q _ ⟨i,l,r⟩
  have eh {T : SSet.{u}} (v : T ⟶ E C) :
      uncurry (v ≫ q) = (λ_ _).hom ≫ v ≫ tgt C := by
    unfold q
    rw [uncurry_pre_app,tgt,← end_uncurry,← Category.assoc]; rfl
  have s : CommSq a Λ[_,i].ι q (curry ((λ_ _).hom ≫ b)) := by
    constructor
    apply uncurry_injective
    rw [eh,sq.w,uncurry_natural_left,uncurry_curry]; rfl
  refine ⟨⟨s.lift,s.fac_left,?_⟩⟩
  apply (cancel_epi (λ_ _).hom).mp
  rw [← eh,s.fac_right,uncurry_curry]

lemma moveBy {P : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (p : A ⟶ B) [InnerFibration p] (x y : Vertex A) (r : mappingSpace x y ⟶ P)
    (z : P ⟶ Arr B)
    (rz : r ≫ z = forgetEndpoints x y ≫ act p)
    (hz : ∀ {T : SSet.{u}} (a b : T ⟶ P), a ≫ z = b ≫ z → a = b)
    (es : z ≫ src B = SSet.const (p.app _ x))
    (et : z ≫ tgt B = SSet.const (p.app _ y)) : CanMove r := by
  let m := restrictTo z es et
  have w : r ≫ m = Components.fixed x y p := mapExt rz
  intro L M i _ k d a b l h u
  obtain ⟨t,tk,ta,tb⟩ := Slices.moveFixed p x y i k d a (b ≫ m) l
    (by erw [← Category.assoc,h,Category.assoc,w])
    (by rw [← w,← Category.assoc,u,Category.assoc])
  refine ⟨t,tk,ta,hz _ _ ?_⟩
  have e : (t ≫ r) ≫ m = b ≫ m := by rw [Category.assoc,w,tb]
  exact congrArg (· ≫ forgetEndpoints _ _) e

lemma pbArrow {L M N P : SSet.{u}} {a : L ⟶ M} {b : L ⟶ N} {g : M ⟶ P} {h : N ⟶ P}
    (sq : IsPullback a b g h) (m : T ⟶ Arr M) (n : T ⟶ Arr N)
    (w : m ≫ act g = n ≫ act h) :
    ∃ z : T ⟶ Arr L, z ≫ act a = m ∧ z ≫ act b = n := by
  have e := congrArg uncurry w
  rw [act,act,uncurry_natural_right,uncurry_natural_right] at e
  refine ⟨curry (sq.lift _ _ e),?_,?_⟩ <;> apply uncurry_injective <;>
    rw [act,uncurry_natural_right,uncurry_curry]
  · exact sq.lift_fst _ _ _
  · exact sq.lift_snd _ _ _

lemma pbExt {L M N P : SSet.{u}} {a : L ⟶ M} {b : L ⟶ N} {g : M ⟶ P} {h : N ⟶ P}
    (sq : IsPullback a b g h) {m n : T ⟶ Arr L}
    (l : m ≫ act a = n ≫ act a) (r : m ≫ act b = n ≫ act b) : m = n := by
  apply uncurry_injective
  apply sq.hom_ext
  · rw [← uncurry_natural_right,← uncurry_natural_right]; exact congrArg uncurry l
  · rw [← uncurry_natural_right,← uncurry_natural_right]; exact congrArg uncurry r

lemma projVertex (K : SSet.{u}) (j : Vertex J) :
    SSet.const (X := T) ((finishD f c K).app _ j) ≫ proj K C = SSet.const (frozen K (apex f c)) := by
  rw [← const_comp j (finishD f c K),Category.assoc,projFinish,comp_const]

lemma moveStage [C.Quasicategory] : CanMove ((coreData f c).stage D j) := by
  have := targetInner C
  apply moveBy (proj K C) _ _ _ (forgetY f c D) (stageE f c D j) (fun _ _ => mapExt)
  · have h := (mem (𝟙 (Y f c D))).1
    rw [Category.id_comp] at h
    rw [← const_comp,projName]; exact h
  · have h := (mem (𝟙 (Y f c D))).2
    rw [Category.id_comp] at h
    rw [← const_comp,← const_comp,Category.assoc,projFinish,comp_const]; exact h

lemma relative [C.Quasicategory] [Mono i] :
    ∃ r : V f c D j ⟶ fiberProduct ((coreData f c).stage (i ≫ D) j) ((coreData f c).ry D i),
      r ≫ first _ _ = (coreData f c).rv D i j ∧
      r ≫ second _ _ = (coreData f c).stage D j ∧ CanMove r := by
  have := targetInner C
  let s := coreData f c
  let a := s.stage (i ≫ D) j
  let b := s.ry D i
  have w : s.rv D i j ≫ a = s.stage D j ≫ b := by
    have e := (naturalData f c).2 D i
    unfold a b s Data.stage
    rw [← Category.assoc,e.2.2.2.2.1,Category.assoc,e.2.2.2.1,Category.assoc]
  let r := pairOver _ _ w
  refine ⟨r,rfl,rfl,?_⟩
  let q := CategoryTheory.Functor.PullbackObjObj.ofHasPullback internalHom i (tgt C)
  have : q.pt.Quasicategory := relInner i (tgt C) q
  let p : Mapping K (E C) ⟶ q.pt := q.π
  have : InnerFibration p := innerFibration_pullbackObjObjπ q
  have pf : p ≫ q.fst = (pre i).app (E C) := q.π_fst
  have ps : p ≫ q.snd = proj K C := q.π_snd
  let m := first a b ≫ forgetV f c (i ≫ D) j
  let n := second a b ≫ forgetY f c D
  have e : m ≫ act (proj U C) = n ≫ act ((pre i).app C) := by
    unfold m n
    erw [Category.assoc,← stageE,← Category.assoc,(fiberProductSquare a b).w,Category.assoc]
  obtain ⟨z,l,h⟩ := pbArrow q.isPullback m n e
  apply moveBy p _ _ r z
  · apply pbExt q.isPullback
    · rw [Category.assoc,l,Category.assoc,act,act,← CategoryTheory.Functor.map_comp,pf]
      exact rvE _ _ _ _ _
    · rw [Category.assoc,h,Category.assoc,act,act,← CategoryTheory.Functor.map_comp,ps]
      exact stageE _ _ _ _
  · intro T u v he
    apply over_ext
    · apply mapExt
      have k := congrArg (· ≫ act q.fst) he
      rw [Category.assoc,l,Category.assoc,l] at k
      exact k
    · apply mapExt
      have k := congrArg (· ≫ act q.snd) he
      rw [Category.assoc,h,Category.assoc,h] at k
      exact k
  · apply q.hom_ext
    · erw [src,← ev,l,← const_comp,Category.assoc _ p,pf, startD,cutName]
      exact (mem (first a b)).1
    · erw [src,← ev,h,← const_comp,Category.assoc _ p,ps,projName]
      exact (mem (second a b)).1
  · apply q.hom_ext
    · rw [← ev,l,← const_comp,Category.assoc _ p,pf]
      exact (mem (first a b)).2.trans (cutFrozen ((legs f c).app _ j) i).symm
    · rw [← ev,h,← const_comp,Category.assoc _ p,ps]
      refine (mem (second a b)).2.trans ?_
      exact (projVertex f c K j).symm

lemma geometryData [C.Quasicategory] : Geometry (coreData f c) := by
  intro K D
  exact ⟨bridgeData _ _ _,mappingKan _ _,fun j =>
    ⟨mappingKan _ _,moveStage f c D j,fun i _ => relative f c D i j⟩⟩

open Square Pointwise.Prism
lemma triStill (a : T ⟶ Arr C) (i : Fin 2) :
    tri (still a) i = deg i.rev a := by
  have w : piece.{u} (n := 1) i ≫ fst _ _ = stdSimplex.σ i.rev := by
    fin_cases i <;> apply SSet.yonedaEquiv.injective <;> apply stdSimplex.objEquiv.injective <;> decide
  apply uncurry_injective
  rw [tri,deg,uncurry_curry,uncurry_curry,raw,still,uncurry_curry,uncurry_natural_left,← w]
  rfl

lemma triPost (e : T ⟶ Arr (Arr A)) (p : A ⟶ B) (i : Fin 2) :
    tri (e ≫ act (act p)) i = tri e i ≫ (ihom Δ[2]).map p := by
  apply uncurry_injective
  rw [tri,tri,uncurry_curry,uncurry_natural_right,uncurry_curry,raw,raw,
    act,act,uncurry_natural_right,uncurry_natural_right]
  simp only [Category.assoc]

lemma degPost (a : T ⟶ Arr A) (p : A ⟶ B) (i : Fin 2) :
    deg i a ≫ (ihom Δ[2]).map p = deg i (a ≫ act p) := by
  apply uncurry_injective
  rw [uncurry_natural_right,deg,deg,uncurry_curry,uncurry_curry,act,uncurry_natural_right,Category.assoc]

lemma degSide (a : T ⟶ Arr A) (i : Fin 2) :
    deg i a ≫ edgeRestriction A (if i = 0 then 2 else 0) = still (a ≫ evalAt A 1 i) := by
  have w : stdSimplex.δ (if i = 0 then 2 else 0) ≫ stdSimplex.σ.{u} i =
      SSet.const (stdSimplex.const 1 i _) := by
    fin_cases i <;> apply SSet.yonedaEquiv.injective <;> apply stdSimplex.objEquiv.injective <;> decide
  apply uncurry_injective
  rw [degFace,w,still,uncurry_curry,← end_uncurry,← Category.assoc]; rfl

lemma squareLift [A.Quasicategory] [B.Quasicategory] (p : A ⟶ B) [InnerFibration p]
    (a b : T ⟶ Arr A) (ab : a ≫ tgt A = b ≫ src A)
    (bp : b ≫ act p = still ((a ≫ act p) ≫ tgt B)) :
    ∃ w : T ⟶ Arr (Arr A), w ≫ src _ = a ∧ w ≫ act (src A) = still (a ≫ src A) ∧
      w ≫ act (tgt A) = b ∧ w ≫ act (act p) = still (a ≫ act p) := by
  let d := deg 1 (a ≫ act p)
  obtain ⟨z,l,r,s⟩ := lift21 ((ihom T).map p) ((Pointwise.flip T B 2).symm d)
    ((Pointwise.flip T A 1).symm b) ((Pointwise.flip T A 1).symm a)
    ((endpoint_iff a b 0 1).mpr ab).symm
    (by rw [← flip_map,face_flip]; exact congrArg (Pointwise.flip T B 1).symm
          (bp.trans (degSide (a ≫ act p) 1).symm))
    (by rw [← flip_map,face_flip]; exact congrArg (Pointwise.flip T B 1).symm
          (degId 1 (a ≫ act p) 2 (.inr rfl)).symm)
  let t := Pointwise.flip T A 2 z
  have ta : t ≫ edgeRestriction A 2 = a := by
    apply (Pointwise.flip _ _ 1).symm.injective
    unfold t; rw [← face_flip,Equiv.symm_apply_apply,r]
  have tb : t ≫ edgeRestriction A 0 = b := by
    apply (Pointwise.flip _ _ 1).symm.injective
    unfold t; rw [← face_flip,Equiv.symm_apply_apply,l]
  have tp : t ≫ (ihom Δ[2]).map p = d := by
    apply (Pointwise.flip _ _ 2).symm.injective
    unfold t; rw [flip_map,Equiv.symm_apply_apply,s]
  let g := t ≫ edgeRestriction A 1
  obtain ⟨w,u,v⟩ := Square.glue t (deg 0 g) (degId 0 g 1 (.inr rfl)).symm
  refine ⟨w,by rw [← bottom,u,ta],?_,by rw [← right,u,tb],?_⟩
  · have h : g ≫ src A = a ≫ src A := (faceEnds t).1.trans (by rw [ta])
    rw [← left,v,← h]; exact degSide g 0
  · apply Square.ext
    · rw [triPost,u,tp,triStill]; rfl
    · have gp : g ≫ act p = a ≫ act p := by
        unfold g edgeRestriction act
        rw [Category.assoc,pre_comm_ihom_map,← Category.assoc,tp]
        exact degId 1 _ 1 (.inl rfl)
      rw [triPost,v,degPost,gp,triStill]; rfl

abbrev run (b : T ⟶ Arr A) := (β_ _ _).hom ≫ uncurry b
lemma runZero (b : T ⟶ Arr A) : ι₀ ≫ run b = b ≫ src A := by
  rw [src,← end_uncurry]; rfl
lemma runOne (b : T ⟶ Arr A) : ι₁ ≫ run b = b ≫ tgt A := by
  rw [tgt,← end_uncurry]; rfl
lemma runPost (b : T ⟶ Arr A) (p : A ⟶ B) :
    run b ≫ p = run (b ≫ act p) := by rw [run,run,act,uncurry_natural_right,Category.assoc]
lemma runPre (b : T ⟶ Arr A) (k : U ⟶ T) :
    run (k ≫ b) = (k ▷ _) ≫ run b := by
  rw [run,run,uncurry_natural_left]; rfl
lemma runStill (a : T ⟶ A) : run (still a) = fst _ _ ≫ a := by
  rw [run,still,uncurry_curry]; rfl

variable (R : J.Subcomplex) (u : Vertex (cocones R.ι))
abbrev Param := fiberProduct (R.ι ≫ legs f c) (tgt (E C))
abbrev loc : Param f c R ⟶ (R : SSet) := first _ _
abbrev incomingEdge : Param f c R ⟶ Arr (E C) := second _ _

lemma universal [C.Quasicategory] :
    ∃ H : Param f c R ⊗ Δ[1] ⟶ Arr (E C),
      ι₀ ≫ H = incomingEdge f c R ∧
      H ≫ src _ = fst _ _ ≫ incomingEdge f c R ≫ src _ ∧
      H ≫ tgt _ = (loc f c R ▷ _) ≫ run (legs R.ι u) ≫ legs f c ∧
      H ≫ act (tgt C) = fst _ _ ≫ incomingEdge f c R ≫ act (tgt C) := by
  have := targetInner C
  let a := incomingEdge f c R
  let b := loc f c R ≫ legs R.ι u ≫ act (legs f c)
  have e : a ≫ tgt _ = loc f c R ≫ R.ι ≫ legs f c := (fiberProductSquare _ _).w.symm
  have ab : a ≫ tgt _ = b ≫ src _ := by
    unfold b
    rw [Category.assoc,src,ev,(legEnds R.ι u).1,e]
  have bp : b ≫ act (tgt C) = still ((a ≫ act (tgt C)) ≫ tgt _) := by
    unfold b
    rw [Category.assoc,Category.assoc,tgt,ev,e,Category.assoc,Category.assoc,
      act,act,← CategoryTheory.Functor.map_comp,(legEnds f c).2,comp_const,comp_const]
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_natural_right,comp_const,comp_const,still,uncurry_curry,comp_const]
  obtain ⟨w,h,l,r,p⟩ := squareLift (tgt C) a b ab bp
  refine ⟨run w,(runZero _).trans h,?_,?_,?_⟩
  · rw [runPost,l,runStill]
  · rw [runPost,r]; unfold b; rw [runPre,← runPost]
  · rw [runPost,p,runStill]

abbrev Part := Piece (f := f) (c := c) R D
abbrev idx : Part f c D R ⟶ (R : SSet) := first _ _
abbrev input : Part f c D R ⟶ X f c D := second _ _
abbrev arrows := input f c D R ≫ edge f c D

lemma swapSource :
    MotMappingPointwise.Border.swap (arrows f c D R) ≫ src _ = fst _ _ ≫ D ≫ diagonal Δ[1] C := by
  rw [src,swapEnd,arrows]
  erw [(endsOf (input f c D R)).1,comp_const]
  exact namedEq _ _

lemma swapTarget :
    MotMappingPointwise.Border.swap (arrows f c D R) ≫ tgt _ =
      (snd _ _ ≫ idx f c D R) ≫ R.ι ≫ legs f c := by
  have w : input f c D R ≫ π f c D = idx f c D R ≫ R.ι := (fiberProductSquare _ _).w.symm
  rw [tgt,swapEnd,arrows]
  erw [(endsOf (input f c D R)).2,w,finishD,← Category.assoc _ (legs f c),diagEq]
  simp only [Category.assoc]

def paramMap : K ⊗ Part f c D R ⟶ Param f c R :=
  pairOver _ _ (swapTarget f c D R).symm

lemma paramLoc : paramMap f c D R ≫ loc f c R = snd _ _ ≫ idx f c D R := rfl
lemma paramEdge : paramMap f c D R ≫ incomingEdge f c R =
    MotMappingPointwise.Border.swap (arrows f c D R) := rfl

lemma paramNat (b : T ⟶ Part f c D R) (d : T ⟶ Part f c (i ≫ D) R)
    (h : b ≫ idx f c D R = d ≫ idx f c (i ≫ D) R)
    (k : b ≫ input f c D R ≫ (coreData f c).rx D i = d ≫ input f c (i ≫ D) R) :
    (i ▷ T) ≫ (K ◁ b) ≫ paramMap f c D R = (U ◁ d) ≫ paramMap f c (i ≫ D) R := by
  apply over_ext
  · change _ ≫ loc f c R = _ ≫ loc f c R
    simp only [Category.assoc,paramLoc,whiskerLeft_snd_assoc,whiskerRight_snd_assoc,h]
  · change _ ≫ incomingEdge f c R = _ ≫ incomingEdge f c R
    simp only [Category.assoc,paramEdge,← swapLeft,← swapPre]
    congr 1
    unfold arrows
    rw [← Category.assoc d,← k,Category.assoc,Category.assoc,rxE]

abbrev along := ((idx f c D R) ▷ Δ[1]) ≫ run (legs R.ι u)
abbrev pullTime (k : K ⊗ T ⟶ A) := (α_ K T (Δ[1] : SSet)).inv ≫ k ▷ Δ[1]
lemma pullZero (k : K ⊗ T ⟶ A) :
    (K ◁ (ι₀ : T ⟶ _)) ≫ pullTime k = k ≫ ι₀ := rfl
lemma pullOne (k : K ⊗ T ⟶ A) :
    (K ◁ (ι₁ : T ⟶ _)) ≫ pullTime k = k ≫ ι₁ := rfl
lemma pullFst (k : K ⊗ T ⟶ A) :
    pullTime k ≫ fst _ _ = (K ◁ fst T Δ[1]) ≫ k := rfl
lemma pullLoc :
    pullTime (paramMap f c D R) ≫ loc f c R ▷ Δ[1] =
      snd _ _ ≫ idx f c D R ▷ Δ[1] := rfl

lemma specializeTime (H : Param f c R ⊗ Δ[1] ⟶ Arr (E C))
    (h₀ : ι₀ ≫ H = incomingEdge f c R)
    (hs : H ≫ src _ = fst _ _ ≫ incomingEdge f c R ≫ src _)
    (ht : H ≫ tgt _ = (loc f c R ▷ _) ≫ run (legs R.ι u) ≫ legs f c)
    (hp : H ≫ act (tgt C) = fst _ _ ≫ incomingEdge f c R ≫ act (tgt C)) :
    ∃ g : Part f c D R ⊗ Δ[1] ⟶ X f c D,
      ι₀ ≫ g = input f c D R ∧ ι₁ ≫ g ≫ π f c D = SSet.const (apex R.ι u) ∧
      g ≫ (coreData f c).q D = fst _ _ ≫ input f c D R ≫ (coreData f c).q D ∧
      MotMappingPointwise.Border.swap (ι₁ ≫ g ≫ edge f c D) = paramMap f c D R ≫ ι₁ ≫ H := by
  obtain ⟨z,hz⟩ := swapSurj (pullTime (paramMap f c D R) ≫ H)
  have s : z ≫ src _ = along f c D R u ≫ SSet.const (startD D) := by
    apply uncurry_injective
    rw [src,← swapEnd,hz,Category.assoc,hs,← Category.assoc,pullFst,Category.assoc,
      ← Category.assoc (paramMap f c D R),paramEdge,swapSource,comp_const,startD,namedEq,
      whiskerLeft_fst_assoc]
  have t : z ≫ tgt _ = along f c D R u ≫ finishD f c K := by
    apply uncurry_injective
    rw [tgt,← swapEnd,hz,Category.assoc,ht,← Category.assoc,pullLoc,finishD,
      ← Category.assoc (along _ _ _ _ _),diagEq]
    unfold along; simp only [Category.assoc]
  let g := pack _ _ s t
  have gp : g ≫ π f c D = along f c D R u := rfl
  have ge : g ≫ edge f c D = z := rfl
  refine ⟨g,xExt _ _ _ ?_ ?_,?_,yExt _ _ _ ?_,?_⟩
  · rw [Category.assoc,gp,along,ι₀_comp_assoc,runZero,(legEnds R.ι u).1]
    exact (fiberProductSquare _ _).w
  · rw [Category.assoc,ge]
    apply swapInj
    rw [swapLeft,hz,← Category.assoc,pullZero,Category.assoc,h₀,paramEdge]
  · rw [gp,along,ι₁_comp_assoc,runOne,(legEnds R.ι u).2,comp_const]
  · rw [Category.assoc,qE,← Category.assoc,ge,Category.assoc,Category.assoc,qE]
    apply swapInj
    change MotMappingPointwise.Border.swap (z ≫ act ((ihom K).map (tgt C))) =
      MotMappingPointwise.Border.swap (fst _ _ ≫ arrows f c D R ≫ act ((ihom K).map (tgt C)))
    rw [swapRight,hz,Category.assoc,hp,← Category.assoc,pullFst,Category.assoc,
      ← Category.assoc (paramMap f c D R),paramEdge,swapLeft _ (fst (Part f c D R) Δ[1]),swapRight]
  · rw [ge,swapLeft,hz,← Category.assoc,pullOne,Category.assoc]

lemma transportData [C.Quasicategory] : Transport (coreData f c) := by
  intro R u
  obtain ⟨H,h₀,hs,ht,hp⟩ := universal f c R u
  let j := apex R.ι u
  let s := coreData f c
  have step (K : SSet.{u}) (D : K ⟶ C) :
      ∃ t : Part f c D R ⟶ V f c D j,
        t ≫ s.stage D j = input f c D R ≫ s.q D ∧
        Slide (s.q D) (input f c D R) (t ≫ s.inc D j) ∧
        MotMappingPointwise.Border.swap (t ≫ forgetV f c D j) = paramMap f c D R ≫ ι₁ ≫ H := by
    obtain ⟨g,g₀,g₁,gp,ge⟩ := specializeTime f c D R u H h₀ hs ht hp
    obtain ⟨t,e,_⟩ := ((naturalData f c).1 D).2.2.2 j |>.2.2.2 (ι₁ ≫ g)
      (by rw [Category.assoc,g₁])
    refine ⟨t,?_,⟨g,g₀,e.symm,gp⟩,?_⟩
    · unfold s Data.stage
      rw [← Category.assoc,e,Category.assoc,gp,ι₁_fst_assoc]
    · unfold j
      rw [← incE,← Category.assoc,e,Category.assoc,ge]
  choose t ht' using step
  refine ⟨fun {_} D => t _ D,?_⟩
  intro K D
  refine ⟨(ht' K D).1,(ht' K D).2.1,?_⟩
  intro U i T b d h k
  apply vExt
  rw [Category.assoc,Category.assoc,rvE,Category.assoc d,← Category.assoc (t K D)]
  apply swapInj
  rw [swapLeft,swapPre,(ht' K D).2.2,swapLeft,(ht' U (i ≫ D)).2.2]
  have m := paramNat f c D i R b d h k
  simpa only [Category.assoc,whisker_exchange_assoc] using congrArg (· ≫ ι₁ ≫ H) m

theorem transportTheorem : expected.{u} := by
  intro J C _ f c
  exact ⟨coreData f c,naturalData f c,geometryData f c,transportData f c⟩

end GeoVolumeTwo.MotCompactTransport
