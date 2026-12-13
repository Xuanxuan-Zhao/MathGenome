import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaClassifier
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaKernel

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotYoneda.Pointed
open Mot Mot.KernelInterface Mot.MappingUniversal MotMappingCore Pointwise Comparison
open MotMappingPointwise.Border MotMappingCopowers MotKan SSet

variable {A C T : SSet.{u}}
lemma sameSides [C.Quasicategory] {x y : Vertex C}
    (u v : T ⟶ Tri C) (a b : T ⟶ mappingSpace x y)
    (d : u ≫ edgeRestriction C 1 = a ≫ forgetEndpoints _ _)
    (e : v ≫ edgeRestriction C 1 = b ≫ forgetEndpoints _ _)
    (l : u ≫ edgeRestriction C 2 = v ≫ edgeRestriction C 2)
    (r : u ≫ edgeRestriction C 0 = v ≫ edgeRestriction C 0) :
    MotMappingCopowers.Rel a b := by
  apply compareTriangles u v d e r (fst _ _ ≫ u ≫ edgeRestriction C 2)
  · rw [ι₀_fst_assoc]
  · rw [ι₁_fst_assoc,l]
  · rw [Category.assoc,← (faceEnds u).1,d,(MappingUniversal.mem a).1,SSet.comp_const]
  · rw [Category.assoc,← Category.assoc u,(faceEnds u).2.2,Category.assoc]

end GeoVolumeTwo.MotYoneda.Pointed
namespace GeoVolumeTwo.MotYoneda.Pointed.Action
open Mot Mot.MappingUniversal MotMappingCore Pointwise Comparison MotKan SSet
open MotMappingCopowers MotMappingExistence.Crossing MotMappingEnriched
open MotMappingColimits (transpose evaluate evaluate_inj evaluate_transpose)

section
variable {A B C T : SSet.{u}}

lemma endoPost (T : SSet.{u}) {a : A ⟶ A} (h : Step (𝟙 A) a) :
    Step (𝟙 (Mapping T A)) ((ihom T).map a) := by
  obtain ⟨H,l,r⟩ := h
  let M := Mapping T A
  let z := curry ((α_ T M Δ[1]).inv ≫ (uncurry (𝟙 M) ▷ Δ[1]) ≫ H)
  refine ⟨z,uncurry_injective ?_,uncurry_injective ?_⟩
  · rw [uncurry_natural_left]
    unfold z
    rw [uncurry_curry]
    change uncurry (𝟙 M) ≫ ι₀ ≫ H = _
    rw [l,Category.comp_id]
  · rw [uncurry_natural_left]
    unfold z
    rw [uncurry_curry]
    change uncurry (𝟙 M) ≫ ι₁ ≫ H = _
    rw [r,← uncurry_natural_right,Category.id_comp]

lemma endoPre (T : SSet.{u}) {a : A ⟶ A} (h : Step (𝟙 A) a) :
    Step (𝟙 (Mapping A T)) ((pre a).app T) := by
  obtain ⟨H,l,r⟩ := h
  let M := Mapping A T
  let z := curry ((A ◁ (β_ M Δ[1]).hom) ≫ (α_ A Δ[1] M).inv ≫
    (H ▷ M) ≫ uncurry (𝟙 M))
  refine ⟨z,uncurry_injective ?_,uncurry_injective ?_⟩
  · rw [uncurry_natural_left]
    unfold z
    rw [uncurry_curry]
    change ((ι₀ ≫ H) ▷ M) ≫ uncurry (𝟙 M) = _
    rw [l,id_whiskerRight,Category.id_comp]
  · rw [uncurry_natural_left]
    unfold z
    rw [uncurry_curry]
    change ((ι₁ ≫ H) ▷ M) ≫ uncurry (𝟙 M) = _
    rw [r,← uncurry_pre_app,Category.id_comp]

lemma postWeak (T : SSet.{u}) [A.KanComplex] [B.KanComplex] (f : A ⟶ B) (h : WeakEquivalence f) :
    WeakEquivalence ((ihom T).map f) := by
  obtain ⟨r,l,k⟩ := inverse f h
  apply isoOfInverse _ ((ihom T).map r)
  · rw [← (ihom T).map_comp]
    exact .symm _ _ (.rel _ _ (endoPost T k))
  · rw [← (ihom T).map_comp]
    exact .symm _ _ (.rel _ _ (endoPost T l))

lemma preWeak (T : SSet.{u}) [T.KanComplex] [A.KanComplex] [B.KanComplex]
    (f : A ⟶ B) (h : WeakEquivalence f) : WeakEquivalence ((pre f).app T) := by
  obtain ⟨r,l,k⟩ := inverse f h
  apply isoOfInverse _ ((pre r).app T)
  · change Rel ((pre (r ≫ f)).app T) _
    exact .symm _ _ (.rel _ _ (endoPre T l))
  · change Rel ((pre (f ≫ r)).app T) _
    exact .symm _ _ (.rel _ _ (endoPre T k))

end

variable {K P : SSet.{u+1}} {X Y Z : Space.{u}}

def asMaps (X Y : Space.{u}) : lifted X Y ≅ Mapping (up X.val) (up Y.val) := by
  let e (P : SSet.{u+1}) : (P ⟶ lifted X Y) ≃ (up X.val ⊗ P ⟶ up Y.val) := {
    toFun f := (β_ _ _).hom ≫ evaluate f
    invFun g := transpose (X := X) (Y := Y) ((β_ _ _).hom ≫ g)
    left_inv f := by apply evaluate_inj; rw [evaluate_transpose]; rfl
    right_inv g := by dsimp only; rw [evaluate_transpose]; rfl }
  refine representIso (fun P => (e P).trans ((ihom.adjunction _).homEquiv P _)) ?_
  intro T U a b
  change curry (e U (a ≫ b)) = a ≫ curry (e T b)
  rw [← curry_natural_left]
  rfl

lemma flatBridge (D : Bridge (fixed K X) (fixed K Y) P) (f : K ⊗ P ⟶ lifted X Y)
    (h : ∀ {n : SimplexCategory} (z : At K P n) {a b : Index n} {m} {s : Flag n m}
      (r : Admissible a b s) (i : time z a = 0) (j : time z b = 1) x,
      D.send z r i j x = (postcompose (identBridge Coend.pt X) Y).send
        (PUnit.unit,z.2.1,f.app _ (z.1,z.2.2)) r i j x) :
    flatten K P X Y (maps _ _ _ D) = f ≫ reverse (vertex X) (vertex Y) := by
  let R := (postcompose (identBridge Coend.pt X) Y).change f
  let W : Bridge (fixed K X) (fixed K Y) P := {
    send z _ _ _ _ r i j := R.send (PUnit.unit,z.2.1,z.1,z.2.2) r i j
    nat z _ _ _ _ r i j _ g := R.nat (PUnit.unit,z.2.1,z.1,z.2.2) r i j g
    reindex z _ g _ _ _ _ r i j := R.reindex (PUnit.unit,z.2.1,z.1,z.2.2) g r i j
    before z _ _ _ _ _ _ _ r g d w i j k := R.before (PUnit.unit,z.2.1,z.1,z.2.2) r g d w i j k
    after z _ _ _ _ _ _ _ r g d w i j k := R.after (PUnit.unit,z.2.1,z.1,z.2.2) r g d w i j k }
  have e : D = W := by apply Bridge.ext; intro n z a b m s r i j x; exact h z r i j x
  rw [e]
  apply mapExt
  apply uncurry_injective
  change uncurry (curry (MotMappingCore.swap K P ≫ uncurry (uncurry
    (curry (curry (encode W).val))))) = uncurry (f ≫ curry (MotMappingEnriched.prism X Y))
  rw [uncurry_curry,uncurry_curry,uncurry_curry,uncurry_natural_left,uncurry_curry]
  ext m z
  let w : At Coend.pt (K ⊗ P) m.unop := (PUnit.unit,z.1,z.2)
  change (encode R).val.app m w = _
  unfold R
  rw [encode_change]
  exact post_ident Y (X := X) (baseChange f w)

abbrev unitSpace := Realization.point.{u}
abbrev unitV := vertex unitSpace.{u}
abbrev pts (X : Space.{u}) := mappingSpace unitV (vertex X)
def elem (X : Space.{u}) : up X.val ⟶ lifted unitSpace X :=
  transpose (X := unitSpace) (Y := X) (fst _ _)
def uMap (X : Space.{u}) : up X.val ⟶ pts X :=
  elem X ≫ reverse unitV (vertex X)

lemma uWeak (X : Space.{u}) : WeakEquivalence (uMap X) := by
  have : X.val.KanComplex := X.property
  have := liftKan X.val
  have := liftedKan unitSpace X
  have := kan unitV (vertex X)
  have : IsIso (elem X) := Realization.transpose_unit X
  exact (weakIso _).mpr ((anodyneIso _ (anodyneExtensions.of_isIso _)).comp
    ((weakIso _).mp (reverseWeak unitSpace X)))

def unitLeg (X : Space.{u}) := grid unitSpace X (evaluate (elem X))
lemma unitLegEq (X : Space.{u}) :
    unroll _ _ _ (maps _ _ _ (unitLeg X)) = uMap X := grid_flat _

def value (X Y : Space.{u}) := (β_ _ _).hom ≫ evaluateFamily X Y
lemma flatComp (X Y : Space.{u}) :
    flatten _ _ _ _ (comparison (unitLeg X) Y) = value X Y ≫ uMap Y := by
  unfold uMap
  erw [← Category.assoc]
  apply flatBridge (postcompose (unitLeg X) Y)
  intro n z a b m s r i j x
  unfold unitLeg grid elem
  rw [evaluate_transpose]
  have E := postChange (identBridge Coend.pt unitSpace) (value X Y ≫ elem Y)
  have e := congrArg (fun D : Bridge (fixed Coend.pt unitSpace) (fixed Coend.pt Y) _ =>
    D.send (PUnit.unit,z.2.1,z.1,z.2.2) r i j x) E
  have k : evaluate (value X Y ≫ elem Y) = fst _ _ ≫ value X Y := by
    have k : evaluate (elem Y) = fst _ _ := evaluate_transpose _
    exact (congrArg (((value X Y) ▷ up unitSpace.val) ≫ ·) k)
  rw [k] at e
  exact e.symm

section
variable {C D A T : SSet.{u}}

def flipTri (a : T ⟶ Tri (Mapping A C)) : A ⊗ T ⟶ Tri C :=
  curry ((α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom ≫ uncurry (uncurry a))

lemma flipFace (a : T ⟶ Tri (Mapping A C)) (i : Fin 3) :
    flipTri a ≫ edgeRestriction C i = MotMappingPointwise.Border.swap (a ≫ edgeRestriction _ i) := by
  apply uncurry_injective
  rw [flipTri,edgeRestriction,uncurry_pre_app,uncurry_curry,MotMappingPointwise.Border.swap,
    uncurry_curry,edgeRestriction,uncurry_pre_app,uncurry_natural_left]
  rfl

lemma swapDiagonal (e : T ⟶ Arr C) :
    MotMappingPointwise.Border.swap (e ≫ act (diagonal A C)) = snd A T ≫ e := by
  apply uncurry_injective
  rw [MotMappingPointwise.Border.swap,uncurry_curry,act,uncurry_natural_right,
    diagonal,uncurry_natural_left,uncurry_curry,uncurry_natural_left]
  rfl

lemma curryRel {f g : A ⊗ T ⟶ C} (h : Rel f g) : Rel (curry f) (curry g) := by
  apply relMap (fun a : A ⊗ T ⟶ C => curry a) _ h
  rintro a b ⟨H,rfl,rfl⟩
  refine ⟨curry ((α_ _ _ _).inv ≫ H),uncurry_injective ?_,uncurry_injective ?_⟩ <;>
    rw [uncurry_natural_left,uncurry_curry,uncurry_curry] <;> rfl
end

lemma triModel (X Y : Space.{u}) :
    ∃ z : up X.val ⊗ lifted X Y ⟶ Tri Spaces.{u},
      z ≫ edgeRestriction _ 2 = fst _ _ ≫ uMap X ≫ forgetEndpoints _ _ ∧
      z ≫ edgeRestriction _ 0 = snd _ _ ≫ reverse (vertex X) (vertex Y) ≫ forgetEndpoints _ _ ∧
      z ≫ edgeRestriction _ 1 = (value X Y ≫ uMap Y) ≫ forgetEndpoints _ _ := by
  refine ⟨flipTri (triangle (unitLeg X) Y),?_,?_,?_⟩
  · rw [flipFace,triangle_bottom,← unitLegEq,MotMappingPointwise.Border.swapLeft]
    change _ = fst _ _ ≫ ((ρ_ _).inv ≫ flatten _ _ _ _ _) ≫ _
    rw [Category.assoc,← Category.assoc]
    rfl
  · erw [flipFace,triangle_right,← Category.assoc,swapDiagonal]; rfl
  · rw [flipFace,triangle_diag,← flatComp]
    rfl

lemma curryValue (X Y : Space.{u}) :
    curry (value X Y ≫ uMap Y) = (asMaps X Y).hom ≫ (ihom _).map (uMap Y) := by
  apply uncurry_injective
  rw [uncurry_curry,uncurry_natural_right]
  change _ = uncurry (curry ((β_ _ _).hom ≫ evaluate (𝟙 (lifted X Y)))) ≫ _
  rw [uncurry_curry]
  rfl

section
variable {C : SSet.{u}}
def ActionData (p x y : Vertex C) (f : mappingSpace p x ⊗ mappingSpace x y ⟶ mappingSpace p y) :=
  ∃ t : mappingSpace p x ⊗ mappingSpace x y ⟶ Tri C,
    t ≫ edgeRestriction _ 2 = fst _ _ ≫ forgetEndpoints _ _ ∧
    t ≫ edgeRestriction _ 0 = snd _ _ ≫ forgetEndpoints _ _ ∧
    t ≫ edgeRestriction _ 1 = f ≫ forgetEndpoints _ _

lemma chooseAction [C.Quasicategory] (p x y : Vertex C) : ∃ f, ActionData p x y f := by
  let l := fst (mappingSpace p x) (mappingSpace x y)
  let r := snd (mappingSpace p x) (mappingSpace x y)
  obtain ⟨t,u,v⟩ := Comparison.compose (l ≫ forgetEndpoints _ _) (r ≫ forgetEndpoints _ _)
    ((MappingUniversal.mem l).2.trans (MappingUniversal.mem r).1.symm)
  exact ⟨restrictTo _ (by rw [(faceEnds t).1,u,(MappingUniversal.mem l).1])
    (by rw [(faceEnds t).2.1,v,(MappingUniversal.mem r).2]),t,u,v,rfl⟩

end

lemma curryWeak (X Y : Space.{u}) (f : pts X ⊗ mappingSpace (vertex X) (vertex Y) ⟶ pts Y)
    (hf : ActionData unitV (vertex X) (vertex Y) f) : WeakEquivalence (curry f) := by
  have := MotMapping.spaces.{u}.1
  have hx : X.val.KanComplex := X.property
  have hy : Y.val.KanComplex := Y.property
  have := liftKan X.val
  have := liftKan Y.val
  have := liftedKan X Y
  have := mappingKan unitV (vertex X)
  have := mappingKan unitV (vertex Y)
  have := mappingKan (vertex X) (vertex Y)
  obtain ⟨t,l,r,d⟩ := hf
  obtain ⟨v,vl,vr,vd⟩ := triModel X Y
  let a : lifted X Y ⟶ mappingSpace (vertex X) (vertex Y) := reverse (vertex X) (vertex Y)
  let g := uMap X ⊗ₘ a
  have e : Rel (g ≫ f) (value X Y ≫ uMap Y) := by
    apply sameSides (g ≫ t) v
    · rw [Category.assoc,d,Category.assoc]
    · exact vd
    · rw [Category.assoc,l,vl]
      rfl
    · rw [Category.assoc,r,vr]
      rfl
  have w : WeakEquivalence (curry (value X Y ≫ uMap Y)) := by
    rw [curryValue]
    exact (weakIso _).mpr ((anodyneIso _ (anodyneExtensions.of_isIso _)).comp
      ((weakIso _).mp (postWeak (up X.val) _ (uWeak Y))))
  have w' := (weakIso _).mpr ((moveIso (curryRel e)).mpr ((weakIso _).mp w))
  have eq : curry (g ≫ f) = a ≫ curry f ≫ (pre (uMap X)).app (pts Y) := by
    apply uncurry_injective
    rw [uncurry_curry,uncurry_natural_left,uncurry_pre_app,uncurry_curry]
    rfl
  rw [eq] at w'
  exact (weakCancelPost _ _ (preWeak _ _ (uWeak X))).mp
    (Realization.cancelPre a _ (reverseWeak X Y) w')

lemma actionWeak (p : Vertex Spaces.{u}) (hp : Diagram.objectSpace p = 𝟙_ SSet)
    (x y : Vertex Spaces.{u}) (f : mappingSpace p x ⊗ mappingSpace x y ⟶ mappingSpace p y)
    (hf : ActionData p x y f) : WeakEquivalence (curry f) := by
  have e : p = unitV := by
    refine (vertex_eq p).trans ?_
    exact congrArg vertex (show p.ob 0 = unitSpace from Subtype.ext hp)
  subst p
  revert f
  rw [vertex_eq x,vertex_eq y]
  intro f hf
  exact curryWeak _ _ f hf

variable {A T C : SSet.{u}}

lemma flipSurj (a : A ⊗ T ⟶ Tri C) : ∃ d, flipTri d = a := by
  refine ⟨curry (curry ((α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom ≫ uncurry a)),?_⟩
  rw [flipTri,uncurry_curry,uncurry_curry]
  change curry ((𝟙 _) ≫ uncurry a) = _
  rw [Category.id_comp,curry_uncurry]

lemma flipInj {a b : T ⟶ Tri (Mapping A C)} (e : flipTri a = flipTri b) : a = b := by
  apply uncurry_injective
  apply uncurry_injective
  exact (cancel_epi _).mp ((cancel_epi _).mp ((cancel_epi _).mp (curry_injective e)))

open MotMappingPointwise.Border (frozen frozenEq swapEnd swapSurj swapInj swapLeft)

abbrev constMap (A : SSet.{u}) (x y : Vertex C) :=
  mappingSpace (frozen A x) (frozen A y)

def mapIso (A : SSet.{u}) (x y : Vertex C) : constMap A x y ≅ Mapping A (mappingSpace x y) :=
  (eqToIso (show constMap A x y =
    mappingSpace (Named (SSet.const (X := A) x)) (Named (SSet.const (X := A) y)) by
      unfold constMap frozen; rw [diagonalNamed,diagonalNamed])) ≪≫ constantMaps A x y

lemma unmap (x y : Vertex C) (g : T ⟶ constMap A x y) :
    uncurry (g ≫ (mapIso A x y).hom) ≫ forgetEndpoints _ _ =
      MotMappingPointwise.Border.swap (g ≫ forgetEndpoints _ _) := by
  unfold mapIso
  rw [Iso.trans_hom,← Category.assoc]
  have q (b : T ⟶ mappingSpace (Named (SSet.const (X := A) x)) (Named (SSet.const (X := A) y))) :
      uncurry (b ≫ (constantMaps A x y).hom) ≫ forgetEndpoints _ _ =
        MotMappingPointwise.Border.swap (b ≫ forgetEndpoints _ _) := by
    rw [uncurry_natural_left]
    change (A ◁ b ≫ uncurry (curry _)) ≫ _ = _
    rw [uncurry_curry,Category.assoc,swapLeft _ b]
    rfl
  rw [q,Category.assoc]
  suffices h : (eqToIso (show constMap A x y =
    mappingSpace (Named (SSet.const (X := A) x)) (Named (SSet.const (X := A) y)) by
      unfold constMap frozen; rw [diagonalNamed,diagonalNamed])).hom ≫ forgetEndpoints _ _ =
        forgetEndpoints (frozen A x) (frozen A y) by rw [h]
  have aux {a b c d : Vertex (Mapping A C)} (ha : a = c) (hb : b = d)
      (e : mappingSpace a b = mappingSpace c d) :
      (eqToIso e).hom ≫ forgetEndpoints c d = forgetEndpoints a b := by subst c d; simp
  exact aux (diagonalNamed A x) (diagonalNamed A y) _

def unitArrow (p x : Vertex C) : 𝟙_ SSet ⟶ Arr (Mapping (mappingSpace p x) C) :=
    (swapSurj (A := 𝟙_ SSet) (J := mappingSpace p x)
      (fst _ _ ≫ forgetEndpoints p x)).choose

lemma unitFormula (p x : Vertex C) :
    MotMappingPointwise.Border.swap (unitArrow p x) = fst _ _ ≫ forgetEndpoints p x :=
  (swapSurj _).choose_spec

lemma unitEnds (p x : Vertex C) :
    unitArrow p x ≫ src _ = SSet.const (frozen _ p) ∧
    unitArrow p x ≫ tgt _ = SSet.const (frozen _ x) := by
  constructor
  · apply uncurry_injective
    rw [src,← swapEnd,unitFormula,frozenEq]
    exact (MappingUniversal.mem (fst _ _)).1
  · apply uncurry_injective
    rw [tgt,← swapEnd,unitFormula,frozenEq]
    exact (MappingUniversal.mem (fst _ _)).2

abbrev unitPoint (p x : Vertex C) := (unitArrow p x).app (op ⦋0⦌) PUnit.unit
lemma unitConst (p x : Vertex C) (T : SSet.{u}) :
    SSet.const (X := T) (unitPoint p x) = toUnit _ ≫ unitArrow p x := by
  rw [show toUnit T = SSet.const (Y := 𝟙_ SSet) PUnit.unit from
    SemiCartesianMonoidalCategory.toUnit_unique _ _,SSet.const_comp]

def pointedColimit (p x : Vertex C) :
    Vertex (paths (SSet.const (frozen (mappingSpace p x) p)) (diagonal (mappingSpace p x) C)) :=
  ⟨(x,unitPoint p x),by
    apply Prod.ext
    · exact (constVertex _ _).trans ((congrArg (fun a => a.app (op ⦋0⦌) PUnit.unit)
        (unitEnds p x).1).trans (constVertex _ _)).symm
    · exact ((congrArg (fun a => a.app (op ⦋0⦌) PUnit.unit)
        (unitEnds p x).2).trans (constVertex _ _)).symm⟩

lemma initialPoint (p : Vertex Spaces.{u}) (hp : Diagram.objectSpace p = 𝟙_ SSet)
    (x : Vertex Spaces.{u}) : ∀ z, Contractible (mappingSpace (pointedColimit p x) z) := by
  let K := mappingSpace p x
  have := MotMapping.spaces.{u}.1
  have := MotMapping.exponentials.{u+1}.2 K Spaces.{u}
  apply (initial_iff_pointAction (frozen K p) (diagonal K _) (pointedColimit p x)).mpr
  intro y
  change pointAction (diagonal K _) x y (frozen K p) (unitPoint p x)
  obtain ⟨f,hf⟩ := chooseAction p x y
  have hw := actionWeak p hp x y f hf
  obtain ⟨t,l,r,d⟩ := hf
  obtain ⟨v,hv⟩ := flipSurj t
  let e := curry f ≫ (mapIso K p y).inv
  refine ⟨e,v,weakPostIso hw (mapIso K p y).symm,?_,?_,?_⟩
  · apply swapInj
    rw [← flipFace,hv,l,unitConst,swapLeft,unitFormula,whiskerLeft_fst_assoc]
  · apply swapInj
    rw [← flipFace,hv,r,swapDiagonal]
  · apply swapInj
    change _ = MotMappingPointwise.Border.swap (e ≫ forgetEndpoints (frozen K p) (frozen K y))
    rw [← flipFace,hv,d,← unmap]
    unfold e
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,uncurry_curry]
end GeoVolumeTwo.MotYoneda.Pointed.Action

namespace GeoVolumeTwo.MotYoneda.Pointed.Classifier
open Mot Mot.MappingUniversal MotMappingCore Pointwise Comparison SSet
open MotMappingPointwise.Border Action
variable {C : SSet.{u}} {p x y : Vertex C} {m : SimplexCategoryᵒᵖ}

private abbrev zeroMap (m : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ m :=
  (m.unop.const ⦋0⦌ 0).op

private lemma zeroUnique (f : op ⦋0⦌ ⟶ m) : f = zeroMap m :=
  Quiver.Hom.unop_inj (Subsingleton.elim _ _)

private lemma asInput (w : (mappingSpace p x).obj m) :
    Input p x (zeroMap m) w.val.2 :=
  ⟨(congrArg Prod.fst w.property).symm, (congrArg Prod.snd w.property).symm⟩

private def asPoint (f : op ⦋0⦌ ⟶ m) (w : (Arr C).obj m) (h : Input p x f w) :
    (mappingSpace p x).obj m :=
  ⟨(PUnit.unit,w), by
    rw [zeroUnique f] at h
    exact Prod.ext h.1.symm h.2.symm⟩

/-- Read a vertex as a simplicial map on the space of points. -/
def vertexMap (z : Vertex (output p : SSet)) :
    mappingSpace p z.val.x ⟶ mappingSpace p z.val.y where
  app n := ↾fun w => asPoint (zeroMap n) _ (z.property _ _ (asInput w))
  naturality n m g := by
    apply ConcreteCategory.hom_ext
    intro w
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · let k := asInput ((mappingSpace p z.val.x).map g w)
      have e := z.val.nat (zeroMap n) _ (asInput w) g
      rw [zeroUnique (zeroMap n ≫ g)] at e
      exact e k

private def triangles (t : mappingSpace p x ⟶ Tri C) (y : Vertex C) :
    Family p (Tri C) (op ⦋0⦌) where
  x := x
  y := y
  get f w h := t.app _ (asPoint f w h)
  nat f w h _ g _k := NatTrans.naturality_apply t g (asPoint f w h)

private lemma liftVertex (z : Vertex (output p : SSet))
    (a : 𝟙_ SSet ⟶ mappingSpace z.val.x z.val.y)
    (t : mappingSpace p z.val.x ⟶ Tri C)
    (l : t ≫ edgeRestriction C 2 = forgetEndpoints _ _)
    (r : t ≫ edgeRestriction C 0 = toUnit _ ≫ a ≫ forgetEndpoints _ _)
    (d : t ≫ edgeRestriction C 1 = vertexMap z ≫ forgetEndpoints _ _) :
    ∃ v, (project p).app (op ⦋0⦌) v = z := by
  let b := a ≫ forgetEndpoints _ _
  let u := b.app (op ⦋0⦌) PUnit.unit
  have e : (edgeFam 1 p).app _ (triangles t z.val.y) = z.val := by
    refine Family.ext rfl rfl ?_
    intro m f w h k
    obtain rfl := zeroUnique f
    exact congrArg (fun q => q.app m (asPoint (zeroMap m) w k)) d
  have v : Valid u (triangles t z.val.y) := by
    refine ⟨?_,?_,?_⟩
    · exact (congrArg (fun q => q.app (op ⦋0⦌) PUnit.unit)
        (MappingUniversal.mem a).1).trans (constVertex _ _)
    · exact (congrArg (fun q => q.app (op ⦋0⦌) PUnit.unit)
        (MappingUniversal.mem a).2).trans (constVertex _ _)
    intro m f w h
    refine ⟨congrArg (fun q => q.app m (asPoint f w h)) l,?_⟩
    exact (congrArg (fun q => q.app m (asPoint f w h)) r).trans
      (NatTrans.naturality_apply b f PUnit.unit)
  exact ⟨⟨(u,triangles t z.val.y),v,show (edgeFam 1 p).app _ (triangles t z.val.y) ∈
    (output p).obj _ by rw [e]; exact z.property⟩,Subtype.ext e⟩

/-- The identity family of points is initial, so any prescribed diagonal
factors through a single arrow, with a coherent choice of triangles. -/
lemma factorPoints (p : Vertex Spaces.{u}) (hp : Diagram.objectSpace p = 𝟙_ SSet)
    (x y : Vertex Spaces.{u}) (b : mappingSpace p x ⟶ mappingSpace p y) :
    ∃ (a : 𝟙_ SSet ⟶ mappingSpace x y) (t : mappingSpace p x ⟶ Tri Spaces.{u}),
      t ≫ edgeRestriction _ 2 = forgetEndpoints _ _ ∧
      t ≫ edgeRestriction _ 0 = toUnit _ ≫ a ≫ forgetEndpoints _ _ ∧
      t ≫ edgeRestriction _ 1 = b ≫ forgetEndpoints _ _ := by
  let K := mappingSpace p x
  let g := diagonal K Spaces.{u}
  let f := SSet.const (X := Spaces.{u}) (frozen K p)
  let q := curry (fst K (𝟙_ SSet) ≫ b) ≫ (mapIso K p y).inv
  have hq : ∃ z : 𝟙_ SSet ⟶ fiberAt f g y, z ≫ inc f g y =
      q ≫ forgetEndpoints _ _ := by
    unfold inc fiberAt f
    rw [constVertex]
    exact ⟨q,rfl⟩
  obtain ⟨z,hz⟩ := hq
  have := MotMapping.spaces.{u}.1
  have := MotMapping.exponentials.{u+1}.2 K Spaces.{u}
  let U : (𝟙_ SSet.{u+1}).Subcomplex := ⊥
  obtain ⟨a,v,_,_,l,r,d⟩ := MotMappingPointwise.triangleCol U.ι (frozen K p) g
    (pointedColimit p x) (initialPoint p hp x) y
    (Subcomplex.isInitialBot.to _) (Subcomplex.isInitialBot.to _)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
    z (Subcomplex.isInitialBot.hom_ext _ _)
  refine ⟨a,(ρ_ K).inv ≫ flipTri v,?_,?_,?_⟩
  · change v ≫ edgeRestriction _ 2 = SSet.const (unitPoint p x) at l
    rw [Category.assoc,flipFace,l,unitConst,swapLeft,unitFormula,whiskerLeft_fst_assoc]
    rfl
  · unfold g at r
    rw [Category.assoc,flipFace,r,swapDiagonal]
    rfl
  · rw [Category.assoc,flipFace,d,hz,← unmap]
    unfold q
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,uncurry_curry]
    rfl

theorem vertexSurjective (p : Vertex Spaces.{u}) (hp : Diagram.objectSpace p = 𝟙_ SSet) :
    Function.Surjective ((project p).app (op ⦋0⦌)) := by
  intro z
  obtain ⟨a,t,l,r,d⟩ := factorPoints p hp _ _ (vertexMap z)
  exact liftVertex z a t l r d

end GeoVolumeTwo.MotYoneda.Pointed.Classifier
