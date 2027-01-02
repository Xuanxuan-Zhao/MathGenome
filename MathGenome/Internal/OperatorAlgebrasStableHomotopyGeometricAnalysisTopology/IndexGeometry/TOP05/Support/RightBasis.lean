import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Compactness
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Triangles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Theories
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result2_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RightBasis

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical DirectSum
universe u
namespace IndexGeometry.TOP05.RightBasis
open RightBasisSpec TheoriesSpec
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

section
variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C]
  {E X Y Z T U : C} [MonObj E]

lemma assoc (a : U ⟶ T ⊗ E) (x : T ⟶ X ⊗ E) :
    extend E (a ≫ extend E x) = extend E a ≫ extend E x := by
  simp only [extend, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, MonObj.mul_assoc,
    whiskerLeft_comp, pentagon_assoc, whiskerLeft_comp, ← associator_naturality_right_assoc,
    associator_naturality_left_assoc, whisker_exchange_assoc]


/-- Restriction along the free generator recovers the original representative. -/
lemma onGenerator (x : T ⟶ X ⊗ E) :
    (ρ_ T).inv ≫ T ◁ MonObj.one ≫ extend E x = x := by
  rw [extend,whisker_exchange_assoc,associator_naturality_right_assoc,
    ← whiskerLeft_comp,MonObj.mul_one,← rightUnitor_tensor_hom,
    ← Category.assoc,← rightUnitor_inv_naturality]
  simp

/-- The free generator extends to the identity of the shifted coefficient object. -/
lemma extendGenerator (T E : C) [MonObj E] :
    extend E ((ρ_ T).inv ≫ T ◁ MonObj.one) = 𝟙 (T ⊗ E) := by
  rw [extend,comp_whiskerRight,Category.assoc,associator_naturality_middle_assoc,
    ← whiskerLeft_comp,MonObj.one_mul,triangle,← comp_whiskerRight,Iso.inv_hom_id,
    id_whiskerRight]

/-- An ordinary coefficient a acts by smashing x with a and multiplying.
The input is written with its two sphere factors still separate. -/
lemma onCoefficient (x : T ⟶ X ⊗ E) (a : U ⟶ E) :
    T ◁ a ≫ extend E x = (x ⊗ₘ a) ≫ (α_ X E E).hom ≫ X ◁ MonObj.mul := by
  rw [extend,tensorHom_def',Category.assoc]

/-- On suspending a representative y, the external pairing is exactly
the ordered smash of the two representatives followed by multiplication. -/
lemma onRepresentative (x : T ⟶ X ⊗ E) (y : U ⟶ E ⊗ Y) :
    T ◁ y ≫ (α_ T E Y).inv ≫ extend E x ▷ Y =
      (x ⊗ₘ y) ≫ (α_ (X ⊗ E) E Y).inv ≫
        ((α_ X E E).hom ≫ X ◁ MonObj.mul) ▷ Y := by
  rw [extend,comp_whiskerRight,tensorHom_def',Category.assoc,
    associator_inv_naturality_left_assoc]
lemma natural (x : T ⟶ X ⊗ E) (f : X ⟶ Z) :
    extend E (x ≫ f ▷ E) = extend E x ≫ f ▷ E := by
  simp only [extend,comp_whiskerRight,Category.assoc,associator_naturality_left_assoc,
    whisker_exchange]

variable [Preadditive C] (S : ℤ → C) [∀ Y : C, (tensorRight Y).Additive]

lemma balanced (E : C) [MonObj E] (X Y : C) (n : ℤ) :
    Balanced E S X Y n (external E S X Y n) := by
  constructor
  · intro j x z
    have add {A B : C} (f g : A ⟶ B) (D : C) :
        (f + g) ▷ D = f ▷ D + g ▷ D := (tensorRight D).map_add
    apply AddMonoidHom.ext
    intro y
    change y ≫ extend E (x+z) ▷ Y = (y ≫ extend E x ▷ Y) + (y ≫ extend E z ▷ Y)
    simp only [extend,add,Preadditive.add_comp,Preadditive.comp_add]
  · intro j k x a y
    change y ≫ extend E (a ≫ extend E x) ▷ Y = (y ≫ extend E a ▷ Y) ≫ extend E x ▷ Y
    rw [assoc,comp_whiskerRight,Category.assoc]

def CompactFamily : Prop :=
  ∀ {I : Type u} {D : I → C} {A : C} (i : ∀ k, D k ⟶ A),
    IsColimit (Cofan.mk A i) → ∀ n,
      Function.Bijective (DirectSum.toAddMonoid fun k => post (S n) (i k))

variable {S} {I : Type u} {d : I → ℤ} {b : ∀ i, S (d i) ⟶ X ⊗ E}

lemma universal (hb : Basis E S d b) (Y : C) (n : ℤ)
    (hs : Function.Bijective (DirectSum.toAddMonoid fun i => external E S X Y n (d i) (b i)))
    (B : Type (u+1)) [AddCommGroup B] (p) (hp : Balanced E S X Y n (B := B) p) :
    ∃! h : (S n ⟶ (X ⊗ E) ⊗ Y) →+ B,
        ∀ j x y, h (external E S X Y n j x y) = p j x y := by
  let e := AddEquiv.ofBijective _ hs
  let h := (DirectSum.toAddMonoid fun i => p (d i) (b i)).comp e.symm.toAddMonoidHom
  have he i y : e (DirectSum.of _ i y) = external E S X Y n (d i) (b i) y :=
    DirectSum.toAddMonoid_of (fun i => external E S X Y n (d i) (b i)) i y
  have hh i y : h (external E S X Y n (d i) (b i) y) = p (d i) (b i) y := by
    rw [← he]
    simp [h]
  refine ⟨h, ?_, ?_⟩
  · intro j x y
    have q := balanced S E X Y n
    obtain ⟨v,rfl⟩ := (hb j).surjective x
    induction v using DirectSum.induction_on with
    | zero =>
      rw [map_zero]
      have z := hp.1 j 0 0
      have w := q.1 j 0 0
      rw [zero_add] at z w
      rw [add_left_cancel (show p j 0 + p j 0 = p j 0 + 0 by rw [← z,add_zero]),
        add_left_cancel (show external E S X Y n j 0 + external E S X Y n j 0 =
          external E S X Y n j 0 + 0 by rw [← w,add_zero])]
      simp
    | of i a =>
      rw [DirectSum.toAddMonoid_of]
      change h (external E S X Y n j (a ≫ extend E (b i)) y) = p j (a ≫ extend E (b i)) y
      rw [q.2,hp.2,hh]
    | add v w iv iw =>
      rw [map_add,q.1,hp.1,AddMonoidHom.add_apply,AddMonoidHom.add_apply,map_add,iv,iw]
  · intro g hg
    apply AddMonoidHom.ext
    intro x
    obtain ⟨v,rfl⟩ := e.surjective x
    induction v using DirectSum.induction_on with
    | zero => simp
    | of i a => rw [he,hg,hh]
    | add v w iv iw => rw [map_add,map_add,map_add,iv,iw]

def Detects (S : ℤ → C) : Prop :=
  ∀ {A B : C} (f : A ⟶ B), (∀ n, Function.Bijective (post (S n) f)) → IsIso f

lemma wedge [HasCoproducts.{u} C] (hc : CompactFamily S) (hd : Detects S)
    (hb : Basis E S d b) :
    Nonempty (IsColimit (Cofan.mk (X ⊗ E) (fun i => extend E (b i)))) := by
  let D i := S (d i) ⊗ E
  let f : ∐ D ⟶ X ⊗ E := Sigma.desc fun i => extend E (b i)
  have hf i : Sigma.ι D i ≫ f = extend E (b i) := Sigma.ι_comp_desc _ _
  have hi : IsIso f := by
    apply hd
    intro n
    let m := DirectSum.toAddMonoid fun i => post (S n) (Sigma.ι D i)
    have hm : Function.Bijective m := hc (Sigma.ι D) (coproductIsCoproduct D) n
    have eq : (post (S n) f).comp m =
        DirectSum.toAddMonoid fun i => post (S n) (extend E (b i)) := by
      apply DirectSum.addHom_ext
      intro i x
      simp only [m,D,AddMonoidHom.comp_apply,DirectSum.toAddMonoid_of]
      exact (Category.assoc x _ f).trans (congrArg (x ≫ ·) (hf i))
    have hh := hb n
    rw [← eq] at hh
    constructor
    · intro x y e
      obtain ⟨v,rfl⟩ := hm.2 x
      obtain ⟨w,rfl⟩ := hm.2 y
      exact congrArg m (hh.1 e)
    · intro x
      obtain ⟨v,hv⟩ := hh.2 x
      exact ⟨m v,hv⟩
  exact ⟨IsColimit.ofIsoColimit (coproductIsCoproduct D) (Cofan.ext (asIso f) hf)⟩

lemma comparison [HasCoproducts.{u} C] [∀ Y : C, (tensorRight Y).IsLeftAdjoint]
    (hc : CompactFamily S) (hd : Detects S) (E : C) [MonObj E] (X : C) : Comparison E S X := by
  intro I d b hb
  obtain ⟨hw⟩ := wedge hc hd hb
  refine ⟨⟨hw⟩, ?_, ?_⟩
  · intro Y n
    have hm := isColimitCofanMkObjOfIsColimit (tensorRight Y) (fun i => S (d i) ⊗ E)
      (fun i => extend E (b i)) hw
    exact ⟨balanced S E X Y n, universal hb Y n (hc _ hm n)⟩
  · intro Z Y W f g n j x y
    change (y ≫ extend E x ▷ Y) ≫ _ = (y ≫ _) ≫ extend E (x ≫ f ▷ E) ▷ W
    rw [natural,comp_whiskerRight,tensorHom_def',Category.assoc,Category.assoc,
      whisker_exchange_assoc]
end

section
variable {C D : Type (u+1)} [Category.{u+1} C] [Category.{u+1} D] [Preadditive C]
    (F : C ⥤ D) (P : ℤ → D ⥤ AddCommGrpCat.{u}) (S : ℤ → C)
    (e : ∀ n X, (S n ⟶ X) ≃+ (P n).obj (F.obj X))
    (nat : ∀ n X Y (f : X ⟶ Y) a, e n Y (a ≫ f) = (P n).map (F.map f) (e n X a))
include e nat

lemma detectTransfer [F.IsEquivalence]
    (hd : ∀ {A B : D} (f : A ⟶ B), (∀ n, IsIso ((P n).map f)) → IsIso f) :
    Detects S := by
  intro A B f h
  have : IsIso (F.map f) := by
    apply hd
    intro n
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    have eq : (fun x => (P n).map (F.map f) x) =
        (e n B) ∘ post (S n) f ∘ (e n A).symm := by
      funext x
      change _ = e n B ((e n A).symm x ≫ f)
      rw [nat,AddEquiv.apply_symm_apply]
    rw [show ⇑((P n).map (F.map f)) = _ from eq]
    exact (e n B).bijective.comp ((h n).comp (e n A).symm.bijective)
  exact isIso_of_reflects_iso f F

lemma compactTransfer [F.IsEquivalence]
    (hc : ∀ {I : Type u} {D' : I → D} {c : Cofan D'}, IsColimit c → ∀ n,
      Function.Bijective (DirectSum.toAddMonoid fun i => ((P n).map (c.inj i)).hom)) :
    CompactFamily S := by
  intro I A T i hi n
  have hm := isColimitCofanMkObjOfIsColimit F A i hi
  let m := DirectSum.map fun k => (e n (A k)).toAddMonoidHom
  have mb : Function.Bijective m :=
    ⟨(DirectSum.map_injective _).mpr (fun k => (e n (A k)).injective),
     (DirectSum.map_surjective _).mpr (fun k => (e n (A k)).surjective)⟩
  let l := DirectSum.toAddMonoid fun k => post (S n) (i k)
  let r := DirectSum.toAddMonoid fun k => ((P n).map (F.map (i k))).hom
  have eq : (e n T).toAddMonoidHom.comp l = r.comp m := by
    apply DirectSum.addHom_ext
    intro k x
    simp only [m,l,r,AddMonoidHom.comp_apply,DirectSum.toAddMonoid_of,DirectSum.map_of]
    exact nat n _ _ (i k) x
  have h : Function.Bijective ((e n T).toAddMonoidHom.comp l) := by
    rw [eq]
    exact (hc hm n).comp mb
  exact ⟨fun _ _ w => h.1 (congrArg (e n T) w), fun x => by
    obtain ⟨y,hy⟩ := h.2 (e n T x)
    exact ⟨y,(e n T).injective hy⟩⟩
end

open HomotopicalAlgebra OrthogonalComparison ConvolutionSpec OrthogonalSpec
open DerivedSmash
section
open IndexGeometry.TOP05.Convolution JointGeometry.Spectra.Specs

/-- The Day universal pairing gives closedness for any of the presentations. -/
lemma closed (P : Presentation.{u}) :
    letI := P.strict
    Nonempty (MonoidalClosed Sp.{u}) := by
  let := P.strict
  let := P.sym
  refine ⟨⟨fun B => ?_⟩⟩
  let e (A C : Sp.{u}) : ((tensorRight B).obj A ⟶ C) ≃ (A ⟶ obj (internal B C)) :=
    (dayEquiv (P.d A B)).trans (endEquiv (internal B C)).symm
  have hn (X A C : Sp.{u}) (f : X ⟶ A) (g : (tensorRight B).obj A ⟶ C) :
      e X C ((tensorRight B).map f ≫ g) = f ≫ e A C g := by
    apply Map.ext
    funext a
    apply BasedMap.ext
    intro x
    apply sectionExt
    intro b y
    have h := P.maps f (𝟙 B) a b x y
    rw [tensorHom_id] at h
    exact congrArg ((show Map (A ⊗ B) C from g).level _) h
  let R := Adjunction.rightAdjointOfEquiv (F := tensorRight B)
    (G_obj := fun C => obj (internal B C)) e hn
  let a : tensorRight B ⊣ R := Adjunction.adjunctionOfEquivRight e hn
  exact ⟨R,a.ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight B).symm⟩
end

lemma leftAdjoints (P : Presentation.{u}) :
    letI := P.derived
    ∀ Y : Ho.{u}, (tensorRight Y).IsLeftAdjoint := by
  let := P.model
  let := P.strict
  let := P.sym
  let := P.closedCof
  let := P.derived
  let := P.braiding
  let := P.descent
  obtain ⟨cl⟩ := closed P
  let := cl
  let : orthQ.{u}.IsLocalization (weakEquivalences Sp.{u}) := by
    rw [P.weak_eq]
    infer_instance
  have box : BoxLaw Sp.{u} := boxOfDay P.weak_eq P.cof_eq P.d P.maps
  let F := CofibrantObject.ι ⋙ orthQ.{u}
  let := Localization.essSurj F (weakEquivalences (CofibrantObject Sp.{u}))
  intro Y
  obtain ⟨R,a,_⟩ := derivePair orthQ box (F.objPreimage Y)
  let i := (tensoringLeft Ho.{u}).mapIso (F.objObjPreimageIso Y)
  exact (a.ofNatIsoLeft (i ≪≫ BraidedCategory.tensorLeftIsoTensorRight Y)).isLeftAdjoint

section
open JointGeometry.Spectra.Specs IndexGeometry.TOP05.Sequential
lemma additiveTensor {C : Type (u+1)} [Category.{u+1} C] [Preadditive C]
    [HasCoproducts.{u} C] (F : C ⥤ C) [F.IsLeftAdjoint] : F.Additive := by
  let : HasFiniteCoproducts C := hasFiniteCoproducts_of_hasCoproducts C
  let : HasZeroObject C := Preadditive.hasZeroObject_of_hasCoproduct.{u} C
  let : HasBinaryBiproducts C := HasBinaryBiproducts.of_hasBinaryCoproducts
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  exact Functor.additive_of_preservesBinaryBiproducts F

def piIso (P : Presentation.{u}) (j : ℤ)
    (G : stableCategory.{u} ⥤ AddCommGrpCat.{u})
    (a : stableLocalization ⋙ G ≅ stableGroupFunctor j) :
    P.comparison.inverse ⋙ G ≅ homotopy j := by
  let R := restriction ⋙ stableGroupFunctor.{u} j
  let : Localization.Lifting orthQ orthWeak R (P.comparison.inverse ⋙ G) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight P.restricts.some G ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft restriction a⟩
  let : Localization.Lifting orthQ orthWeak R (homotopy j) :=
    ⟨Theories.homotopyOnRepresentative j⟩
  exact Localization.liftNatIso orthQ orthWeak R R _ _ (Iso.refl R)

open Triangles TriangleSpec

lemma whitehead {A B : stableCategory.{u}} (f : A ⟶ B)
    (hf : ∀ j, IsIso ((P j).map f)) : IsIso f := by
  obtain ⟨X,Y,g,s,t,hg⟩ := strictRepresentative f
  have hw : convenientStableEquivalence g := by
    intro j
    have h : IsIso ((P j).map (L.map g)) := by
      rw [hg,Functor.map_comp,Functor.map_comp]
      infer_instance
    have hh : IsIso ((L ⋙ P j).map g ≫ (πfac j).hom.app Y) := by
      rw [Functor.comp_map]
      infer_instance
    exact IsIso.of_isIso_fac_left ((πfac j).hom.naturality g).symm
  have : IsIso (L.map g) := convenientStableEquivalence.Q_inverts _ hw
  have : IsIso (f ≫ t.hom) := IsIso.of_isIso_fac_left hg.symm
  exact IsIso.of_isIso_fac_right (rfl : f ≫ t.hom = f ≫ t.hom)

def spheres (p : Presentation.{u}) (j : ℤ) : Ho.{u} :=
  p.comparison.functor.obj (L.obj (convenientShift j sphereSeq))

lemma coordinates (p : Presentation.{u}) [Preadditive stableCategory.{u}]
    [HasBinaryBiproducts stableCategory.{u}] [Preadditive Ho.{u}]
    [p.comparison.inverse.Additive] :
    ∃ e : ∀ j X, (spheres p j ⟶ X) ≃+ (P j).obj (p.comparison.inverse.obj X),
      ∀ j X Y (f : X ⟶ Y) a, e j Y (a ≫ f) = (P j).map (p.comparison.inverse.map f) (e j X a) := by
  let A j := L.obj (convenientShift j sphereSeq.{u})
  choose x hx using repAll.{u}
  let F := p.comparison.inverse
  let η j := p.comparison.unitIso.hom.app (A j)
  let m (j : ℤ) (X : Ho.{u}) : (spheres p j ⟶ X) ≃+ (A j ⟶ F.obj X) :=
    { toEquiv := p.comparison.toAdjunction.homEquiv (A j) X
      map_add' := by
        intro a b
        change η j ≫ F.map (a+b) = (η j ≫ F.map a) + (η j ≫ F.map b)
        rw [Functor.map_add,Preadditive.comp_add] }
  let r (j : ℤ) (X : stableCategory.{u}) : (A j ⟶ X) ≃+ (P j).obj X :=
    { toEquiv := Equiv.ofBijective _ (hx j X)
      map_add' := addEval (P j) (A j) (x j) (hx j) X }
  refine ⟨fun j X => (m j X).trans (r j (F.obj X)), ?_⟩
  intro j X Y f a
  change (P j).map (η j ≫ F.map (a ≫ f)) (x j) =
    (P j).map (F.map f) ((P j).map (η j ≫ F.map a) (x j))
  rw [F.map_comp,← Category.assoc,Functor.map_comp,ConcreteCategory.comp_apply]

lemma coproducts : HasCoproducts.{u} stableCategory.{u} := by
  have ex {J : Type u} (D : J → stableCategory.{u}) :
      ∃ c : Cofan D, Nonempty (IsColimit c) := by
    choose E he using fun i => (Localization.Construction.objEquiv
      convenientStableEquivalence).surjective (D i)
    change ∀ i, L.obj (E i) = D i at he
    have hd : (fun i => L.obj (E i)) = D := funext he
    subst D
    obtain ⟨C,q,_,_,a,_,ha⟩ := Compactness.derivedWedge E
    exact ⟨Cofan.mk _ a,ha⟩
  exact hasCoproducts_of_colimit_cofans (fun D => (ex D).choose)
    (fun D => (ex D).choose_spec.some)

theorem result : RightBasisSpec.result.{u} := by
  intro p
  let := p.derived
  let F := p.comparison.inverse
  let := coproducts.{u}
  let : HasCoproducts.{u} Ho.{u} := fun J =>
    Adjunction.hasColimitsOfShape_of_equivalence F
  obtain ⟨pr,_⟩ := Triangles.additive.{u}
  let := pr
  let : HasFiniteCoproducts stableCategory.{u} := hasFiniteCoproducts_of_hasCoproducts _
  let : HasBinaryBiproducts stableCategory.{u} := HasBinaryBiproducts.of_hasBinaryCoproducts
  let a := Preadditive.ofFullyFaithful p.comparison.fullyFaithfulInverse
  let : F.Additive := p.comparison.fullyFaithfulInverse.additive_ofFullyFaithful
  obtain ⟨e,he⟩ := coordinates p
  have hd : Detects (spheres p) := detectTransfer F P (spheres p) e he whitehead
  have hc : CompactFamily (spheres p) := compactTransfer F P (spheres p) e he Compactness.piCoproduct
  let i j := piIso p j (P j) (πfac j)
  refine ⟨a,spheres p,fun j X => (e j X).trans ((i j).app X).addCommGroupIsoToAddEquiv,?_,?_⟩
  · intro j X Y f x
    change (i j).hom.app Y (e j Y (x ≫ f)) = (homotopy j).map f ((i j).hom.app X (e j X x))
    rw [he]
    exact ConcreteCategory.congr_hom ((i j).hom.naturality f) _
  · intro E m
    let adj := leftAdjoints p
    let add := fun Y : Ho.{u} => additiveTensor (tensorRight Y)
    refine ⟨comparison hc hd E,comparison hc hd E E,?_,?_⟩
    · rw [etaL,Category.assoc,MonObj.mul_one,Iso.inv_hom_id]
    · rw [etaR,Category.assoc,MonObj.one_mul,Iso.inv_hom_id]
end
end IndexGeometry.TOP05.RightBasis
