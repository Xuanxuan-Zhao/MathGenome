import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ModuleStability
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ModuleCofiberTriangles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpectralSphereProducts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Telescope
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Triangles
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.Localization.Monoidal.Functor
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Stability of modules over a commutative orthogonal ring spectrum

The free unit induces coaddition by taking its diagonal and tensoring with a
module. We descend the braided free functor along cofibrant spectra and
compare the resulting action with the strict balanced action. Tensoring
with free shifted spheres gives the suspension equivalences. The module
cofiber comparison and preservation of countable wedges then give a
single telescope cocone with all its shifted spectral presentations.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory
namespace IndexGeometry.TOP05.ModuleStability
open ModuleStabilitySpec TelescopeSpec TriangleSpec
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
section
variable {C : Type v} [Category.{w} C] [Preadditive C]
  {D : J.{u} ⥤ C} {X Z : C} {a : ∀ i, D.obj i ⟶ X}

/-- Restriction to summands, with the additive structure. -/
def summands (h : IsColimit (Cofan.mk _ a)) (Y : C) :
    (X ⟶ Y) ≃+ (∀ i, D.obj i ⟶ Y) where
  toFun f i := a i ≫ f
  invFun := Cofan.IsColimit.desc h
  left_inv _ := Cofan.IsColimit.hom_ext h _ _ (fun i => Cofan.IsColimit.fac h _ i)
  right_inv y := funext (Cofan.IsColimit.fac h y)
  map_add' _ _ := funext fun _ => Preadditive.comp_add _ _ _ _ _ _

theorem exact_of_difference (S : C ≌ C) [S.functor.Additive]
    (h : IsColimit (Cofan.mk _ a)) (f : X ⟶ X)
    (hf : ∀ i, a i ≫ f = a i - D.map (step i) ≫ a (next i))
    (g : X ⟶ Z) (d : Z ⟶ S.functor.obj X) (tri : triangle S.functor f g d)
    (c : Cocone D) (e : c.pt ≅ Z) (he : ∀ i, c.ι.app i ≫ e.hom = a i ≫ g) :
    exactTel S.inverse c := by
  intro Y
  let r := fun T => summands (D := D) h T
  have comm (T : C) (y : X ⟶ T) : r T (f ≫ y) = diff D T (r T y) := by
    funext i
    change a i ≫ f ≫ y = a i ≫ y - D.map (step i) ≫ a (next i) ≫ y
    rw [← Category.assoc,hf,Preadditive.sub_comp,Category.assoc]
  let b := (S.toAdjunction.homAddEquiv X Y).trans (r (S.inverse.obj Y))
  have commS (y : S.functor.obj X ⟶ Y) :
      b (S.functor.map f ≫ y) = diff D (S.inverse.obj Y) (b y) := by
    change r _ (S.toAdjunction.homEquiv _ _ _) = _
    rw [Adjunction.homEquiv_naturality_left,comm]
    rfl
  let l := (Preadditive.leftComp Y (e.hom ≫ d)).comp b.symm.toAddMonoidHom
  have rest (y : c.pt ⟶ Y) :
      (fun i => c.ι.app i ≫ y) = r Y (g ≫ e.inv ≫ y) := by
    funext i
    change _ = a i ≫ g ≫ e.inv ≫ y
    rw [← Category.assoc,← he,Category.assoc,Iso.hom_inv_id_assoc]
  refine ⟨l,?_,?_,?_⟩
  · intro x
    obtain ⟨z,rfl⟩ := b.surjective x
    change (e.hom ≫ d) ≫ b.symm (b z) = 0 ↔ _
    rw [b.symm_apply_apply,Category.assoc,← cancel_epi e.inv,Iso.inv_hom_id_assoc,comp_zero,
      show d ≫ z = 0 ↔ _ from (tri.2.2 Y).1 z]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨b y,(commS y).symm⟩
    · rintro ⟨y,hy⟩
      obtain ⟨t,rfl⟩ := b.surjective y
      exact ⟨t,b.injective ((commS t).trans hy)⟩
  · intro y
    change (fun i => c.ι.app i ≫ y) = 0 ↔ _
    rw [rest,map_eq_zero_iff _ (r Y).injective,
      show g ≫ e.inv ≫ y = 0 ↔ _ from (tri.2.1 Y).1 _]
    constructor
    · rintro ⟨t,ht⟩
      refine ⟨b t,?_⟩
      change (e.hom ≫ d) ≫ b.symm (b t) = y
      change d ≫ t = e.inv ≫ y at ht
      rw [b.symm_apply_apply,Category.assoc,ht,Iso.hom_inv_id_assoc]
    · rintro ⟨t,rfl⟩
      refine ⟨b.symm t,?_⟩
      change _ = e.inv ≫ (e.hom ≫ d) ≫ _
      rw [Category.assoc,Iso.inv_hom_id_assoc]
      rfl
  · intro x
    obtain ⟨y,rfl⟩ := (r Y).surjective x
    rw [← comm,map_eq_zero_iff _ (r Y).injective,show f ≫ y = 0 ↔ _ from (tri.1 Y).1 _]
    constructor
    · rintro ⟨t,rfl⟩
      refine ⟨e.hom ≫ t,?_⟩
      change (fun i => c.ι.app i ≫ e.hom ≫ t) = _
      refine (rest (e.hom ≫ t)).trans ?_
      rw [Iso.inv_hom_id_assoc]
    · rintro ⟨t,ht⟩
      exact ⟨e.inv ≫ t,(r Y).injective ((rest t).symm.trans ht)⟩
end

section
variable {C : Type v} [Category.{w} C] [Preadditive C]
  {D : J.{u} ⥤ C} {X Z : C} {a : ∀ i, D.obj i ⟶ X}

/-- Killing the difference makes the inclusions into a cocone over the whole order. -/
def differenceCocone (f : X ⟶ X)
    (hf : ∀ i, a i ≫ f = a i - D.map (step i) ≫ a (next i))
    (g : X ⟶ Z) (hz : f ≫ g = 0) : Cocone D where
  pt := Z
  ι :=
    { app := fun i => a i ≫ g
      naturality := by
        intro i j p
        change D.map p ≫ a j ≫ g = (a i ≫ g) ≫ 𝟙 Z
        rw [Category.comp_id]
        have h : i.down ≤ j.down := (show i ≤ j from leOfHom p)
        obtain ⟨n⟩ := j
        change i.down ≤ n at h
        induction n,h using Nat.le_induction with
        | base =>
          rw [Subsingleton.elim p (𝟙 i),D.map_id,Category.id_comp]
        | succ n hn ih =>
          let r : i ⟶ (⟨n⟩ : J.{u}) := homOfLE hn
          have eq := congrArg (fun t => t ≫ g) (hf ⟨n⟩)
          rw [Category.assoc,hz,comp_zero,Preadditive.sub_comp,Category.assoc (D.map _)] at eq
          erw [Subsingleton.elim p (r ≫ step ⟨n⟩),D.map_comp,Category.assoc,
            ← sub_eq_zero.mp eq.symm,ih r] }

variable [Preadditive H.{u}]

theorem tel_of_cone (V : C ⥤ H.{u}) [V.Additive]
    (ha : IsColimit (Cofan.mk _ (fun i => V.map (a i))))
    (f : X ⟶ X) (hf : ∀ i, a i ≫ f = a i - D.map (step i) ≫ a (next i))
    (g : X ⟶ Z) (hz : f ≫ g = 0) (hc : conePair (V.map f) (V.map g)) :
    Tel _ (V.mapCocone (differenceCocone (D := D) f hf g hz)) := by
  obtain ⟨A,B,k,l,r,t,hk,ht⟩ := hc
  refine ⟨A,B,k,fun i => V.map (a i) ≫ l.hom,fun i => V.map (a i) ≫ r.hom,t.symm,
    ⟨IsColimit.ofIsoColimit ha (Cofan.ext l (fun _ => rfl))⟩,
    ⟨IsColimit.ofIsoColimit ha (Cofan.ext r (fun _ => rfl))⟩,?_,?_⟩
  · intro i
    change _ = _ - V.map (D.map (step i)) ≫ _
    rw [Category.assoc,← hk,← Category.assoc,← V.map_comp,hf,V.map_sub,V.map_comp,
      Preadditive.sub_comp,Category.assoc]
  · intro i
    change (V.map (a i) ≫ r.hom) ≫ _ ≫ t.inv = V.map (a i ≫ g)
    rw [Category.assoc,← Category.assoc r.hom,← ht,Category.assoc (V.map g),
      Iso.hom_inv_id,Category.comp_id,V.map_comp]

/-- A single cone of the difference works for all the comparison functors. -/
theorem buildTelescopes (V : C ⥤ H.{u}) [V.Additive]
    (S : ℤ → (C ≌ C)) [∀ n, (S n).functor.Additive]
    (wedges : ∀ D : J.{u} ⥤ C, ∃ (X : C) (a : ∀ i, D.obj i ⟶ X),
      Nonempty (IsColimit (Cofan.mk _ a)) ∧
      Nonempty (IsColimit (Cofan.mk _ (fun i => V.map (a i)))) ∧
      ∀ n, Nonempty (IsColimit (Cofan.mk _ (fun i => ((S n).functor ⋙ V).map (a i)))))
    (cones : ∀ (X : C) (f : X ⟶ X), ∃ (Z : C) (g : X ⟶ Z) (d : Z ⟶ (S 1).functor.obj X),
      triangle (S 1).functor f g d ∧ conePair (V.map f) (V.map g) ∧
      ∀ n, conePair (((S n).functor ⋙ V).map f) (((S n).functor ⋙ V).map g)) :
    telescopes V S := by
  intro D
  obtain ⟨X,a,⟨h⟩,⟨hv⟩,hs⟩ := wedges D
  let b := fun i => a i - D.map (step i) ≫ a (next i)
  let f := Cofan.IsColimit.desc h b
  have hf (i) : a i ≫ f = b i := Cofan.IsColimit.fac h b i
  obtain ⟨Z,g,d,tri,hg,hn⟩ := cones X f
  have hz : f ≫ g = 0 := ((tri.1 Z).1 g).mpr ⟨𝟙 _,Category.comp_id _⟩
  refine ⟨differenceCocone (D := D) (a := a) f hf g hz,
    exact_of_difference (S 1) h f hf g d tri _ (Iso.refl _) (fun i => Category.comp_id _),
    tel_of_cone (D := D) (a := a) V hv f hf g hz hg,fun n => ?_⟩
  exact tel_of_cone (D := D) (a := a) _ (hs n).some f hf g hz (hn n)
end

open OrthogonalSpec (restriction)
open ConvolutionSpec JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs

open ModuleCofiberTriangles (moduleInitial moduleTerminal localizedZero action linear unitLaw mulLaw)
open ModuleCofiberTriangles.FreeComparison (free adj onCofibrants spectrumLocalization
  moduleLocalization insertFree insertIso)
open ModuleCofiberTriangles.Wedges (epi)

theorem strictModel {C : Type v} [Category.{w} C] [ModelCategory C]
    {E : Type*} [Category* E] (Q : C ⥤ E) [Q.IsLocalization (weakEquivalences C)]
    (O : C) (ho : IsInitial O) (ht : IsTerminal O) {X Y : E} (f : X ⟶ Y) :
    ∃ (B C' D : C) (i : B ⟶ C') (q : C' ⟶ D) (a : X ≅ Q.obj B) (b : Y ≅ Q.obj C'),
      SmashSpec.cofiber i q ∧ f ≫ b.hom = a.hom ≫ Q.map i := by
  let P := CofibrantObject.ι ⋙ Q
  let T := FibrantObject.ι ⋙ Q
  let := Localization.essSurj P (weakEquivalences (CofibrantObject C))
  let := Localization.essSurj T (weakEquivalences (FibrantObject C))
  let B := P.objPreimage X
  let Z := T.objPreimage Y
  let a : X ≅ Q.obj B.obj := (P.objObjPreimageIso X).symm
  let b : Y ≅ Q.obj Z.obj := (T.objObjPreimageIso Y).symm
  obtain ⟨g,hg⟩ := map_surjective_of_isLocalization Q B.obj Z.obj (a.inv ≫ f ≫ b.hom)
  let m := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) g
  have := Localization.inverts Q (weakEquivalences C) m.p
    ((weakEquivalence_iff _).mp (by infer_instance))
  refine ⟨_,_,_,m.i,pushout.inl m.i (ht.from _),a,b ≪≫ (asIso (Q.map m.p)).symm,
    ⟨inferInstance,inferInstance,O,ho,_,_,IsPushout.of_hasPushout _ _⟩,?_⟩
  apply (cancel_mono (Q.map m.p)).mp
  simp [← Q.map_comp,m.fac,hg]

open OrthogonalComparison
theorem moduleModels [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}] [MonoidalClosed Sp.{u}]
    (hw : weakEquivalences Sp.{u} = orthWeak)
    (A : Sp.{u}) [MonObj A] [ModelCategory (CategoryTheory.Mod Sp A)]
    (tr : ∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), WeakEquivalence p ↔ WeakEquivalence p.hom)
    {X Y : (W A).Localization} (f : X ⟶ Y) :
    ∃ (B C D : CategoryTheory.Mod Sp A) (i : B ⟶ C) (q : C ⟶ D)
      (a : X ≅ (W A).Q.obj B) (b : Y ≅ (W A).Q.obj C),
      SmashSpec.cofiber i q ∧ f ≫ b.hom = a.hom ≫ (W A).Q.map i := by
  have := moduleLocalization hw A tr
  exact strictModel _ _ (moduleInitial A) (moduleTerminal A) f

section
variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [MonoidalClosed C]
  {D : Type*} [Category* D]
  {F : D ⥤ C} {V : C ⥤ D} (adj : F ⊣ V) {P : D} (e : F.obj P ≅ 𝟙_ C)

/-- Internal maps out of the free unit compute all module hom sets.
This construction needs no prior addition on modules. -/
def internalMaps (X Y : C) : (X ⟶ Y) ≃ (P ⟶ V.obj ((ihom X).obj Y)) :=
  ((Iso.homCongr (ρ_ X).symm (Iso.refl Y)).trans
    ((ihom.adjunction X).homEquiv _ _)).trans
    ((Iso.homCongr e.symm (Iso.refl _)).trans (adj.homEquiv _ _))

lemma internalMaps_apply {X Y : C} (f : X ⟶ Y) :
    internalMaps adj e X Y f =
      adj.homEquiv _ _ (e.hom ≫ MonoidalClosed.curry ((ρ_ X).hom ≫ f)) := by
  change adj.homEquiv _ _ (e.hom ≫ MonoidalClosed.curry ((ρ_ X).hom ≫ f ≫ 𝟙 _) ≫ 𝟙 _) = _
  simp

lemma internalMaps_post {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    internalMaps adj e X Z (f ≫ g) =
      internalMaps adj e X Y f ≫ V.map ((ihom X).map g) := by
  rw [internalMaps_apply,internalMaps_apply,← Category.assoc,
    MonoidalClosed.curry_natural_right,← Category.assoc,Adjunction.homEquiv_naturality_right]

lemma internalMaps_pre {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    internalMaps adj e X Z (f ≫ g) =
      internalMaps adj e Y Z g ≫ V.map ((MonoidalClosed.pre f).app Z) := by
  rw [internalMaps_apply,internalMaps_apply,← Adjunction.homEquiv_naturality_right,
    Category.assoc,MonoidalClosed.curry_pre_app,← Category.assoc (f ▷ _),
    rightUnitor_naturality,Category.assoc]

variable [Preadditive D]
@[instance_reducible]
def preadditiveOfFreeUnit : Preadditive C where
  homGroup X Y := (internalMaps adj e X Y).addCommGroup
  add_comp X Y Z f g h := by
    apply (internalMaps adj e X Z).injective
    change internalMaps adj e X Z ((internalMaps adj e X Y).symm
      (internalMaps adj e X Y f + internalMaps adj e X Y g) ≫ h) =
      internalMaps adj e X Z ((internalMaps adj e X Z).symm
        (internalMaps adj e X Z (f ≫ h) + internalMaps adj e X Z (g ≫ h)))
    rw [Equiv.apply_symm_apply,internalMaps_post,Equiv.apply_symm_apply,
      Preadditive.add_comp,internalMaps_post,internalMaps_post]
  comp_add X Y Z f g h := by
    apply (internalMaps adj e X Z).injective
    change internalMaps adj e X Z (f ≫ (internalMaps adj e Y Z).symm
      (internalMaps adj e Y Z g + internalMaps adj e Y Z h)) =
      internalMaps adj e X Z ((internalMaps adj e X Z).symm
        (internalMaps adj e X Z (f ≫ g) + internalMaps adj e X Z (f ≫ h)))
    rw [Equiv.apply_symm_apply,internalMaps_pre,Equiv.apply_symm_apply,
      Preadditive.add_comp,internalMaps_pre,internalMaps_pre]

omit [MonoidalCategory C] [MonoidalClosed C] in
include adj in
theorem additiveRight [Preadditive C] [HasZeroObject D] [HasBinaryBiproducts D] :
    V.Additive := by
  let : F.IsLeftAdjoint := ⟨_,⟨adj⟩⟩
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  have := Functor.additive_of_preservesBinaryBiproducts F
  exact adj.right_adjoint_additive
end

theorem homotopy [Preadditive H.{u}] (s : ConvenientSpectrum.{u})
    (hs : s.obj = sphereSpectrum) (j : ℤ) :
    ∃ P : H.{u} ⥤ AddCommGrpCat.{u},
      Nonempty (L ⋙ P ≅ Sequential.stableGroupFunctor j) ∧
      ∃ e : ∀ E, (ModuleStabilitySpec.sphere s j ⟶ E) ≃+ P.obj E,
        ∀ {E E'} (f : E ⟶ E') x, e E' (x ≫ f) = P.map f (e E x) := by
  have eq : s = Triangles.sphereSeq := by
    cases s with
    | mk E h =>
      change E = sphereSpectrum at hs
      subst E
      rfl
  subst s
  let : HasFiniteBiproducts H.{u} :=
    JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
  let : HasBinaryBiproducts H.{u} := hasBinaryBiproducts_of_finite_biproducts _
  obtain ⟨x,hx⟩ := Triangles.repAll.{u} j
  refine ⟨Triangles.P j,⟨Triangles.πfac j⟩,fun E =>
    { toEquiv := Equiv.ofBijective _ (hx E)
      map_add' := Triangles.addEval _ _ x hx E },?_⟩
  intro E E' f y
  change (Triangles.P j).map (y ≫ f) x = _
  rw [Functor.map_comp,ConcreteCategory.comp_apply]
  rfl

section
variable {C : Type v} [Category.{w} C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D]
  (F : D ⥤ C) [F.Monoidal]

def leftAssoc (X Y : C) : tensorLeft (X ⊗ Y) ≅ tensorLeft Y ⋙ tensorLeft X :=
  NatIso.ofComponents (fun Z => α_ X Y Z) (fun f => associator_naturality_right X Y f)

def leftUnit : tensorLeft (𝟙_ C) ≅ 𝟭 C :=
  NatIso.ofComponents (fun X => λ_ X) (fun f => leftUnitor_naturality f)

def cancelTensor {X Y : C} (e : X ⊗ Y ≅ 𝟙_ C) : tensorLeft Y ⋙ tensorLeft X ≅ 𝟭 C :=
  (leftAssoc X Y).symm ≪≫ (tensoringLeft C).mapIso e ≪≫ leftUnit

variable (P : ℤ → C) (unit : P 0 ≅ 𝟙_ C)
  (prod : ∀ i j, P (i+j) ≅ P i ⊗ P j)

def cancelDegrees (i j : ℤ) (h : i+j = 0) : P i ⊗ P j ≅ 𝟙_ C :=
  (prod i j).symm ≪≫ eqToIso (congrArg P h) ≪≫ unit

def tensorShift (n : ℤ) : C ≌ C :=
  CategoryTheory.Equivalence.mk (tensorLeft (P n)) (tensorLeft (P (-n)))
    (cancelTensor (cancelDegrees P unit prod (-n) n (neg_add_cancel n))).symm
    (cancelTensor (cancelDegrees P unit prod n (-n) (add_neg_cancel n)))

def composeShift (i j : ℤ) :
    (tensorShift P unit prod (i+j)).functor ≅
      (tensorShift P unit prod i).functor ⋙ (tensorShift P unit prod j).functor :=
  (tensoringLeft C).mapIso (eqToIso (congrArg P (add_comm i j)) ≪≫ prod j i) ≪≫
    leftAssoc _ _

def freeShift (R : C) (r : R ≅ 𝟙_ C) (n : ℤ) :
    P n ≅ (tensorShift P unit prod n).functor.obj R :=
  (ρ_ (P n)).symm ≪≫ whiskerLeftIso (P n) r.symm

def tensorComparison (X : D) :
    F ⋙ tensorLeft (F.obj X) ≅ tensorLeft X ⋙ F :=
  NatIso.ofComponents (Functor.Monoidal.μIso F X)
    (fun f => Functor.LaxMonoidal.μ_natural_right F X f)

variable (B : ℤ → D) (b : B 0 ≅ 𝟙_ D) (p : ∀ i j, B (i+j) ≅ B i ⊗ B j)

def freeUnit : F.obj (B 0) ≅ 𝟙_ C :=
  F.mapIso b ≪≫ (Functor.Monoidal.εIso F).symm

def freeProd (i j : ℤ) : F.obj (B (i+j)) ≅ F.obj (B i) ⊗ F.obj (B j) :=
  F.mapIso (p i j) ≪≫ (Functor.Monoidal.μIso F _ _).symm

/-- Take mates for the *inverse* shifts to compare the forward shifts. -/
def forgetShift {V : C ⥤ D} (adj : F ⊣ V) (n : ℤ) :
    (tensorShift (F.obj ∘ B) (freeUnit F B b) (freeProd F B p) n).functor ⋙ V ≅
      V ⋙ (tensorShift B b p n).functor :=
  (adj.comp (tensorShift (F.obj ∘ B) (freeUnit F B b) (freeProd F B p) n).symm.toAdjunction
    |>.ofNatIsoLeft (tensorComparison F (B (-n)))).rightAdjointUniq
      ((tensorShift B b p n).symm.toAdjunction.comp adj)
end

section
variable {C : Type v} [Category.{w} C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D]
  {F : D ⥤ C} [F.Monoidal] {V : C ⥤ D} (adj : F ⊣ V)
  {R : C} (e : R ≅ 𝟙_ C)

def underlyingAction (M : C) : V.obj R ⊗ V.obj M ⟶ V.obj M :=
  adj.homEquiv _ _ ((Functor.Monoidal.μIso F _ _).inv ≫
    (adj.counit.app R ⊗ₘ adj.counit.app M) ≫ e.hom ▷ M ≫ (λ_ M).hom)

theorem multiplication {X Y Z : D} (p : Z ⟶ X ⊗ Y) {M : C}
    (x : F.obj X ⟶ R) (y : F.obj Y ⟶ M) :
    adj.homEquiv _ M (F.map p ≫ (Functor.Monoidal.μIso F _ _).inv ≫
      (x ⊗ₘ y) ≫ e.hom ▷ M ≫ (λ_ M).hom) =
    p ≫ (adj.homEquiv _ _ x ⊗ₘ adj.homEquiv _ _ y) ≫ underlyingAction adj e M := by
  have h {T : D} {N : C} (z : F.obj T ⟶ N) :
      F.map (adj.homEquiv _ _ z) ≫ adj.counit.app N = z :=
    (adj.homEquiv _ _).symm_apply_apply z
  unfold underlyingAction
  rw [Adjunction.homEquiv_naturality_left,← Adjunction.homEquiv_naturality_left
    adj (adj.homEquiv _ _ x ⊗ₘ adj.homEquiv _ _ y)]
  simp only [Functor.Monoidal.μIso_inv,← Functor.OplaxMonoidal.δ_natural_assoc,
    tensorHom_comp_tensorHom_assoc,h]
end

section
variable {C : Type v} [Category.{w} C] [ModelCategory C]
  {I : Type*} {X : I → C} [∀ i, IsCofibrant (X i)] {T : C} {a : ∀ i, X i ⟶ T}

lemma cofibrantWedge (h : IsColimit (Cofan.mk _ a)) : IsCofibrant T := by
  rw [isCofibrant_iff,cofibration_iff,← trivialFibrations_llp]
  intro A B p hp
  obtain ⟨_,_⟩ := (mem_trivialFibrations_iff p).mp hp
  constructor
  intro u v sq
  have s (i : I) : CommSq u (initial.to (X i)) p (a i ≫ v) := ⟨initialIsInitial.hom_ext _ _⟩
  let l (i : I) : X i ⟶ A := (s i).lift
  refine ⟨⟨Cofan.IsColimit.desc h l,initialIsInitial.hom_ext _ _,?_⟩⟩
  apply Cofan.IsColimit.hom_ext h
  intro i
  rw [← Category.assoc,Cofan.IsColimit.fac]
  exact (s i).fac_right

variable {E : Type*} [Category* E] (Q : C ⥤ E) [Q.IsLocalization (weakEquivalences C)]

theorem wedgeRestriction (h : IsColimit (Cofan.mk _ a)) (Y : C) [IsFibrant Y] :
    Function.Bijective (fun f : Q.obj T ⟶ Q.obj Y => fun i => Q.map (a i) ≫ f) := by
  have := cofibrantWedge h
  constructor
  · intro x y eq
    obtain ⟨f,rfl⟩ := map_surjective_of_isLocalization Q T Y x
    obtain ⟨g,rfl⟩ := map_surjective_of_isLocalization Q T Y y
    obtain ⟨P,_⟩ := PathObject.exists_very_good Y
    have component (i : I) : LeftHomotopyRel (a i ≫ f) (a i ≫ g) := by
      rw [LeftHomotopyRel.iff_map_eq Q,Q.map_comp,Q.map_comp]
      exact congrFun eq i
    let H i := (component i).rightHomotopy P
    rw [← RightHomotopyRel.iff_map_eq Q]
    refine ⟨P,⟨⟨Cofan.IsColimit.desc h (fun i => (H i).h),?_,?_⟩⟩⟩
    · apply Cofan.IsColimit.hom_ext h
      intro i
      rw [← Category.assoc,Cofan.IsColimit.fac]
      exact (H i).h₀
    · apply Cofan.IsColimit.hom_ext h
      intro i
      rw [← Category.assoc,Cofan.IsColimit.fac]
      exact (H i).h₁
  · intro x
    choose f hf using fun i => map_surjective_of_isLocalization Q (X i) Y (x i)
    refine ⟨Q.map (Cofan.IsColimit.desc h f),funext fun i => ?_⟩
    change Q.map (a i) ≫ _ = _
    rw [← Q.map_comp,show a i ≫ Cofan.IsColimit.desc h f = f i from Cofan.IsColimit.fac h f i,hf]

/-- Strict coproducts of cofibrant representatives compute coproducts
in the localization, including infinite families. -/
def localizedWedge (h : IsColimit (Cofan.mk _ a)) :
    IsColimit (Cofan.mk _ fun i => Q.map (a i)) := by
  let G := FibrantObject.ι ⋙ Q
  let := Localization.essSurj G (weakEquivalences (FibrantObject C))
  let Y (s : Cofan (fun i => Q.obj (X i))) := G.objPreimage s.pt
  let e (s : Cofan (fun i => Q.obj (X i))) : Q.obj (Y s).obj ≅ s.pt := G.objObjPreimageIso _
  have lift (s : Cofan (fun i => Q.obj (X i))) := (wedgeRestriction Q h (Y s).obj).2
    (fun i => s.inj i ≫ (e s).inv)
  choose l hl using lift
  refine Cofan.IsColimit.mk _ (fun s => l s ≫ (e s).hom) ?_ ?_
  · intro s i
    change Q.map (a i) ≫ l s ≫ (e s).hom = _
    rw [← Category.assoc,show Q.map (a i) ≫ l s = _ from congrFun (hl s) i]
    simp
  · intro s m hm
    apply (cancel_mono (e s).inv).mp
    rw [Category.assoc,Iso.hom_inv_id,Category.comp_id]
    apply (wedgeRestriction Q h (Y s).obj).1
    refine Eq.trans ?_ (hl s).symm
    funext i
    change Q.map (a i) ≫ m ≫ (e s).inv = _
    rw [← Category.assoc,show Q.map (a i) ≫ m = s.inj i from hm i]
end

section
variable {C : Type v} [Category.{w} C] [ModelCategory C] {E : Type*} [Category* E]
  (Q : C ⥤ E) [Q.IsLocalization (weakEquivalences C)]

include Q in
theorem localizationCoproducts (I : Type*) [HasColimitsOfShape (Discrete I) C] :
    HasColimitsOfShape (Discrete I) E := by
  let G := CofibrantObject.ι ⋙ Q
  let := Localization.essSurj G (weakEquivalences (CofibrantObject C))
  constructor
  intro D
  let X := fun i : I => G.objPreimage (D.obj ⟨i⟩)
  let Y := fun i => (X i).obj
  let Z := fun i => Q.obj (Y i)
  have : ∀ i, IsCofibrant (Y i) := fun i => (X i).property
  have : HasColimit (Discrete.functor Z) :=
    HasColimit.mk ⟨_,localizedWedge Q (coproductIsCoproduct Y)⟩
  exact hasColimit_of_iso (F := Discrete.functor Z)
    (Discrete.natIso (fun i => (G.objObjPreimageIso (D.obj i)).symm))

include Q in
theorem shiftAdditive [Preadditive E] (s : E ≌ E) : s.functor.Additive := by
  let : HasBinaryCoproducts E := localizationCoproducts Q WalkingPair
  let : HasBinaryBiproducts E := HasBinaryBiproducts.of_hasBinaryCoproducts
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts s.functor
  exact Functor.additive_of_preservesBinaryBiproducts s.functor
end

section
variable [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}]
    (hw : weakEquivalences Sp.{u} = orthWeak)
    (A : Sp.{u}) [MonObj A] [ModelCategory (CategoryTheory.Mod Sp A)]
    (tr : ∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), WeakEquivalence p ↔ WeakEquivalence p.hom)

include hw tr in
theorem moduleShiftAdditive [Preadditive (W A).Localization]
    (s : (W A).Localization ≌ (W A).Localization) : s.functor.Additive := by
  have := moduleLocalization hw A tr
  exact shiftAdditive (W A).Q s
end

namespace FreeComparison
open MonObj

section
variable {C : Type v} [Category.{w} C] [MonoidalCategory C] (A : C) [MonObj A]

def regular : (free A).obj (𝟙_ C) ≅ Mod.regular A where
  hom := Mod.Hom.mk' (ρ_ A).hom (by
    change ((α_ A A _).inv ≫ μ[A] ▷ (𝟙_ C)) ≫ (ρ_ A).hom = A ◁ (ρ_ A).hom ≫ μ[A]
    rw [whiskerLeft_rightUnitor,Category.assoc,Category.assoc,rightUnitor_naturality])
  inv := Mod.Hom.mk' (ρ_ A).inv (by
    change μ[A] ≫ (ρ_ A).inv = A ◁ (ρ_ A).inv ≫ (α_ A A _).inv ≫ μ[A] ▷ (𝟙_ C)
    rw [whiskerLeft_rightUnitor_inv,Category.assoc,Iso.hom_inv_id_assoc,
      rightUnitor_inv_naturality])
  hom_inv_id := Mod.hom_ext _ _ (ρ_ A).hom_inv_id
  inv_hom_id := Mod.hom_ext _ _ (ρ_ A).inv_hom_id
end
end FreeComparison

namespace FreeComparison
section
variable [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}]
    (hw : weakEquivalences Sp.{u} = orthWeak)
    (A : Sp.{u}) [MonObj A] [ModelCategory (CategoryTheory.Mod Sp A)]
    (fib : ∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), Fibration p ↔ Fibration p.hom)
    (tr : ∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), WeakEquivalence p ↔ WeakEquivalence p.hom)

variable {F : H.{u} ⥤ (W A).Localization} {V : (W A).Localization ⥤ H.{u}}
    (b : F ⊣ V) (v : (W A).Q ⋙ V ≅ U A ⋙ underlying)

include hw tr fib b v in
theorem freeRegular [(cofibrantObjects Sp.{u}).IsMonoidal] :
    Nonempty (F.obj (underlying.obj (𝟙_ Sp.{u})) ≅ R A) := by
  obtain ⟨c,hc,_⟩ := onCofibrants hw A fib tr b v
  have := hc _ (cofibrantObjects Sp.{u}).prop_unit
  exact ⟨asIso (c.app _) ≪≫ (W A).Q.mapIso (regular A)⟩
end
end FreeComparison

namespace Coaddition
open Limits
variable {D : Type*} [Category* D] [Preadditive D] [HasBinaryBiproducts D]
    {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- A family of functors carrying the same cogroup to each object.
Only binary sums, zero maps and functoriality in the parameter are needed. -/
structure Family (P : D) (C : Type*) [Category* C] [HasZeroMorphisms C] where
  T : C → D ⥤ C
  eval : ∀ X, X ≅ (T X).obj P
  lift : ∀ {X Y} (f : X ⟶ Y), ∃ t : T X ⟶ T Y, f ≫ (eval Y).hom = (eval X).hom ≫ t.app P
  zero : ∀ X, (T X).PreservesZeroMorphisms
  pair : ∀ X B B', IsColimit (BinaryCofan.mk
    ((T X).map (biprod.inl : B ⟶ B ⊞ B')) ((T X).map (biprod.inr : B' ⟶ B ⊞ B')))

namespace Family
variable {P : D} (r : Family P C) {X Y Z : C} {B : D}

def val (a : P ⟶ B) (k : (r.T X).obj B ⟶ Y) : X ⟶ Y :=
  (r.eval X).hom ≫ (r.T X).map a ≫ k

def plus (f g : X ⟶ Y) : X ⟶ Y :=
  r.val (biprod.inl + biprod.inr : P ⟶ P ⊞ P)
    (BinaryCofan.IsColimit.desc (r.pair X P P) ((r.eval X).inv ≫ f) ((r.eval X).inv ≫ g))

lemma plus_val (a b : P ⟶ B) (k : (r.T X).obj B ⟶ Y) :
    r.plus (r.val a k) (r.val b k) = r.val (a+b) k := by
  have eq : BinaryCofan.IsColimit.desc (r.pair X P P)
      ((r.eval X).inv ≫ r.val a k) ((r.eval X).inv ≫ r.val b k) =
      (r.T X).map (biprod.desc a b) ≫ k := by
    apply BinaryCofan.IsColimit.hom_ext (r.pair X P P)
    · rw [BinaryCofan.IsColimit.inl_desc]
      change _ = (r.T X).map biprod.inl ≫ _
      simp [val,← Functor.map_comp_assoc]
    · rw [BinaryCofan.IsColimit.inr_desc]
      change _ = (r.T X).map biprod.inr ≫ _
      simp [val,← Functor.map_comp_assoc]
  unfold plus
  rw [eq]
  simp [val,← Functor.map_comp_assoc,Preadditive.add_comp]

lemma val_id (f : X ⟶ Y) : r.val (𝟙 P) ((r.eval X).inv ≫ f) = f := by simp [val]

lemma val_zero (k : (r.T X).obj B ⟶ Y) : r.val 0 k = 0 := by
  have := r.zero X
  simp [val]

lemma jointly {A B : D} (f : (r.T X).obj A ⟶ Y) (g : (r.T X).obj B ⟶ Y) :
    ∃ k : (r.T X).obj (A ⊞ B) ⟶ Y,
      (r.T X).map biprod.inl ≫ k = f ∧ (r.T X).map biprod.inr ≫ k = g :=
  ⟨_,(BinaryCofan.IsColimit.desc' (r.pair X A B) f g).property⟩

lemma represent (f g : X ⟶ Y) :
    ∃ k : (r.T X).obj (P ⊞ P) ⟶ Y, r.val biprod.inl k = f ∧ r.val biprod.inr k = g := by
  obtain ⟨k,h,l⟩ := r.jointly ((r.eval X).inv ≫ f) ((r.eval X).inv ≫ g)
  exact ⟨k,by simp [val,h],by simp [val,l]⟩

lemma comm (f g : X ⟶ Y) : r.plus f g = r.plus g f := by
  obtain ⟨k,rfl,rfl⟩ := r.represent f g
  rw [r.plus_val,r.plus_val,add_comm]

lemma assoc (f g h : X ⟶ Y) : r.plus (r.plus f g) h = r.plus f (r.plus g h) := by
  obtain ⟨k,rfl,rfl⟩ := r.represent f g
  obtain ⟨l,hl,hr⟩ := r.jointly k ((r.eval X).inv ≫ h)
  have ha (a : P ⟶ P ⊞ P) : r.val a k = r.val (a ≫ biprod.inl) l := by
    simp [val,hl]
  have hb : h = r.val biprod.inr l := by simp [val,hr]
  rw [ha,ha biprod.inr,hb,r.plus_val,r.plus_val,r.plus_val,r.plus_val,add_assoc]

lemma zero_plus (f : X ⟶ Y) : r.plus 0 f = f := by
  have e := r.plus_val 0 (𝟙 P) ((r.eval X).inv ≫ f)
  rwa [r.val_zero,r.val_id,zero_add,r.val_id] at e

def neg (f : X ⟶ Y) := r.val (-𝟙 P) ((r.eval X).inv ≫ f)

lemma neg_plus (f : X ⟶ Y) : r.plus (r.neg f) f = 0 := by
  have e := r.plus_val (-𝟙 P) (𝟙 P) ((r.eval X).inv ≫ f)
  rw [r.val_id,neg_add_cancel,r.val_zero] at e
  exact e

lemma pre (f : X ⟶ Y) (g h : Y ⟶ Z) : f ≫ r.plus g h = r.plus (f ≫ g) (f ≫ h) := by
  obtain ⟨k,rfl,rfl⟩ := r.represent g h
  obtain ⟨t,ht⟩ := r.lift f
  have eq (a : P ⟶ P ⊞ P) : f ≫ r.val a k = r.val a (t.app _ ≫ k) := by
    unfold val
    rw [← Category.assoc,ht,Category.assoc,← t.naturality_assoc]
  rw [r.plus_val,eq,eq,eq,r.plus_val]

lemma post (f g : X ⟶ Y) (h : Y ⟶ Z) : r.plus f g ≫ h = r.plus (f ≫ h) (g ≫ h) := by
  obtain ⟨k,rfl,rfl⟩ := r.represent f g
  have eq (a : P ⟶ P ⊞ P) : r.val a k ≫ h = r.val a (k ≫ h) := by simp [val]
  rw [r.plus_val,eq,eq,eq,r.plus_val]

@[instance_reducible]
def group (X Y : C) : AddCommGroup (X ⟶ Y) where
  add := r.plus
  neg := r.neg
  add_assoc := r.assoc
  add_comm := r.comm
  zero_add := r.zero_plus
  add_zero f := (r.comm f 0).trans (r.zero_plus f)
  neg_add_cancel := r.neg_plus
  nsmul := letI : Add (X ⟶ Y) := ⟨r.plus⟩; nsmulRec
  zsmul := letI : Add (X ⟶ Y) := ⟨r.plus⟩; letI : Neg (X ⟶ Y) := ⟨r.neg⟩; zsmulRec

@[instance_reducible]
def preadditive : Preadditive C where
  homGroup := r.group
  add_comp _ _ _ := r.post
  comp_add _ _ _ := r.pre
end Family
end Coaddition

section
variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [HasZeroObject C] [HasZeroMorphisms C]
  {D : Type*} [Category* D] [Preadditive D] [HasBinaryBiproducts D]
  {F : D ⥤ C} [F.IsLeftAdjoint] {P : D} (u : F.obj P ≅ 𝟙_ C)

/-- No right adjoint to the relative tensor is required here. -/
def tensorFamily
    [∀ X : C, PreservesColimitsOfShape (Discrete WalkingPair) (tensorLeft X)]
    [∀ X : C, PreservesColimit (Functor.empty.{0} C) (tensorLeft X)] :
    Coaddition.Family P C where
  T X := F ⋙ tensorLeft X
  eval X := (ρ_ X).symm ≪≫ whiskerLeftIso X u.symm
  lift {X Y} f := by
    refine ⟨Functor.whiskerLeft F ((tensoringLeft C).map f),?_⟩
    change f ≫ (ρ_ Y).inv ≫ Y ◁ u.inv = ((ρ_ X).inv ≫ X ◁ u.inv) ≫ f ▷ F.obj P
    rw [Category.assoc,whisker_exchange,← Category.assoc,rightUnitor_inv_naturality,
      Category.assoc]
  zero X := by infer_instance
  pair X B B' := mapIsColimitOfPreservesOfIsColimit (F ⋙ tensorLeft X) _ _
    (BinaryBiproduct.isColimit B B')
end

namespace Wedges
open MonObj
section
variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [MonoidalClosed C]
    {A : C} [MonObj A] {I : Type*} (M : I → CategoryTheory.Mod C A)

lemma mapWedge {X : I → C} {Y : C} {a : ∀ i, X i ⟶ Y}
    (h : IsColimit (Cofan.mk _ a)) (Z : C) :
    Nonempty (IsColimit (Cofan.mk _ fun i => Z ◁ a i)) :=
  ⟨isColimitCofanMkObjOfIsColimit (tensorLeft Z) X a h⟩

theorem strict [HasCoproduct (fun i => (M i).X)] :
    ∃ (N : CategoryTheory.Mod C A) (a : ∀ i, M i ⟶ N),
      Nonempty (IsColimit (Cofan.mk _ a)) ∧
      Nonempty (IsColimit (Cofan.mk _ (fun i => (a i).hom))) := by
  let X := fun i => (M i).X
  let Y := ∐ X
  let a := Sigma.ι X
  let h := coproductIsCoproduct X
  let t := (mapWedge h A).some
  let d : A ⊗ Y ⟶ Y := Cofan.IsColimit.desc t (fun i => action (M i) ≫ a i)
  have hd (i) : A ◁ a i ≫ d = action (M i) ≫ a i := Cofan.IsColimit.fac t _ i
  let N : CategoryTheory.Mod C A := {
    X := Y
    mod := {
      smul := d
      one_smul := by
        change η[A] ▷ Y ≫ d = (λ_ Y).hom
        apply Cofan.IsColimit.hom_ext (mapWedge h (𝟙_ C)).some
        intro i
        change (𝟙_ C) ◁ a i ≫ _ = (𝟙_ C) ◁ a i ≫ _
        erw [whisker_exchange_assoc,hd,← Category.assoc,unitLaw,leftUnitor_naturality]
      mul_smul := by
        change μ[A] ▷ Y ≫ d = (α_ A A Y).hom ≫ A ◁ d ≫ d
        apply Cofan.IsColimit.hom_ext (mapWedge h (A ⊗ A)).some
        intro i
        change (A ⊗ A) ◁ a i ≫ _ = (A ⊗ A) ◁ a i ≫ _
        erw [whisker_exchange_assoc,hd,← Category.assoc,mulLaw,associator_naturality_right_assoc,
          ← whiskerLeft_comp_assoc,hd,whiskerLeft_comp,Category.assoc,Category.assoc,
          Category.assoc,hd] } }
  let b (i) : M i ⟶ N := Mod.Hom.mk' (a i) (hd i).symm
  refine ⟨N,b,⟨?_⟩,⟨h⟩⟩
  let k (s : Cofan M) := Cofan.IsColimit.desc h (fun i => (s.inj i).hom)
  have hk (s : Cofan M) (i) : a i ≫ k s = (s.inj i).hom := Cofan.IsColimit.fac h _ i
  let f (s : Cofan M) : N ⟶ s.pt := Mod.Hom.mk' (k s) (by
    change d ≫ k s = A ◁ k s ≫ action s.pt
    apply Cofan.IsColimit.hom_ext t
    intro i
    change A ◁ a i ≫ _ = A ◁ a i ≫ _
    rw [← Category.assoc,hd,Category.assoc,hk,linear,← whiskerLeft_comp_assoc,hk])
  refine Cofan.IsColimit.mk _ f (fun s i => Mod.hom_ext _ _ (hk s i)) ?_
  intro s g hg
  apply Mod.hom_ext
  apply Cofan.IsColimit.hom_ext h
  intro i
  exact (congrArg Mod.Hom.hom (hg i)).trans (hk s i).symm
end
end Wedges

namespace Wedges
open MonObj
variable [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}] [MonoidalClosed Sp.{u}]
    {A : Sp.{u}} [MonObj A] [MonoidalCategory (CategoryTheory.Mod Sp A)]
    [SymmetricCategory (CategoryTheory.Mod Sp A)]
    (r : Relative A) (X : CategoryTheory.Mod Sp A)

omit [MonoidalClosed Sp.{u}] in
@[reassoc]
lemma nat {Y Z : CategoryTheory.Mod Sp A} (f : Y ⟶ Z) :
    r.q X Y ≫ (X ◁ f).hom = X.X ◁ f.hom ≫ r.q X Z := by
  simpa only [id_tensorHom, Mod.id_hom'] using r.natural (𝟙 X) f

variable {I : Type*} {M : I → CategoryTheory.Mod Sp A}
    {N : CategoryTheory.Mod Sp A} {a : ∀ i, M i ⟶ N}
    (h : IsColimit (Cofan.mk _ fun i => (a i).hom))
    {Z : CategoryTheory.Mod Sp A} (f : ∀ i, X ⊗ M i ⟶ Z)
    (k : X.X ⊗ N.X ⟶ Z.X)
    (hk : ∀ i, X.X ◁ (a i).hom ≫ k = r.q X (M i) ≫ (f i).hom)

include h hk in
lemma balance :
    ((β_ X.X A).hom ≫ action X) ▷ N.X ≫ k =
      (α_ X.X A N.X).hom ≫ X.X ◁ action N ≫ k := by
  apply Cofan.IsColimit.hom_ext (mapWedge h (X.X ⊗ A)).some
  intro i
  change (X.X ⊗ A) ◁ (a i).hom ≫ _ = (X.X ⊗ A) ◁ (a i).hom ≫ _
  rw [whisker_exchange_assoc,hk,associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc,← linear,whiskerLeft_comp,Category.assoc,hk,← Category.assoc]
  unfold action
  rw [r.balanced,Category.assoc,Category.assoc]

include h hk in
lemma equivariant :
    (α_ A X.X N.X).inv ≫ action X ▷ N.X ≫ k =
      A ◁ k ≫ action Z := by
  apply Cofan.IsColimit.hom_ext (mapWedge (mapWedge h X.X).some A).some
  intro i
  change A ◁ X.X ◁ (a i).hom ≫ _ = A ◁ X.X ◁ (a i).hom ≫ _
  rw [associator_inv_naturality_right_assoc,whisker_exchange_assoc,hk,
    ← whiskerLeft_comp_assoc,hk,whiskerLeft_comp,Category.assoc,← linear]
  have e : A ◁ r.q X (M i) ≫ action (X ⊗ M i) =
      (α_ A X.X (M i).X).inv ≫ action X ▷ (M i).X ≫ r.q X (M i) := r.linear _ _
  rw [← Category.assoc (A ◁ _),e,Category.assoc,Category.assoc]

include h r in
lemma relativeDesc :
    ∃ g : X ⊗ N ⟶ Z, ∀ i, X ◁ a i ≫ g = f i := by
  let t := (mapWedge h X.X).some
  let b := fun i => r.q X (M i) ≫ (f i).hom
  let l := Cofan.IsColimit.desc t b
  have hl (i) : X.X ◁ (a i).hom ≫ l = b i := Cofan.IsColimit.fac t b i
  obtain ⟨g,hg,_⟩ := r.universal X N Z.X l (balance r X h f l hl)
  have := epi r X N
  have : Epi (A ◁ r.q X N) := (tensorLeft A).map_epi _
  refine ⟨Mod.Hom.mk' g ?_,?_⟩
  · change action (X ⊗ N) ≫ g = A ◁ g ≫ action Z
    apply (cancel_epi (A ◁ r.q X N)).mp
    have e : A ◁ r.q X N ≫ action (X ⊗ N) =
        (α_ A X.X N.X).inv ≫ action X ▷ N.X ≫ r.q X N := r.linear _ _
    rw [← Category.assoc,e,Category.assoc,Category.assoc,hg,← whiskerLeft_comp_assoc,hg]
    exact equivariant r X h f l hl
  · intro i
    apply Mod.hom_ext
    change (X ◁ a i).hom ≫ g = _
    have := epi r X (M i)
    apply (cancel_epi (r.q X (M i))).mp
    rw [nat_assoc,hg]
    exact hl i

def relativeColimit : IsColimit (Cofan.mk _ (fun i => X ◁ a i)) := by
  let B := fun i => X ⊗ M i
  let g (s : Cofan B) := (relativeDesc r X h s.inj).choose
  have hg (s : Cofan B) i : X ◁ a i ≫ g s = s.inj i := (relativeDesc r X h s.inj).choose_spec i
  refine Cofan.IsColimit.mk _ g hg ?_
  intro s k he
  apply Mod.hom_ext
  have := epi r X N
  apply (cancel_epi (r.q X N)).mp
  apply Cofan.IsColimit.hom_ext (mapWedge h X.X).some
  intro i
  have e : (X ◁ a i).hom ≫ k.hom = (X ◁ a i).hom ≫ (g s).hom :=
    congrArg Mod.Hom.hom ((he i).trans (hg s i).symm)
  change X.X ◁ (a i).hom ≫ _ = X.X ◁ (a i).hom ≫ _
  rw [← Category.assoc,← nat,Category.assoc,e,nat_assoc]
end Wedges

namespace Wedges

section
variable {C E : Type*} [Category* C] [Category* E] [ModelCategory C]
    [MonoidalCategory C] [(cofibrantObjects C).IsMonoidal]
    [MonoidalCategory E] (Q : C ⥤ E) [Q.IsLocalization (weakEquivalences C)]
    [(CofibrantObject.ι ⋙ Q).Monoidal]
    {I : Type*}

def image (X : CofibrantObject C) (M : I → CofibrantObject C) (N : CofibrantObject C)
    (a : ∀ i, (M i).obj ⟶ N.obj)
    (h : IsColimit (Cofan.mk _ (fun i => X.obj ◁ a i))) :
    IsColimit (Cofan.mk _ (fun i => Q.obj X.obj ◁ Q.map (a i))) := by
  let G := CofibrantObject.ι ⋙ Q
  let b := fun i => X.obj ◁ a i
  have : ∀ i, IsCofibrant (X.obj ⊗ (M i).obj) := fun i => (X ⊗ M i).property
  let e : Discrete.functor (fun i => Q.obj X.obj ⊗ Q.obj (M i).obj) ≅
      Discrete.functor (fun i => Q.obj (X.obj ⊗ (M i).obj)) :=
    Discrete.natIso (fun i => Functor.Monoidal.μIso G X (M i.as))
  let t := Cofan.mk _ (fun i => Q.map (b i))
  apply IsColimit.ofIsoColimit ((IsColimit.precomposeHomEquiv e t).symm
    (localizedWedge Q h))
  refine (Cocone.ext (Functor.Monoidal.μIso G X N) ?_).symm
  intro i
  exact Functor.LaxMonoidal.μ_natural_right G X
    (show M i.as ⟶ N from ObjectProperty.homMk (a i.as))

include Q in
theorem preserve (models : ∀ M : I → C, ∃ (N : C) (a : ∀ i, M i ⟶ N),
    Nonempty (IsColimit (Cofan.mk _ a)) ∧
      ∀ X : C, Nonempty (IsColimit (Cofan.mk _ (fun i => X ◁ a i))))
    (Z : E) : PreservesColimitsOfShape (Discrete I) (tensorLeft Z) := by
  let G := CofibrantObject.ι ⋙ Q
  let := Localization.essSurj G (weakEquivalences (CofibrantObject C))
  let X := G.objPreimage Z
  apply (preservesColimitsOfShape_iff_of_natIso ((tensoringLeft E).mapIso (G.objObjPreimageIso Z))).mp
  constructor
  intro D
  let M := fun i : I => G.objPreimage (D.obj ⟨i⟩)
  obtain ⟨N,a,⟨ha⟩,hb⟩ := models (fun i => (M i).obj)
  have hN := cofibrantWedge ha
  have : PreservesColimit (Discrete.functor (fun i => G.obj (M i))) (tensorLeft (G.obj X)) := by
    apply preservesColimit_of_preserves_colimit_cocone (localizedWedge Q ha)
    refine (isColimitMapCoconeCofanMkEquiv (tensorLeft (G.obj X)) _ _).symm ?_
    exact image Q X M ⟨N,hN⟩ a (hb X.obj).some
  exact preservesColimit_of_iso_diagram _ (K₁ := Discrete.functor (fun i => G.obj (M i)))
    (Discrete.natIso (fun i => G.objObjPreimageIso (D.obj i)))
end

section
variable [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}] [MonoidalClosed Sp.{u}]
    {A : Sp.{u}} [MonObj A] [ModelCategory (CategoryTheory.Mod Sp A)]
    [MonoidalCategory (CategoryTheory.Mod Sp A)] [SymmetricCategory (CategoryTheory.Mod Sp A)]
    [(cofibrantObjects (CategoryTheory.Mod Sp A)).IsMonoidal]
    [MonoidalCategory (W A).Localization] [(CofibrantObject.ι ⋙ (W A).Q).Monoidal]
    [(W A).Q.IsLocalization (weakEquivalences (CategoryTheory.Mod Sp A))]
    (r : Relative A)

include r in
theorem modulePreserves (I : Type*) [HasColimitsOfShape (Discrete I) Sp.{u}]
    (Z : (W A).Localization) :
    PreservesColimitsOfShape (Discrete I) (tensorLeft Z) := by
  refine preserve (W A).Q (fun M => ?_) Z
  obtain ⟨N,a,h,⟨ha⟩⟩ := strict M
  exact ⟨N,a,h,fun X => ⟨relativeColimit r X ha⟩⟩
end
end Wedges

section
variable [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
    [MonoidalClosed Sp.{u}] [(cofibrantObjects Sp.{u}).IsMonoidal]
    (hw : weakEquivalences Sp.{u} = orthWeak)
    (A : Sp.{u}) [MonObj A] [ModelCategory (CategoryTheory.Mod Sp A)]
    (fib : ∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), Fibration p ↔ Fibration p.hom)
    (tr : ∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), WeakEquivalence p ↔ WeakEquivalence p.hom)
    [MonoidalCategory (CategoryTheory.Mod Sp A)] [SymmetricCategory (CategoryTheory.Mod Sp A)]
    [(cofibrantObjects (CategoryTheory.Mod Sp A)).IsMonoidal]
    [MonoidalCategory (W A).Localization] [(CofibrantObject.ι ⋙ (W A).Q).Monoidal]
    (r : Relative A)
    {F : H.{u} ⥤ (W A).Localization} {V : (W A).Localization ⥤ H.{u}}
    (b : F ⊣ V) (v : (W A).Q ⋙ V ≅ U A ⋙ underlying)

def regularUnit : R A ≅ 𝟙_ (W A).Localization :=
  (W A).Q.mapIso r.unit ≪≫ (Functor.Monoidal.εIso (CofibrantObject.ι ⋙ (W A).Q)).symm

include hw fib tr r b v in
/-- Transfer addition by the diagonal on the free unit. This uses only
coproducts on cofibrant representatives and never requires A cofibrant. -/
theorem moduleAdditivity [Preadditive H.{u}] :
    ∃ _ : Preadditive (W A).Localization, V.Additive := by
  have := moduleLocalization hw A tr
  obtain ⟨j⟩ := FreeComparison.freeRegular hw A fib tr b v
  have h := localizedZero (W A).Q _ (moduleInitial A) (moduleTerminal A)
  let : HasZeroObject (W A).Localization := ⟨_,h⟩
  let : HasZeroMorphisms (W A).Localization := h.hasZeroMorphisms
  let : HasFiniteBiproducts H.{u} :=
    JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
  let : HasBinaryBiproducts H.{u} := hasBinaryBiproducts_of_finite_biproducts _
  let : F.IsLeftAdjoint := b.isLeftAdjoint
  have : ∀ X : (W A).Localization, PreservesColimitsOfShape (Discrete WalkingPair)
      (tensorLeft X) := Wedges.modulePreserves r WalkingPair
  have : ∀ X : (W A).Localization, PreservesColimit (Functor.empty.{0} (W A).Localization)
      (tensorLeft X) := fun X => by
    have : PreservesColimitsOfShape (Discrete.{0} PEmpty) (tensorLeft X) :=
      Wedges.modulePreserves r _ X
    infer_instance
  let p := (tensorFamily (F := F) (j ≪≫ regularUnit A r)).preadditive
  exact ⟨p,additiveRight b⟩
end

namespace UnderlyingWedges
open JointGeometry.StableModels.Specs

abbrev test (j : ℤ) := ModuleStabilitySpec.sphere Triangles.sphereSeq.{u} j

/-- Compactness gives injectivity on spheres for a comparison admitting
partial inverses on finite sets of summands. -/
lemma criterion [Preadditive H.{u}] {I : Type u} {D : I → H.{u}} {Y : H.{u}} (a : ∀ i, D i ⟶ Y)
    (h : ∀ (X : H.{u}) (b : ∀ i, D i ⟶ X) (f : X ⟶ Y), (∀ i, b i ≫ f = a i) →
      ∃ t : Finset I → (Y ⟶ X), (∀ s, ∀ i ∈ s, a i ≫ t s = b i) ∧
        ∀ j (x : test j ⟶ Y), ∃ s, x ≫ t s ≫ f = x) :
    Nonempty (IsColimit (Cofan.mk Y a)) := by
  choose E he using fun i => (Localization.Construction.objEquiv
    convenientStableEquivalence).surjective (D i)
  obtain ⟨C,_,_,_,w,_,⟨hw⟩⟩ := Compactness.derivedWedge E
  let X := L.obj (convenientWedge C)
  have hb : ∃ b : ∀ i, D i ⟶ X, Nonempty (IsColimit (Cofan.mk _ b)) := by
    rw [← show (fun i => L.obj (E i)) = D from funext he]
    exact ⟨w,⟨hw⟩⟩
  obtain ⟨b,⟨cb⟩⟩ := hb
  let f := Cofan.IsColimit.desc cb a
  have hf (i) : b i ≫ f = a i := Cofan.IsColimit.fac cb a i
  obtain ⟨t,ht,hs⟩ := h X b f hf
  have iso : IsIso f := by
    apply Telescope.detect
    intro j
    have compact : CompactSpec.Compact (test.{u} j) :=
      Compactness.sphereCompact ⟨_,j,rfl,⟨Iso.refl _⟩⟩
    obtain ⟨z,hz⟩ := Triangles.repAll.{u} j
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · intro x y e
      obtain ⟨p,rfl⟩ := (hz X).2 x
      obtain ⟨q,rfl⟩ := (hz X).2 y
      have eq : p ≫ f = q ≫ f := by
        apply (hz Y).1
        simp only [Functor.map_comp,ConcreteCategory.comp_apply]
        exact e
      obtain ⟨s,hp⟩ := compact _ cb p
      obtain ⟨r,hq⟩ := compact _ cb q
      classical
      have ht' (i) (hi : i ∈ s ∪ r) : b i ≫ f ≫ t (s ∪ r) = b i ≫ 𝟙 X := by
        rw [← Category.assoc,hf,ht _ i hi,Category.comp_id]
      have pp := hp (f ≫ t (s ∪ r)) (𝟙 X) (fun i hi => ht' i (Finset.mem_union_left _ hi))
      have qq := hq (f ≫ t (s ∪ r)) (𝟙 X) (fun i hi => ht' i (Finset.mem_union_right _ hi))
      erw [← Category.assoc,eq,Category.assoc,qq,Category.comp_id,Category.comp_id] at pp
      rw [pp]
    · intro y
      obtain ⟨p,rfl⟩ := (hz Y).2 y
      obtain ⟨s,es⟩ := hs j p
      refine ⟨(Triangles.P j).map (p ≫ t s) z,?_⟩
      change (Triangles.P j).map f ((Triangles.P j).map (p ≫ t s) z) = (Triangles.P j).map p z
      have ep : (p ≫ t s) ≫ f = p := (Category.assoc _ _ _).trans es
      have e := congrArg (fun k => (Triangles.P j).map k z) ep
      rw [Functor.map_comp (Triangles.P j) (p ≫ t s) f, ConcreteCategory.comp_apply] at e
      exact e
  exact ⟨IsColimit.ofIsoColimit cb (Cofan.ext (asIso f) hf)⟩
end UnderlyingWedges

namespace UnderlyingWedges
variable {C : Type v} [Category.{w} C] [Preadditive C]
    [Preadditive H.{u}] {I : Type u} {D : I → C} {N : C}
    (V : C ⥤ H.{u}) [V.Additive] {a : ∀ i, D i ⟶ N}

/-- For an additive functor to spectra, finite support under endomorphisms
of the source coproduct suffices to preserve this coproduct. -/
lemma preserve (ha : IsColimit (Cofan.mk N a))
    (finite : ∀ j (x : test j ⟶ V.obj N), ∃ s : Finset I,
      ∀ g : N ⟶ N, (∀ i ∈ s, a i ≫ g = a i) → (∀ i ∉ s, a i ≫ g = 0) → x ≫ V.map g = x) :
    Nonempty (IsColimit (Cofan.mk _ (fun i => V.map (a i)))) := by
  classical
  apply criterion
  intro X b f hf
  let d (i k : I) : D k ⟶ D i := if h : k = i then eqToHom (congrArg D h) else 0
  let p (i : I) := Cofan.IsColimit.desc ha (d i)
  have hp (k i) : a k ≫ p i = d i k := Cofan.IsColimit.fac ha (d i) k
  let t (s : Finset I) := ∑ i ∈ s, V.map (p i) ≫ b i
  refine ⟨t,?_,?_⟩
  · intro s k hk
    unfold t
    rw [Preadditive.comp_sum,Finset.sum_eq_single_of_mem k hk]
    · rw [← Category.assoc,← V.map_comp,hp]
      simp [d]
    · intro i _ hi
      rw [← Category.assoc,← V.map_comp,hp]
      simp [d,Ne.symm hi]
  · intro j x
    obtain ⟨s,hs⟩ := finite j x
    let g := ∑ i ∈ s, p i ≫ a i
    have hg (k) (hk : k ∈ s) : a k ≫ g = a k := by
      unfold g
      rw [Preadditive.comp_sum,Finset.sum_eq_single_of_mem k hk]
      · rw [← Category.assoc,hp]
        simp [d]
      · intro i _ hi
        rw [← Category.assoc,hp]
        simp [d,Ne.symm hi]
    have ho (k) (hk : k ∉ s) : a k ≫ g = 0 := by
      unfold g
      rw [Preadditive.comp_sum]
      apply Finset.sum_eq_zero
      intro i hi
      have h : k ≠ i := by rintro rfl; exact hk hi
      rw [← Category.assoc,hp]
      simp [d,h]
    have he : t s ≫ f = V.map g := by
      simp only [t,g,Preadditive.sum_comp,Category.assoc,hf,V.map_sum,V.map_comp]
    exact ⟨s,by rw [he,hs g hg ho]⟩
end UnderlyingWedges

namespace UnderlyingWedges
/-- Test finite support only on strict endomorphisms. The finite projections
lift strictly because the original category has a zero object. -/
lemma fromStrict {C : Type v} [Category.{w} C] [ModelCategory C]
    {E : Type*} [Category* E] [Preadditive E] [Preadditive H.{u}]
    (Q : C ⥤ E) [Q.IsLocalization (weakEquivalences C)]
    (O : C) (ho : IsInitial O) (ht : IsTerminal O)
    (V : E ⥤ H.{u}) [V.Additive] {I : Type u} {D : I → C} [∀ i, IsCofibrant (D i)]
    {N : C} {a : ∀ i, D i ⟶ N} (ha : IsColimit (Cofan.mk _ a))
    (finite : ∀ j (x : test j ⟶ V.obj (Q.obj N)), ∃ s : Finset I,
      ∀ g : N ⟶ N, (∀ i ∈ s, a i ≫ g = a i) → x ≫ V.map (Q.map g) = x) :
    Nonempty (IsColimit (Cofan.mk _ (fun i => V.map (Q.map (a i))))) := by
  classical
  have h := localizedWedge Q ha
  apply preserve V h
  intro j x
  obtain ⟨s,hs⟩ := finite j x
  refine ⟨s,?_⟩
  intro g hg hz
  let d (i : I) := if i ∈ s then a i else ht.from (D i) ≫ ho.to N
  let t := Cofan.IsColimit.desc ha d
  have e (i) : a i ≫ t = d i := Cofan.IsColimit.fac ha d i
  have eq : g = Q.map t := by
    apply Cofan.IsColimit.hom_ext h
    intro i
    change Q.map (a i) ≫ g = Q.map (a i) ≫ Q.map t
    rw [← Q.map_comp,e]
    by_cases hi : i ∈ s
    · simpa only [d,ite_eq_left hi] using hg i hi
    · rw [hz i hi,show d i = ht.from (D i) ≫ ho.to N from ite_eq_right hi,Q.map_comp,
        (localizedZero Q O ho ht).eq_of_src (Q.map (ho.to N)) 0,comp_zero]
  rw [eq]
  exact hs t (fun i hi => (e i).trans (ite_eq_left hi))
end UnderlyingWedges

namespace UnderlyingWedges
open LevelSpec Topology Set
open private isClosed_point from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

lemma compactSupport {D : TelescopeSpec.J.{u} → Sp.{u}}
    (P : LevelModel.FinalLevels orth (Discrete.functor D)) (n : ℕ)
    {K : Type} [TopologicalSpace K] [CompactSpace K] (f : C(K,orth.obj P.s.pt n)) :
    ∃ s : Finset TelescopeSpec.J.{u}, ∀ z, ∃ i ∈ s, f z ∈ range (orth.map (P.s.ι.app ⟨i⟩) n).hom := by
  classical
  let X := orth.obj P.s.pt n
  let a (k : ℕ) := (orth.map (P.s.ι.app ⟨⟨k⟩⟩) n).hom
  have cover (x : X) : ∃ k, x ∈ range (a k) := by
    rcases P.cover n x with rfl|⟨⟨⟨k⟩⟩,y,h⟩
    · exact ⟨0,_,(orth.map (P.s.ι.app ⟨⟨0⟩⟩) n).point_eq⟩
    · exact ⟨k,y,h⟩
  let first (x : X) := Nat.find (cover x)
  have := (LevelModel.orthConcrete.cg P.s.pt n).1
  have : T1Space X := ⟨isClosed_point (LevelModel.orthConcrete.cg P.s.pt n).2⟩
  have cl (S : Set X) (h : InjOn first S) : IsClosed S := by
    apply P.closed
    rintro ⟨⟨k⟩⟩
    let T := S ∩ range (a k)
    have fin : T.Finite := (finite_Iic k).of_injOn (f := first)
      (fun x hx => Nat.find_min' (cover x) hx.2) (h.mono inter_subset_left)
    have eq : a k ⁻¹' S = a k ⁻¹' T := by
      ext y
      exact ⟨fun hy => ⟨hy,y,rfl⟩, fun hy => hy.1⟩
    change IsClosed (a k ⁻¹' S)
    rw [eq]
    exact fin.isClosed.preimage (a k).continuous
  obtain ⟨S,hS,hinj,he⟩ := (show SurjOn first (range f) (first '' range f) from
    Subset.rfl).exists_subset_injOn_image_eq
  have hc := (isCompact_range f.continuous).of_isClosed_subset (cl S hinj) hS
  have hd : IsDiscrete S := isDiscrete_iff_forall_mem_exists_isClosed.mpr
    fun t ht => ⟨t,cl t (hinj.mono ht),inter_eq_self_of_subset_left ht⟩
  have fin := (hc.finite hd).image first
  rw [he] at fin
  refine ⟨fin.toFinset.image (fun i => (⟨i⟩ : TelescopeSpec.J.{u})),fun z => ⟨⟨first (f z)⟩,?_,Nat.find_spec (cover (f z))⟩⟩
  exact Finset.mem_image_of_mem _ (fin.mem_toFinset.mpr (mem_image_of_mem _ (mem_range_self z)))
end UnderlyingWedges

namespace UnderlyingWedges
open LevelSpec
variable {D : TelescopeSpec.J.{u} → Sp.{u}} {N : Sp.{u}} {a : ∀ i, D i ⟶ N}

lemma fixedLevel (ha : IsColimit (Cofan.mk _ a)) (n : ℕ)
    {K : Type} [TopologicalSpace K] [CompactSpace K] (f : C(K,orth.obj N n)) :
    ∃ s : Finset TelescopeSpec.J.{u}, ∀ g : N ⟶ N, (∀ i ∈ s, a i ≫ g = a i) →
      ∀ z, orth.map g n (f z) = f z := by
  let P := LevelModel.orthFinal (Discrete.functor D)
  let e : P.s.pt ≅ N := P.hc.coconePointUniqueUpToIso ha
  have he (i) : P.s.ι.app ⟨i⟩ ≫ e.hom = a i :=
    P.hc.comp_coconePointUniqueUpToIso_hom ha ⟨i⟩
  obtain ⟨s,hs⟩ := compactSupport P n ((orth.map e.inv n).hom.comp f)
  refine ⟨s,fun g hg z => ?_⟩
  obtain ⟨i,hi,y,hy⟩ := hs z
  have eq : orth.map (a i) n y = f z := by
    rw [← he,orth.comp]
    change orth.map e.hom n ((orth.map (P.s.ι.app ⟨i⟩) n).hom y) = _
    rw [hy]
    exact congrArg (fun k => orth.map k n (f z)) e.inv_hom_id
  rw [← eq]
  exact congrArg (fun k => orth.map k n y) (hg i hi)

lemma fixedPi (ha : IsColimit (Cofan.mk _ a)) (j : ℤ)
    (x : stablePi (restriction.obj N).obj j) :
    ∃ s : Finset TelescopeSpec.J.{u}, ∀ g : N ⟶ N, (∀ i ∈ s, a i ≫ g = a i) →
      stablePiMap (restriction.map g).hom j x = x := by
  let : PreservesFilteredColimitsOfSize.{0,0} (forget AddCommGrpCat.{u}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits.{u,u} _
  let B := stablePiDiagram (restriction.obj N).obj j
  obtain ⟨m,y,rfl⟩ := Concrete.colimit_exists_rep B x
  obtain ⟨b⟩ := y
  obtain ⟨s,hs⟩ := fixedLevel ha (tailStart j + m) b.val
  refine ⟨s,fun g hg => ?_⟩
  unfold stablePiMap
  erw [← ConcreteCategory.comp_apply,ι_colimMap,ConcreteCategory.comp_apply]
  apply congrArg (fun y => colimit.ι B m y)
  apply congrArg Quotient.mk'
  apply GenLoop.ext
  exact hs g hg
end UnderlyingWedges

namespace UnderlyingWedges
variable {D : TelescopeSpec.J.{u} → Sp.{u}} {N : Sp.{u}} {a : ∀ i, D i ⟶ N}

lemma fixedSphere (ha : IsColimit (Cofan.mk _ a)) (j : ℤ)
    (x : test j ⟶ underlying.obj N) :
    ∃ s : Finset TelescopeSpec.J.{u}, ∀ g : N ⟶ N, (∀ i ∈ s, a i ≫ g = a i) →
      x ≫ underlying.map g = x := by
  obtain ⟨z,hz⟩ := Triangles.repAll.{u} j
  let t := (Triangles.πfac j).app (restriction.obj N)
  let y := (Triangles.P j).map x z
  obtain ⟨s,hs⟩ := fixedPi ha j (t.hom y)
  refine ⟨s,fun g hg => ?_⟩
  apply (hz _).1
  simp only [Functor.map_comp,ConcreteCategory.comp_apply]
  apply (ConcreteCategory.isIso_iff_bijective t.hom).mp inferInstance |>.1
  have nat : (Triangles.P j).map (underlying.map g) ≫ t.hom =
      t.hom ≫ stablePiMap (restriction.map g).hom j :=
    (Triangles.πfac j).hom.naturality (restriction.map g)
  exact (ConcreteCategory.congr_hom nat y).trans (hs g hg)
end UnderlyingWedges
section
variable [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}] [MonoidalClosed Sp.{u}]
    (hw : weakEquivalences Sp.{u} = orthWeak)
    (A : Sp.{u}) [MonObj A] [ModelCategory (CategoryTheory.Mod Sp A)]
    (tr : ∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), WeakEquivalence p ↔ WeakEquivalence p.hom)

include hw tr in
theorem moduleWedges :
    HasColimitsOfShape (Discrete TelescopeSpec.J.{u}) (W A).Localization := by
  have := moduleLocalization hw A tr
  have : HasColimitsOfSize.{u,u} Sp.{u} := LevelModel.orthColimits
  have : HasColimitsOfShape (Discrete TelescopeSpec.J.{u}) (CategoryTheory.Mod Sp A) := by
    constructor
    intro D
    let M := fun i => D.obj ⟨i⟩
    obtain ⟨_,_,⟨h⟩,_⟩ := Wedges.strict M
    have : HasColimit (Discrete.functor M) := HasColimit.mk ⟨_,h⟩
    exact hasColimit_of_iso (F := Discrete.functor M) (Discrete.natIso (fun _ => Iso.refl _))
  exact localizationCoproducts (W A).Q _

include hw tr in
theorem forgetWedges [Preadditive (W A).Localization] [Preadditive H.{u}]
    (V : (W A).Localization ⥤ H.{u}) [V.Additive]
    (v : (W A).Q ⋙ V ≅ U A ⋙ underlying) :
    PreservesColimitsOfShape (Discrete TelescopeSpec.J.{u}) V := by
  have := moduleLocalization hw A tr
  have : HasColimitsOfSize.{u,u} Sp.{u} := LevelModel.orthColimits
  let G := CofibrantObject.ι ⋙ (W A).Q
  let := Localization.essSurj G (weakEquivalences (CofibrantObject (CategoryTheory.Mod Sp A)))
  constructor
  intro D
  let M := fun i : TelescopeSpec.J.{u} => G.objPreimage (D.obj ⟨i⟩)
  obtain ⟨N,a,⟨ha⟩,⟨hb⟩⟩ := Wedges.strict (fun i => (M i).obj)
  have : PreservesColimit (Discrete.functor (fun i => G.obj (M i))) V := by
    apply preservesColimit_of_preserves_colimit_cocone (localizedWedge (W A).Q ha)
    refine (isColimitMapCoconeCofanMkEquiv V _ _).symm ?_
    refine (UnderlyingWedges.fromStrict (W A).Q _ (moduleInitial A) (moduleTerminal A) V ha ?_).some
    intro j x
    obtain ⟨s,hs⟩ := UnderlyingWedges.fixedSphere hb j (x ≫ v.hom.app N)
    refine ⟨s,fun g hg => ?_⟩
    have h := hs g.hom (fun i hi => congrArg (fun k => k.hom) (hg i hi))
    apply (cancel_mono (v.hom.app N)).mp
    rw [Category.assoc,show V.map ((W A).Q.map g) ≫ v.hom.app N =
      v.hom.app N ≫ underlying.map g.hom from v.hom.naturality g,← Category.assoc,h]
  exact preservesColimit_of_iso_diagram _ (K₁ := Discrete.functor (fun i => G.obj (M i)))
    (Discrete.natIso (fun i => G.objObjPreimageIso (D.obj i)))

include hw tr in
theorem moduleTelescopes [Preadditive (W A).Localization] [Preadditive H.{u}]
    (V : (W A).Localization ⥤ H.{u}) [V.Additive]
    (v : (W A).Q ⋙ V ≅ U A ⋙ underlying)
    (S : ℤ → ((W A).Localization ≌ (W A).Localization))
    (cones : ∀ (X : (W A).Localization) (f : X ⟶ X),
      ∃ (Z : (W A).Localization) (g : X ⟶ Z) (d : Z ⟶ (S 1).functor.obj X),
      triangle (S 1).functor f g d ∧ conePair (V.map f) (V.map g) ∧
      ∀ n, conePair (((S n).functor ⋙ V).map f) (((S n).functor ⋙ V).map g)) :
    telescopes V S := by
  have := moduleWedges hw A tr
  have := forgetWedges hw A tr V v
  have : ∀ n, (S n).functor.Additive := fun n => moduleShiftAdditive hw A tr (S n)
  refine buildTelescopes V S ?_ cones
  intro D
  let a := Sigma.ι D.obj
  let h := coproductIsCoproduct D.obj
  exact ⟨_,a,⟨h⟩,⟨isColimitCofanMkObjOfIsColimit V D.obj a h⟩,
    fun n => ⟨isColimitCofanMkObjOfIsColimit ((S n).functor ⋙ V) D.obj a h⟩⟩
end

namespace FreeComparison
open MonObj BraidedCategory
variable [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
    {A : Sp.{u}} [MonObj A] [MonoidalCategory (CategoryTheory.Mod Sp A)]
    [SymmetricCategory (CategoryTheory.Mod Sp A)] (r : Relative A)

lemma leftQ (M : CategoryTheory.Mod Sp A) :
    (r.unit.hom).hom ▷ M.X ≫ r.q _ M ≫ (λ_ M).hom.hom = action M := by
  have h := r.natural r.unit.hom (𝟙 M)
  rw [tensorHom_id,Mod.id_hom',tensorHom_id] at h
  rw [← Category.assoc,← h,Category.assoc]
  exact r.left M

def laxUnit : 𝟙_ Sp.{u} ⟶ (U A).obj (𝟙_ (CategoryTheory.Mod Sp A)) :=
  η[A] ≫ r.unit.hom.hom

lemma laxLeft (M : CategoryTheory.Mod Sp A) :
    (λ_ M.X).hom = (laxUnit r) ▷ M.X ≫ r.q _ M ≫ (λ_ M).hom.hom := by
  unfold laxUnit
  rw [comp_whiskerRight,Category.assoc,leftQ]
  exact (ModObj.one_smul (M := A) M.X).symm

lemma laxRight (M : CategoryTheory.Mod Sp A) :
    (ρ_ M.X).hom = M.X ◁ (laxUnit r) ≫ r.q M _ ≫ (ρ_ M).hom.hom := by
  rw [← braiding_leftUnitor, laxLeft r,← braiding_leftUnitor M]
  change _ = M.X ◁ laxUnit r ≫ r.q M _ ≫ (β_ M _).hom.hom ≫ (λ_ M).hom.hom
  erw [← Category.assoc (r.q _ _),r.symmetry,Category.assoc,braiding_naturality_right_assoc]

@[instance_reducible] def forgetLax : (U A).LaxMonoidal where
  ε := laxUnit r
  «μ» := r.q
  μ_natural_left f Y := by
    have h := (r.natural f (𝟙 Y)).symm
    rw [tensorHom_id,Mod.id_hom',tensorHom_id] at h
    exact h
  μ_natural_right X f := by
    have h := (r.natural (𝟙 X) f).symm
    rw [id_tensorHom,Mod.id_hom',id_tensorHom] at h
    exact h
  associativity := r.assoc
  left_unitality := laxLeft r
  right_unitality := laxRight r

@[instance_reducible] def freeOplax : (free A).OplaxMonoidal :=
  letI := forgetLax r
  (show free A ⊣ U A from adj A).leftAdjointOplaxMonoidal

end FreeComparison

namespace FreeComparison
open MonObj BraidedCategory
variable [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
    {A : Sp.{u}} [MonObj A] [MonoidalCategory (CategoryTheory.Mod Sp A)]
    [SymmetricCategory (CategoryTheory.Mod Sp A)] (r : Relative A)

def delta (X Y : Sp.{u}) : (free A).obj (X ⊗ Y) ⟶ (free A).obj X ⊗ (free A).obj Y :=
  ((adj A).homEquiv _ _).symm (((adj A).unit.app X ⊗ₘ (adj A).unit.app Y) ≫ r.q _ _)

lemma deltaUnderlying (X Y : Sp.{u}) :
    (delta r X Y).hom = (α_ A X Y).inv ≫ insertFree r ((free A).obj X) Y := by
  let M := (free A).obj X
  let N := (free A).obj Y
  have e : A ◁ (adj A).unit.app X ≫ action M = 𝟙 (A ⊗ X) :=
    congrArg (fun f => f.hom) ((adj A).left_triangle_components X)
  change A ◁ (((adj A).unit.app X ⊗ₘ (adj A).unit.app Y) ≫ r.q M N) ≫
    γ[A,(M ⊗ N).X] = _
  erw [whiskerLeft_comp,Category.assoc,r.linear,MonoidalCategory.tensorHom_def,whiskerLeft_comp,
    Category.assoc,associator_inv_naturality_right_assoc,
    associator_inv_naturality_middle_assoc,whisker_exchange_assoc,← comp_whiskerRight_assoc]
  unfold action at e
  erw [e,id_whiskerRight,Category.id_comp]
  rfl

lemma deltaIso [MonoidalClosed Sp.{u}] (X Y : Sp.{u}) : IsIso (delta r X Y) := by
  have : IsIso (delta r X Y).hom := by
    rw [deltaUnderlying]
    have := insertIso r ((free A).obj X) Y
    infer_instance
  let e := asIso (delta r X Y).hom
  have : IsModHom A e.hom := (delta r X Y).isModHom
  exact ⟨⟨e.inv⟩,Mod.hom_ext _ _ e.hom_inv_id,Mod.hom_ext _ _ e.inv_hom_id⟩

lemma deltaSymm (X Y : Sp.{u}) : delta r X Y ≫ (β_ _ _).hom =
    (free A).map (β_ X Y).hom ≫ delta r Y X := by
  unfold delta
  rw [← Adjunction.homEquiv_naturality_right_symm,← Adjunction.homEquiv_naturality_left_symm]
  congr 1
  change (_ ≫ r.q _ _) ≫ (β_ ((free A).obj X) ((free A).obj Y)).hom.hom = _
  erw [Category.assoc,r.symmetry,braiding_naturality_assoc]
end FreeComparison

namespace FreeComparison
open MonObj
variable [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
    {A : Sp.{u}} [MonObj A] [MonoidalCategory (CategoryTheory.Mod Sp A)]
    [SymmetricCategory (CategoryTheory.Mod Sp A)] (r : Relative A)

lemma etaEq :
    ((adj A).homEquiv _ _).symm (laxUnit r) = (regular A).hom ≫ r.unit.hom := by
  apply ((adj A).homEquiv _ _).symm_apply_eq.mpr
  change η[A] ≫ r.unit.hom.hom = ((λ_ (𝟙_ Sp.{u})).inv ≫ η[A] ▷ (𝟙_ Sp.{u})) ≫
    (ρ_ A).hom ≫ r.unit.hom.hom
  rw [Category.assoc,rightUnitor_naturality_assoc]
  erw [← unitors_equal,Iso.inv_hom_id_assoc]

variable [MonoidalClosed Sp.{u}]

@[instance_reducible]
def freeMonoidal : (free A).Monoidal := by
  letI := freeOplax r
  have : IsIso (Functor.OplaxMonoidal.η (free A)) := by
    change IsIso (((adj A).homEquiv _ _).symm (laxUnit r))
    rw [etaEq]
    infer_instance
  have : ∀ X Y, IsIso (Functor.OplaxMonoidal.δ (free A) X Y) := deltaIso r
  exact Functor.Monoidal.ofOplaxMonoidal (free A)

@[instance_reducible]
def freeBraided : (free A).Braided := by
  letI := freeMonoidal r
  refine { braided := ?_ }
  intro X Y
  apply (cancel_epi (Functor.OplaxMonoidal.δ (free A) X Y)).mp
  have h : Functor.OplaxMonoidal.δ (free A) X Y ≫ (β_ _ _).hom =
      (free A).map (β_ X Y).hom ≫ Functor.OplaxMonoidal.δ (free A) Y X := deltaSymm r X Y
  rw [← Category.assoc,Functor.Monoidal.δ_μ,Category.id_comp,← Category.assoc,h,
    Category.assoc,Functor.Monoidal.δ_μ,Category.comp_id]
end FreeComparison

namespace FreeComparison
open MonObj
variable [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
    {A : Sp.{u}} [MonObj A] [MonoidalCategory (CategoryTheory.Mod Sp A)]
    [SymmetricCategory (CategoryTheory.Mod Sp A)] (r : Relative A)

lemma actionTranspose (M : CategoryTheory.Mod Sp A) {X Y : Sp.{u}}
    (a : X ⟶ A) (b : Y ⟶ M.X) :
    delta r X Y ≫
      (((adj A).homEquiv X (Mod.regular A)).symm a ⊗ₘ ((adj A).homEquiv Y M).symm b) ≫
      r.unit.hom ▷ M ≫ (λ_ M).hom =
      ((adj A).homEquiv _ M).symm ((a ⊗ₘ b) ≫ γ[A,M.X]) := by
  let f := ((adj A).homEquiv X (Mod.regular A)).symm a
  let g := ((adj A).homEquiv Y M).symm b
  have hf : (adj A).unit.app X ≫ f.hom = a := ((adj A).homEquiv X (Mod.regular A)).apply_symm_apply a
  have hg : (adj A).unit.app Y ≫ g.hom = b := ((adj A).homEquiv Y M).apply_symm_apply b
  unfold delta
  rw [← Adjunction.homEquiv_naturality_right_symm]
  apply congrArg ((adj A).homEquiv _ M).symm
  change ((_ ⊗ₘ _) ≫ r.q _ _) ≫ (f ⊗ₘ g).hom ≫ (r.unit.hom ▷ M ≫ (λ_ M).hom).hom = _
  erw [Category.assoc,← Category.assoc (r.q _ _),r.natural,Category.assoc,r.left,
    ← Category.assoc,tensorHom_comp_tensorHom,hf,hg]
end FreeComparison
namespace FreeComparison
section
variable {C D E T : Type*} [Category* C] [Category* D] [Category* E] [Category* T]
    {G : C ⥤ D} {U : D ⥤ C} (a : G ⊣ U)
    (P : C ⥤ E) (Q : D ⥤ T) {F : E ⥤ T} {V : T ⥤ E} (b : F ⊣ V)
    (v : Q ⋙ V ≅ U ⋙ P) (c : P ⋙ F ⟶ G ⋙ Q)
    (hc : ∀ X, b.unit.app (P.obj X) ≫ V.map (c.app X) =
      P.map (a.unit.app X) ≫ v.inv.app (G.obj X))

include hc in
lemma transpose {X : C} {M : D} (x : X ⟶ U.obj M) :
    b.homEquiv _ _ (c.app X ≫ Q.map ((a.homEquiv X M).symm x)) =
      P.map x ≫ v.inv.app M := by
  let f := (a.homEquiv X M).symm x
  have h : a.unit.app X ≫ U.map f = x := (a.homEquiv X M).apply_symm_apply x
  have hv : v.inv.app (G.obj X) ≫ V.map (Q.map f) = P.map (U.map f) ≫ v.inv.app M :=
    (v.inv.naturality f).symm
  change b.unit.app (P.obj X) ≫ V.map (c.app X ≫ Q.map f) = _
  rw [V.map_comp,← Category.assoc,hc,Category.assoc,hv,← Category.assoc,← P.map_comp,h]
end
end FreeComparison

namespace FreeComparison
open Functor.LaxMonoidal Functor.LaxBraided BraidedCategory
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]
  (P : C ⥤ D) [P.Braided] [P.EssSurj] (F : D ⥤ E) [F.Monoidal]

lemma braidOfComp (hc : ∀ B T, μ (P ⋙ F) B T ≫ (P ⋙ F).map (β_ B T).hom =
    (β_ _ _).hom ≫ μ (P ⋙ F) T B) (X Y : D) :
    μ F X Y ≫ F.map (β_ X Y).hom = (β_ _ _).hom ≫ μ F Y X := by
  have h (B T : C) : μ F (P.obj B) (P.obj T) ≫ F.map (β_ _ _).hom =
      (β_ _ _).hom ≫ μ F (P.obj T) (P.obj B) := by
    apply (cancel_mono (F.map (μ P T B))).mp
    have e := hc B T
    change (μ F _ _ ≫ F.map (μ P B T)) ≫ F.map (P.map (β_ B T).hom) =
      (β_ _ _).hom ≫ μ F _ _ ≫ F.map (μ P T B) at e
    rw [Category.assoc,← F.map_comp,braided,F.map_comp] at e
    rw [Category.assoc,Category.assoc,e]
  let f := (P.objObjPreimageIso X).hom
  let g := (P.objObjPreimageIso Y).hom
  apply (cancel_epi (F.map f ⊗ₘ F.map g)).mp
  rw [μ_natural_assoc,← F.map_comp,braiding_naturality,F.map_comp,
    ← Category.assoc,h,Category.assoc,braiding_naturality_assoc,μ_natural]

end FreeComparison

namespace FreeComparison
open Functor.LaxMonoidal Functor.LaxBraided
theorem liftBraided {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]
    (P : C ⥤ D) [P.Braided] (W : MorphismProperty C) [W.ContainsIdentities]
    [P.IsLocalization W] (F : D ⥤ E) (G : C ⥤ E) [G.Braided] (e : P ⋙ F ≅ G) :
    ∃ _ : F.Braided, e.hom.IsMonoidal := by
  let := Localization.essSurj P W
  let : Localization.Lifting P W G F := ⟨e⟩
  let := Localization.Monoidal.functorMonoidalOfComp P W F G
  have he : e.hom.IsMonoidal := Localization.Monoidal.lifting_isMonoidal P W F G
  have : e.symm.hom.IsMonoidal := show e.inv.IsMonoidal from inferInstance
  have h : ∀ B T, μ (P ⋙ F) B T ≫ (P ⋙ F).map (β_ B T).hom =
      (β_ _ _).hom ≫ μ (P ⋙ F) T B :=
    (Functor.LaxBraided.ofNatIso e.symm).braided
  let m : F.Braided := { braided := braidOfComp P F h }
  exact ⟨m,he⟩

lemma mapCof {C D : Type*} [Category* C] [Category* D] [ModelCategory C] [ModelCategory D]
    {G : C ⥤ D} {T : D ⥤ C} (a : G ⊣ T)
    (fib : ∀ {X Y : D} (p : X ⟶ Y), Fibration p → Fibration (T.map p))
    (tr : ∀ {X Y : D} (p : X ⟶ Y), WeakEquivalence p → WeakEquivalence (T.map p))
    (X : C) [IsCofibrant X] : IsCofibrant (G.obj X) := by
  let := a.isLeftAdjoint
  rw [isCofibrant_iff_of_isInitial (G.map (initial.to X)) (IsInitial.isInitialObj G _ initialIsInitial),
    cofibration_iff,← trivialFibrations_llp]
  intro Y Z p hp
  obtain ⟨h₁,h₂⟩ := (mem_trivialFibrations_iff p).mp hp
  rw [a.hasLiftingProperty_iff]
  have := fib p h₁
  have := tr p h₂
  exact ModelCategory.cm4b _ _
end FreeComparison
namespace FreeComparison
open Functor.LaxMonoidal Functor.Monoidal
variable {C D : Type*} [Category* C] [Category* D] [ModelCategory C] [ModelCategory D]
  [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
  [(cofibrantObjects C).IsMonoidal] [(cofibrantObjects D).IsMonoidal]
  (G : C ⥤ D) [G.Braided] (h : ∀ X : CofibrantObject C, IsCofibrant (G.obj X.obj))

def res : CofibrantObject C ⥤ CofibrantObject D :=
  (cofibrantObjects D).lift (CofibrantObject.ι ⋙ G) h

def resCore : (res G h).CoreMonoidal where
  εIso := (cofibrantObjects D).isoMk (εIso G)
  μIso X Y := (cofibrantObjects D).isoMk (μIso G X.obj Y.obj)
  μIso_hom_natural_left f X := (cofibrantObjects D).ι.map_injective
    (μ_natural_left G f.hom X.obj)
  μIso_hom_natural_right X f := (cofibrantObjects D).ι.map_injective
    (μ_natural_right G X.obj f.hom)
  associativity X Y Z := (cofibrantObjects D).ι.map_injective
    (Functor.LaxMonoidal.associativity G X.obj Y.obj Z.obj)
  left_unitality X := (cofibrantObjects D).ι.map_injective
    (left_unitality G X.obj)
  right_unitality X := (cofibrantObjects D).ι.map_injective
    (right_unitality G X.obj)

instance : (res G h).Braided where
  toMonoidal := (resCore G h).toMonoidal
  braided X Y := (cofibrantObjects D).ι.map_injective
    ((inferInstance : G.LaxBraided).braided X.obj Y.obj)
end FreeComparison

namespace FreeComparison
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

/-- The oplax tensor comparison for the derived functor, evaluated before localization. -/
lemma compareDelta {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    (P : C ⥤ D) [P.Monoidal] (F : D ⥤ E) [F.Monoidal] (K : C ⥤ E) [K.Monoidal]
    (c : P ⋙ F ⟶ K) [c.IsMonoidal] (X Y : C) :
    δ F (P.obj X) (P.obj Y) ≫ (c.app X ⊗ₘ c.app Y) =
    F.map (μ P X Y) ≫ c.app (X ⊗ Y) ≫ δ K X Y := by
  have h : (μ F (P.obj X) (P.obj Y) ≫ F.map (μ P X Y)) ≫ c.app (X ⊗ Y) =
      (c.app X ⊗ₘ c.app Y) ≫ μ K X Y := (inferInstance : c.IsMonoidal).tensor X Y
  apply (cancel_epi (μ F (P.obj X) (P.obj Y))).mp
  rw [μ_δ_assoc,← Category.assoc,← Category.assoc,h,Category.assoc,μ_δ,Category.comp_id]

lemma unitPair {C : Type*} [Category* C] [MonoidalCategory C]
    {X Y R M : C} (f : X ⟶ R) (g : Y ⟶ M) (e : R ⟶ 𝟙_ C) :
    (f ⊗ₘ g) ≫ e ▷ M ≫ (λ_ M).hom = (f ≫ e) ▷ Y ≫ (λ_ Y).hom ≫ g := by
  rw [tensorHom_comp_whiskerRight_assoc,MonoidalCategory.tensorHom_def,Category.assoc,leftUnitor_naturality]

/-- Only X, Y and the tensor unit need be cofibrant. In particular no
monoidal comparison for Q on the target M is used. -/
lemma actionImage {C D : Type*} [Category* C] [Category* D] [ModelCategory C]
    [MonoidalCategory C] [(cofibrantObjects C).IsMonoidal] [MonoidalCategory D]
    (Q : C ⥤ D) [(CofibrantObject.ι ⋙ Q).Monoidal] (X Y : CofibrantObject C)
    {R M : C} (f : X.obj ⟶ R) (g : Y.obj ⟶ M) (e : R ⟶ 𝟙_ C) :
    δ (CofibrantObject.ι ⋙ Q) X Y ≫ (Q.map f ⊗ₘ Q.map g) ≫
      (Q.map e ≫ η (CofibrantObject.ι ⋙ Q)) ▷ Q.obj M ≫ (λ_ (Q.obj M)).hom =
    Q.map ((f ⊗ₘ g) ≫ e ▷ M ≫ (λ_ M).hom) := by
  let L := CofibrantObject.ι ⋙ Q
  let k : X ⟶ 𝟙_ (CofibrantObject C) := ObjectProperty.homMk (f ≫ e)
  rw [unitPair,unitPair,← Category.assoc (Q.map f),← Q.map_comp,comp_whiskerRight,Category.assoc]
  change δ L X Y ≫ L.map k ▷ L.obj Y ≫ η L ▷ L.obj Y ≫ (λ_ (L.obj Y)).hom ≫ Q.map g = _
  rw [δ_natural_left_assoc,left_unitality_hom_assoc,Q.map_comp,Q.map_comp]
  rfl

section
variable {C D E T : Type*} [Category* C] [Category* D] [Category* E] [Category* T]
    [ModelCategory C] [ModelCategory D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory T]
    [BraidedCategory C] [BraidedCategory D] [BraidedCategory E] [BraidedCategory T]
    [(cofibrantObjects C).IsMonoidal] [(cofibrantObjects D).IsMonoidal]
    {G : C ⥤ D} [G.Braided] {U : D ⥤ C} (a : G ⊣ U)
    (P : C ⥤ E) [P.IsLocalization (weakEquivalences C)] [(CofibrantObject.ι ⋙ P).Braided]
    (Q : D ⥤ T) [(CofibrantObject.ι ⋙ Q).Braided]
    {F : E ⥤ T} {V : T ⥤ E} (b : F ⊣ V)
    (v : Q ⋙ V ≅ U ⋙ P) (c : P ⋙ F ⟶ G ⋙ Q)
    (hc : ∀ X, IsCofibrant X → IsIso (c.app X))
    (hu : ∀ X, b.unit.app (P.obj X) ≫ V.map (c.app X) =
      P.map (a.unit.app X) ≫ v.inv.app (G.obj X))
    (h : ∀ X : CofibrantObject C, IsCofibrant (G.obj X.obj))

include hc hu h in
/-- Transport the strict action through the two localizations. The generators
come from cofibrant objects, and the target module is arbitrary. -/
lemma descend {R : D} (u : R ≅ 𝟙_ D) :
    ∃ _ : F.Braided, ∀ (M : D) (X Y : CofibrantObject C)
      (x : X.obj ⟶ U.obj R) (y : Y.obj ⟶ U.obj M) (z : X.obj ⊗ Y.obj ⟶ U.obj M),
      δ G X.obj Y.obj ≫ ((a.homEquiv _ _).symm x ⊗ₘ (a.homEquiv _ _).symm y) ≫
        u.hom ▷ M ≫ (λ_ M).hom = (a.homEquiv _ _).symm z →
      ((P.map x ≫ v.inv.app R) ⊗ₘ (P.map y ≫ v.inv.app M)) ≫
        underlyingAction b (Q.mapIso u ≪≫ (εIso (CofibrantObject.ι ⋙ Q)).symm) (Q.obj M) ≫
          v.hom.app M =
        μ (CofibrantObject.ι ⋙ P) X Y ≫ P.map z := by
  let L := CofibrantObject.ι ⋙ P
  let J := CofibrantObject.ι ⋙ Q
  let K := res G h ⋙ J
  have hh (X : CofibrantObject C) : IsIso (c.app X.obj) := hc X.obj X.property
  let e : L ⋙ F ≅ K := NatIso.ofComponents (fun X => asIso (c.app X.obj))
    (fun f => c.naturality f.hom)
  obtain ⟨br,he⟩ := liftBraided L (weakEquivalences _) F K e
  refine ⟨br,?_⟩
  intro M X Y x y z eq
  let f := (a.homEquiv _ _).symm x
  let g := (a.homEquiv _ _).symm y
  let i := Q.mapIso u ≪≫ (εIso J).symm
  have k : δ F (P.obj X.obj) (P.obj Y.obj) ≫ (c.app X.obj ⊗ₘ c.app Y.obj) =
      F.map (μ L X Y) ≫ c.app (X.obj ⊗ Y.obj) ≫ Q.map (δ G X.obj Y.obj) ≫
        δ J ((res G h).obj X) ((res G h).obj Y) :=
    compareDelta L F K e.hom X Y
  have w : δ F (P.obj X.obj) (P.obj Y.obj) ≫
      ((c.app X.obj ≫ Q.map f) ⊗ₘ (c.app Y.obj ≫ Q.map g)) ≫
      i.hom ▷ Q.obj M ≫ (λ_ (Q.obj M)).hom =
      F.map (μ L X Y) ≫ c.app (X.obj ⊗ Y.obj) ≫ Q.map ((a.homEquiv _ _).symm z) := by
    rw [← tensorHom_comp_tensorHom,Category.assoc,← Category.assoc (δ F _ _),k]
    simp only [Category.assoc]
    erw [actionImage Q ((res G h).obj X) ((res G h).obj Y) f g u.hom, ← Q.map_comp,eq]
  have l := multiplication b i (𝟙 (P.obj X.obj ⊗ P.obj Y.obj))
    (c.app X.obj ≫ Q.map f) (c.app Y.obj ≫ Q.map g)
  erw [F.map_id,Category.id_comp,Category.id_comp,μIso_inv,w,
    Adjunction.homEquiv_naturality_left,transpose a P Q b v c hu z,
    transpose a P Q b v c hu x,transpose a P Q b v c hu y] at l
  erw [← Category.assoc,← l,Category.assoc,Category.assoc,Iso.inv_hom_id_app,Category.comp_id]
end
end FreeComparison

namespace FreeComparison
open MonObj SpectralSphereProductsSpec
section
variable [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
    [MonoidalClosed Sp.{u}] [(cofibrantObjects Sp.{u}).IsMonoidal]
    (hw : weakEquivalences Sp.{u} = orthWeak)
    (A : Sp.{u}) [MonObj A] [ModelCategory (CategoryTheory.Mod Sp A)]
    (fib : ∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), Fibration p ↔ Fibration p.hom)
    (tr : ∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), WeakEquivalence p ↔ WeakEquivalence p.hom)
    [MonoidalCategory (CategoryTheory.Mod Sp A)] [SymmetricCategory (CategoryTheory.Mod Sp A)]
    [(cofibrantObjects (CategoryTheory.Mod Sp A)).IsMonoidal]
    [MonoidalCategory (W A).Localization] [SymmetricCategory (W A).Localization]
    [(CofibrantObject.ι ⋙ (W A).Q).Braided] (r : Relative A)
    {F : H.{u} ⥤ (W A).Localization} {V : (W A).Localization ⥤ H.{u}}
    (b : F ⊣ V) (v : (W A).Q ⋙ V ≅ U A ⋙ underlying)
    [Preadditive H.{u}] [MonoidalCategory H.{u}] [SymmetricCategory H.{u}]
    [(CofibrantObject.ι ⋙ underlying.{u}).Braided]

include hw fib tr r in
theorem derivedAction {s : ConvenientSpectrum.{u}} (p : Products s) :
    ∃ _ : F.Braided, Nonempty (Action A F V b v s) := by
  let := freeBraided r
  have := spectrumLocalization hw
  obtain ⟨c,hc,hu⟩ := onCofibrants hw A fib tr b v
  have h (X : CofibrantObject Sp) : IsCofibrant ((free A).obj X.obj) :=
    mapCof (adj A) (fun f => (fib f).mp) (fun f => (tr f).mp) X.obj
  obtain ⟨br,strict⟩ := descend (adj A) underlying (W A).Q b v c hc hu h r.unit
  let e := regularUnit A r
  refine ⟨br,⟨{
    unit := e
    prod := p.prod
    sign := p.sign
    act := underlyingAction b e
    strict := ?_
    associative := p.associative
    multiplication := fun i j _ x y => multiplication b e (p.prod i j).hom x y
  }⟩⟩
  intro M X Y x y
  exact strict M X Y x y ((x ⊗ₘ y) ≫ γ[A,M.X]) (actionTranspose r M x y)

end
end FreeComparison

section
variable {C : Type v} [Category.{w} C] [Preadditive C]
    (S : C ⥤ C) (V : C ⥤ H.{u})
    {X Y X' Y' Z : C} {f : X ⟶ Y} {i : X' ⟶ Y'} {q : Y' ⟶ Z}
    {d : Z ⟶ S.obj X'}

/-- Transport a strict model along its two given isomorphisms. The
boundary must use the inverse of the source isomorphism after shifting. -/
lemma coneByModel [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
    [ModelCategory Sp.{u}] [MonoidalClosed Sp.{u}] [Preadditive H.{u}]
    (a : X ≅ X') (b : Y ≅ Y') (h : f ≫ b.hom = a.hom ≫ i)
    (t : triangle S i q d) (k : conePair (V.map i) (V.map q)) :
    triangle S f (b.hom ≫ q) (d ≫ S.map a.inv) ∧
      conePair (V.map f) (V.map (b.hom ≫ q)) := by
  have hi : i ≫ b.inv = a.inv ≫ f := by
    rw [← cancel_epi a.hom,← Category.assoc,← h,Category.assoc,
      Iso.hom_inv_id,Category.comp_id,Iso.hom_inv_id_assoc]
  have hq : q ≫ (Iso.refl Z).hom = b.inv ≫ b.hom ≫ q := by simp
  have hd : d ≫ S.map a.inv = (Iso.refl Z).hom ≫ d ≫ S.map a.inv := by simp
  have hs : S.map i ≫ S.map b.inv = S.map a.inv ≫ S.map f := by
    rw [← S.map_comp,hi,S.map_comp]
  refine ⟨⟨ModuleCofiberTriangles.Geometry.moveAdjacent a.symm b.symm (Iso.refl Z) hi hq t.1,
    ModuleCofiberTriangles.Geometry.moveAdjacent b.symm (Iso.refl Z) (S.mapIso a.symm) hq hd t.2.1,
    ModuleCofiberTriangles.Geometry.moveAdjacent (Iso.refl Z) (S.mapIso a.symm) (S.mapIso b.symm)
      hd hs t.2.2⟩,?_⟩
  refine SpectralSphereProducts.coneTransport (V.mapIso a) (V.mapIso b) (Iso.refl _) ?_ ?_ k
  · change V.map f ≫ V.map b.hom = V.map a.hom ≫ V.map i
    rw [← V.map_comp,h,V.map_comp]
  · simp

omit [Preadditive C] in
lemma shiftedCone (T : H.{u} ⥤ H.{u}) (c : S ⋙ V ≅ V ⋙ T)
    {g : Y ⟶ Z} (k : conePair (T.map (V.map f)) (T.map (V.map g))) :
    conePair ((S ⋙ V).map f) ((S ⋙ V).map g) :=
  SpectralSphereProducts.coneTransport (c.app X) (c.app Y) (c.app Z)
    (c.hom.naturality f) (c.hom.naturality g) k
end

set_option maxHeartbeats 1800000 in
/-- Module stability for the created model structure and the balanced tensor.
The comparison in degree one is chosen with the cofiber boundary. -/
theorem stable : ModuleStabilitySpec.Expected.stable.{u} := by
  intro m t b cl co d s₀ h₀ h₁ hd he hc A ma ca mc hf hw tm bm cm rel
    tl bl br F V adj v
  obtain ⟨r⟩ := rel
  obtain ⟨ph,th,bh,ch,s,hs,⟨p⟩⟩ := SpectralSphereProducts.products d s₀ h₀ h₁ hd he hc
  obtain ⟨pl,av⟩ := moduleAdditivity he A hf hw r adj v
  obtain ⟨bf,act⟩ := FreeComparison.derivedAction he A hf hw r adj v p
  let P := ModuleStabilitySpec.sphere s
  let B := tensorShift P p.unit p.prod
  let u := freeUnit F P p.unit
  let l := freeProd F P p.prod
  let S := tensorShift (F.obj ∘ P) u l
  let w := regularUnit A r
  let c₀ : ∀ n, (S n).functor ⋙ V ≅ V ⋙ (B n).functor :=
    forgetShift F P p.unit p.prod adj
  have add (n) := moduleShiftAdditive he A hw (S n)
  obtain ⟨σ,e,cofib⟩ := ModuleCofiberTriangles.cofibers d s₀ h₀ h₁ hd he hc A hf hw
    ⟨r⟩ F V adj v s hs w (B 1).isEquivalence_functor (S 1).isEquivalence_functor
      ⟨p.suspend⟩ ⟨c₀ 1⟩ (add 1)
  let c : ∀ n, (S n).functor ⋙ V ≅ V ⋙ (B n).functor := Function.update c₀ 1 e
  have ec : c 1 = e := Function.update_self 1 e c₀
  refine ⟨pl,ph,s,⟨{
    sphere_eq := hs
    additive := av
    shifts := S
    shift_add := add
    zero := (tensoringLeft _).mapIso u ≪≫ leftUnit
    compose := composeShift (F.obj ∘ P) u l
    free := freeShift (F.obj ∘ P) u l (R A) w
    tensor := fun _ => Iso.refl _
    baseShift := B
    baseObj := p.baseObj
    suspend := σ
    commutes := c
    cofibers := ?_
    models := moduleModels he A hw
    telescope := ?_
    homotopy := homotopy s hs
    action := ⟨th,bh,ch,bf,act⟩
  }⟩⟩
  · intro X Y Z i q h
    rw [ec]
    exact cofib i q h
  · refine moduleTelescopes he A hw V v S ?_
    intro X f
    obtain ⟨D,E,T,i,q,a,b,h,hi⟩ := moduleModels he A hw f
    obtain ⟨δ,t,Y,Z,j,x,y,z,hj,hq,_⟩ := cofib i q h
    obtain ⟨t',k⟩ := coneByModel (S 1).functor V a b hi t ⟨Y,Z,j,x,y,z,hj,hq⟩
    refine ⟨_,_,_,t',k,fun n => ?_⟩
    exact shiftedCone (S n).functor V (B n).functor (c n) (p.cones n _ _ k)

end IndexGeometry.TOP05.ModuleStability
