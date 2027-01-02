import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Triangles
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_8
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
import Mathlib.CategoryTheory.Functor.Derived.Adjunction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ModuleCofiberTriangles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StableModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Convolution
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureCofibrant
import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureFibrant
noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory MonObj
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
namespace IndexGeometry.TOP05.ModuleCofiberTriangles
open ModuleStabilitySpec
open TelescopeSpec TriangleSpec ConvolutionSpec OrthogonalComparison LevelSpec
universe u v w
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open ConvolutionSpec OrthogonalSpec JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs

/-- The initial orthogonal spectrum has identity the constant pointed map. -/
def initialTerminal [ModelCategory Sp.{u}] : IsTerminal (⊥_ Sp.{u}) := by
  let O := ⊥_ Sp.{u}
  let z (X : Sp.{u}) : X ⟶ O := (⟨fun _ => BasedMap.const _ _,
    fun j _ => (O.property.based j).symm⟩ : OrthogonalSpec.Map X O)
  refine IsTerminal.ofUniqueHom z ?_
  intro X m
  calc
    m = m ≫ z O := by rw [show z O = 𝟙 O from initialIsInitial.hom_ext _ _, Category.comp_id]
    _ = z X := rfl

def zeroModule [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}] (A : Sp.{u}) [MonObj A] :
    CategoryTheory.Mod Sp A where
  X := ⊥_ Sp
  mod :=
    { smul := initialTerminal.from _
      one_smul := initialTerminal.hom_ext _ _
      mul_smul := initialTerminal.hom_ext _ _ }

def moduleInitial [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}] [MonoidalClosed Sp.{u}]
    (A : Sp.{u}) [MonObj A] : IsInitial (zeroModule A) := by
  have h : IsInitial (A ⊗ (⊥_ Sp.{u})) :=
    initialIsInitial.isInitialObj (tensorLeft A) _
  refine IsInitial.ofUniqueHom (fun X => Mod.Hom.mk' (initial.to X.X) (h.hom_ext _ _)) ?_
  intro X m
  exact Mod.Hom.ext (initialIsInitial.hom_ext _ _)

def moduleTerminal [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}]
    (A : Sp.{u}) [MonObj A] : IsTerminal (zeroModule A) :=
  IsTerminal.ofUniqueHom (fun _ => Mod.Hom.mk' (initialTerminal.from _)
    (initialTerminal.hom_ext _ _)) (fun _ _ => Mod.Hom.ext (initialTerminal.hom_ext _ _))

namespace FreeComparison
section
variable [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}]
    (hw : weakEquivalences Sp.{u} = orthWeak)
    (A : Sp.{u}) [MonObj A] [ModelCategory (CategoryTheory.Mod Sp A)]
    (fib : ∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), Fibration p ↔ Fibration p.hom)
    (tr : ∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), WeakEquivalence p ↔ WeakEquivalence p.hom)

include hw tr in
theorem moduleLocalization : (W A).Q.IsLocalization (weakEquivalences (CategoryTheory.Mod Sp A)) := by
  have h : weakEquivalences (CategoryTheory.Mod Sp A) = W A := by
    unfold W
    rw [← hw]
    funext X Y p
    exact propext ((weakEquivalence_iff p).symm.trans ((tr p).trans (weakEquivalence_iff p.hom)))
  rw [h]
  infer_instance
end
end FreeComparison
theorem localizedZero {C : Type v} [Category.{w} C] [ModelCategory C]
    {E : Type*} [Category* E] (Q : C ⥤ E) [Q.IsLocalization (weakEquivalences C)]
    (O : C) (ho : IsInitial O) (ht : IsTerminal O) : IsZero (Q.obj O) := by
  have : IsCofibrant O := (isCofibrant_iff_of_isInitial (𝟙 O) ho).mpr inferInstance
  have : IsFibrant O := (isFibrant_iff_of_isTerminal (𝟙 O) ht).mpr inferInstance
  constructor
  · intro Y
    let G := FibrantObject.ι ⋙ Q
    let := Localization.essSurj G (weakEquivalences (FibrantObject C))
    let Z := G.objPreimage Y
    let e : Q.obj Z.obj ≅ Y := G.objObjPreimageIso Y
    refine ⟨⟨⟨Q.map (ho.to Z.obj) ≫ e.hom⟩,fun f => ?_⟩⟩
    obtain ⟨g,hg⟩ := map_surjective_of_isLocalization Q O Z.obj (f ≫ e.inv)
    change f = Q.map (ho.to Z.obj) ≫ e.hom
    rw [ho.hom_ext (ho.to Z.obj) g,hg,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  · intro X
    let G := CofibrantObject.ι ⋙ Q
    let := Localization.essSurj G (weakEquivalences (CofibrantObject C))
    let Z := G.objPreimage X
    let e : Q.obj Z.obj ≅ X := G.objObjPreimageIso X
    refine ⟨⟨⟨e.inv ≫ Q.map (ht.from Z.obj)⟩,fun f => ?_⟩⟩
    obtain ⟨g,hg⟩ := map_surjective_of_isLocalization Q Z.obj O (e.hom ≫ f)
    change f = e.inv ≫ Q.map (ht.from Z.obj)
    rw [ht.hom_ext (ht.from Z.obj) g,hg,Iso.inv_hom_id_assoc]
section
variable {C : Type v} [Category.{w} C] [ModelCategory C]
    {E : Type*} [Category* E] (Q : C ⥤ E) [Q.IsLocalization (weakEquivalences C)]

/-- Strictify a square which commutes only in the localization.
The extension of the path along the cofibration changes only the first leg. -/
lemma weakPushout {A B D Z : C} {i : A ⟶ B} {j : A ⟶ D} {q : B ⟶ Z} {r : D ⟶ Z}
    [IsCofibrant A] [Cofibration i] [IsCofibrant D] (h : IsPushout i j q r)
    {Y : E} (b : Q.obj B ⟶ Y) (d : Q.obj D ⟶ Y) (e : Q.map i ≫ b = Q.map j ≫ d) :
    ∃ t : Q.obj Z ⟶ Y, Q.map q ≫ t = b ∧ Q.map r ≫ t = d := by
  have := isCofibrant_of_cofibration i
  let G := FibrantObject.ι ⋙ Q
  let := Localization.essSurj G (weakEquivalences (FibrantObject C))
  let T := G.objPreimage Y
  let s : Q.obj T.obj ≅ Y := G.objObjPreimageIso Y
  obtain ⟨x,hx⟩ := map_surjective_of_isLocalization Q B T.obj (b ≫ s.inv)
  obtain ⟨y,hy⟩ := map_surjective_of_isLocalization Q D T.obj (d ≫ s.inv)
  have rel : LeftHomotopyRel (i ≫ x) (j ≫ y) := by
    rw [LeftHomotopyRel.iff_map_eq Q,Q.map_comp,Q.map_comp,hx,hy,← Category.assoc,e,
      Category.assoc]
  obtain ⟨P,_⟩ := PathObject.exists_very_good T.obj
  let H := rel.rightHomotopy P
  have sq : CommSq H.h i P.p₀ x := ⟨H.h₀⟩
  have eq : i ≫ sq.lift ≫ P.p₁ = j ≫ y := by rw [← Category.assoc,sq.fac_left,H.h₁]
  have path : RightHomotopyRel x (sq.lift ≫ P.p₁) :=
    ⟨P,⟨⟨sq.lift,sq.fac_right,rfl⟩⟩⟩
  refine ⟨Q.map (h.desc _ _ eq) ≫ s.hom,?_,?_⟩
  · rw [← Category.assoc,← Q.map_comp,h.inl_desc,← (RightHomotopyRel.iff_map_eq Q B T.obj).mp path,
      hx,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  · rw [← Category.assoc,← Q.map_comp,h.inr_desc,hy,Category.assoc,Iso.inv_hom_id,Category.comp_id]

variable [Preadditive E]

theorem cofiberOut (O : C) (ho : IsInitial O) (ht : IsTerminal O)
    {A B Z : C} {i : A ⟶ B} {q : B ⟶ Z} (h : SmashSpec.cofiber i q)
    (Y : E) : Function.Exact (fun f : Q.obj Z ⟶ Y => Q.map q ≫ f)
      (fun g : Q.obj B ⟶ Y => Q.map i ≫ g) := by
  obtain ⟨_,_,D,hD,j,r,h⟩ := h
  have : IsCofibrant D := (isCofibrant_iff_of_isInitial (𝟙 D) hD).mpr inferInstance
  have z := (localizedZero Q O ho ht).of_iso (Q.mapIso (hD.uniqueUpToIso ho))
  intro g
  change Q.map i ≫ g = 0 ↔ _
  constructor
  · intro hg
    obtain ⟨t,e,_⟩ := weakPushout Q h g 0 (by rw [hg,comp_zero])
    exact ⟨t,e⟩
  · rintro ⟨t,rfl⟩
    change Q.map i ≫ Q.map q ≫ t = 0
    rw [← Category.assoc,← Q.map_comp,h.w,Q.map_comp,z.eq_of_src (Q.map r) 0,
      comp_zero,zero_comp]
end

theorem moduleCofiberOut [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}]
    [MonoidalClosed Sp.{u}] (hw : weakEquivalences Sp.{u} = orthWeak)
    (A : Sp.{u}) [MonObj A] [ModelCategory (CategoryTheory.Mod Sp A)]
    (tr : ∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), WeakEquivalence p ↔ WeakEquivalence p.hom)
    [Preadditive (W A).Localization] {X Y Z : CategoryTheory.Mod Sp A}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : SmashSpec.cofiber f g) (T : (W A).Localization) :
    Function.Exact (fun a : (W A).Q.obj Z ⟶ T => (W A).Q.map g ≫ a)
      (fun b : (W A).Q.obj Y ⟶ T => (W A).Q.map f ≫ b) := by
  have := FreeComparison.moduleLocalization hw A tr
  exact cofiberOut _ _ (moduleInitial A) (moduleTerminal A) h T

open LevelModel StableModel
open scoped unitInterval
section
variable [ModelCategory Sp.{u}]

/-- Evaluation at the initial endpoint lifts against every spectral cofibration. -/
lemma startTrivial (hc : cofibrations Sp.{u} = cof orth) (X : Sp.{u})
    (P : Power orth X I) : (trivialFibrations Sp) (P.ev 0) := by
  rw [← cofibrations_rlp, hc]
  intro A B i hi
  constructor
  intro a b sq
  let H := mapping orthConcrete
  obtain ⟨G⟩ := orthGenerators.{u}
  have hs := preSerre orthConcrete orthPowers orthFree H terminalIsTerminal
    (terminalLevel (U := restriction) G terminalIsTerminal (terminal.from X)) hi
  have ha := evalFamily orthConcrete P a
  obtain ⟨l,hl,hr⟩ := hs 0 (ContinuousMap.const _ b)
    ⟨fun z => a ≫ P.ev z.2,((familyContinuous H _).mpr ha).comp continuous_snd⟩
    (ContinuousMap.ext fun _ => sq.w.symm)
  let z : Disk 0 := fun _ => 0
  obtain ⟨k,hk⟩ := (family_iff orthConcrete P (fun t => l (z,t))).mp
    ((familyContinuous H _).mp (l.continuous.comp (continuous_const.prodMk continuous_id)))
  exact ⟨⟨k,powerUnique orthConcrete P (fun t => by
    rw [Category.assoc,hk]; exact DFunLike.congr_fun hr (z,t)),
    (hk 0).trans (DFunLike.congr_fun hl z)⟩⟩
end

section
variable [MonoidalCategory Sp.{u}] (d : ∀ X Y : Sp.{u}, Day X Y (X ⊗ Y))
  (hd : ∀ {X Y Z T : Sp.{u}} (f : X ⟶ Y) (g : Z ⟶ T),
      PushoutProductSpec.induced (d X Z) (d Y T) f g (f ⊗ₘ g))
  {A : Sp.{u}} [MonObj A]

/- A path of maps induces a path after tensoring. Construct the adjoint
pairing directly, so continuity uses the compactly generated product. -/
include hd in
lemma tensorFamily (A : Sp.{u}) {X Y : Sp.{u}} (f : I → (X ⟶ Y)) (h : family orth f) :
    family orth (fun t => A ◁ f t) := by
  let P := orthPowers (A ⊗ Y) I
  let q := Convolution.pairing (d A Y)
  have hc (a b : ℕ) : Continuous (fun z : Spaces.product (A.val.level a) (X.val.level b) × I =>
      q.pair a b z.1.1 ((f z.2).level b z.1.2)) := by
    let := prodCG (A.val.level a) (X.val.level b)
    let := compactLeft I (Spaces.product (A.val.level a) (X.val.level b))
    have k := (rawPair (A.val.level a) (X.val.level b)).comp
      (continuous_snd (X := I))
    exact ((q.cont a b).comp (mkPair k.fst ((h b).comp
      (k.snd.prodMk continuous_fst)))).comp continuous_swap
  letI (a b : ℕ) : UCompactlyGeneratedSpace.{u} (Spaces.product (A.val.level a) (X.val.level b)) := prodCG _ _
  let r : Pairing A X P.obj := {
    pair a b x y := (curryK (A := (A ⊗ Y).val.level (a+b))
      (T := Spaces.product (A.val.level a) (X.val.level b))
      (fun z t => q.pair a b z.1 ((f t).level b z.2)) (hc a b) (x,y))
    cont a b := by
      let := prodCG (A.val.level a) (X.val.level b)
      exact (curryK (A := (A ⊗ Y).val.level (a+b))
        (T := Spaces.product (A.val.level a) (X.val.level b))
        (fun z t => q.pair a b z.1 ((f t).level b z.2)) (hc a b)).continuous
    left a b y := ContinuousMap.ext fun t => q.left a b _
    right a b x := ContinuousMap.ext fun t => by
      change q.pair a b x ((f t).level b (X.val.level b).point) = _
      rw [((f t).level b).point_eq]; exact q.right a b x
    nat := by
      intro a b c e i j x y
      apply ContinuousMap.ext
      intro t
      change q.pair c e (A.val.act i x) ((f t).level e (X.val.act j y)) = _
      rw [(f t).natural]; exact q.nat i j x _ }
  apply (family_iff orthConcrete P _).mpr
  refine ⟨Convolution.liftPair (d A X) r,fun t => ?_⟩
  rw [← id_tensorHom]
  apply Convolution.extP (d A X)
  intro a b x y
  change (P.ev t).level _ ((Convolution.liftPair (d A X) r).level _ _) = _
  rw [Convolution.liftP,hd]
  rfl
end
section
variable {C : Type v} [Category.{w} C] [MonoidalCategory C]
    {A : C} [MonObj A]

def action (N : CategoryTheory.Mod C A) : A ⊗ N.X ⟶ N.X := γ[A,N.X]

@[reassoc]
lemma linear {N L : CategoryTheory.Mod C A} (f : N ⟶ L) :
    action N ≫ f.hom = A ◁ f.hom ≫ action L :=
  IsModHom.smul_hom (A := A) (f := f.hom)

lemma unitLaw (N : CategoryTheory.Mod C A) : η[A] ▷ N.X ≫ action N = (λ_ N.X).hom :=
  ModObj.one_smul (M := A) N.X

lemma mulLaw (N : CategoryTheory.Mod C A) :
    μ[A] ▷ N.X ≫ action N = (α_ A A N.X).hom ≫ A ◁ action N ≫ action N :=
  ModObj.mul_smul (M := A) N.X
end
variable [MonoidalCategory Sp.{u}] (d : ∀ X Y : Sp.{u}, Day X Y (X ⊗ Y))
  (hd : ∀ {X Y Z T : Sp.{u}} (f : X ⟶ Y) (g : Z ⟶ T),
      PushoutProductSpec.induced (d X Z) (d Y T) f g (f ⊗ₘ g))
  {A : Sp.{u}} [MonObj A]

include hd in
lemma modulePower (X : CategoryTheory.Mod Sp A) (P : Power orth X.X I) :
    ∃ m : A ⊗ P.obj ⟶ P.obj, (∀ t, m ≫ P.ev t = A ◁ P.ev t ≫ action X) ∧
      η[A] ▷ P.obj ≫ m = (λ_ P.obj).hom ∧
      μ[A] ▷ P.obj ≫ m = (α_ A A P.obj).hom ≫ A ◁ m ≫ m := by
  have h : family orth P.ev := (family_iff orthConcrete P _).mpr
    ⟨𝟙 _,fun t => Category.id_comp _⟩
  have hh : family orth (fun t => A ◁ P.ev t ≫ action X) := fun n =>
    ((action X).level n).hom.continuous.comp (tensorFamily d hd A _ h n)
  obtain ⟨m,hm⟩ := (family_iff orthConcrete P _).mp hh
  refine ⟨m,hm,powerUnique orthConcrete P ?_,powerUnique orthConcrete P ?_⟩
  · intro t
    rw [Category.assoc,hm,← whisker_exchange_assoc,unitLaw,leftUnitor_naturality]
  · intro t
    rw [Category.assoc,hm,← whisker_exchange_assoc,mulLaw,associator_naturality_right_assoc,
      Category.assoc,Category.assoc,hm,← whiskerLeft_comp_assoc A m,hm,whiskerLeft_comp_assoc]

variable [ModelCategory Sp.{u}] [ModelCategory (CategoryTheory.Mod Sp A)]
  (hc : cofibrations Sp.{u} = cof orth)
  (hf : ∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), Fibration p ↔ Fibration p.hom)
  (hw : ∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), WeakEquivalence p ↔ WeakEquivalence p.hom)

include hd hc hf hw in
theorem moduleHEP {X Y Z : CategoryTheory.Mod Sp A} (i : X ⟶ Y) [Cofibration i]
    (a : I → (X ⟶ Z)) (ha : family orth (fun t => (a t).hom))
    (b : Y ⟶ Z) (e : i ≫ b = a 0) :
    ∃ l : I → (Y ⟶ Z), family orth (fun t => (l t).hom) ∧ l 0 = b ∧ ∀ t, i ≫ l t = a t := by
  let P := orthPowers Z.X I
  obtain ⟨m,hm,hu,hmul⟩ := modulePower d hd Z P
  let N : CategoryTheory.Mod Sp A := { X := P.obj, mod := { smul := m, one_smul := hu, mul_smul := hmul } }
  let p : I → (N ⟶ Z) := fun t => Mod.Hom.mk' (P.ev t) (hm t)
  obtain ⟨f,h⟩ := (family_iff orthConcrete P _).mp ha
  have lin : action X ≫ f = A ◁ f ≫ m := by
    apply powerUnique orthConcrete P
    intro t
    rw [Category.assoc,h,linear,Category.assoc,hm,← whiskerLeft_comp_assoc,h]
  let g : X ⟶ N := Mod.Hom.mk' f lin
  have hg (t) : g ≫ p t = a t := Mod.Hom.ext (h t)
  obtain ⟨h₁,h₂⟩ := (mem_trivialFibrations_iff _).mp (startTrivial hc Z.X P)
  have : Fibration (p 0) := (hf _).mpr h₁
  have : WeakEquivalence (p 0) := (hw _).mpr h₂
  have sq : CommSq g i (p 0) b := ⟨(hg 0).trans e.symm⟩
  exact ⟨fun t => sq.lift ≫ p t,evalFamily orthConcrete P sq.lift.hom,sq.fac_right,
    fun t => by rw [← Category.assoc,sq.fac_left,hg]⟩

open JointGeometry.SpaceCofibers.Specs
section Cones
variable {X Y Z : Sp.{u}} (i : X ⟶ Y)

lemma coneDesc (f : Y ⟶ Z) (a : I → (X ⟶ Z)) (ha : family orth a)
    (h : a 0 = i ≫ f) (e : ∀ n x, (a 1).level n x = (Z.val.level n).point) :
    ∃ k : (orthData i).obj ⟶ Z, (orthData i).inc ≫ k = f ∧
      ∀ t, (orthData i).path t ≫ k = a t := by
  let l (n : ℕ) : BasedMap (mappingCone (i.level n)) (Z.val.level n) :=
    ⟨⟨Quot.lift (Sum.elim (f.level n) (fun z : I × X.val.level n => (a z.1).level n z.2)) (by
        intro u v r
        cases r with
        | bottom x => change (a 0).level n x = _; rw [h]; rfl
        | top x => exact (e n x).trans (f.level n).point_eq.symm
        | base t => exact ((a t).level n).point_eq.trans (f.level n).point_eq.symm),
      continuous_quot_lift _ (continuous_sum_dom.mpr
        ⟨(f.level n).hom.continuous,(ha n).comp continuous_swap⟩)⟩,(f.level n).point_eq⟩
  refine ⟨(⟨l,?_⟩ : Map (orthCofiber i) Z),rfl,fun _ => rfl⟩
  intro m n j x
  refine Quot.inductionOn x ?_
  rintro (y|⟨t,z⟩)
  · exact f.natural j y
  · exact (a t).natural j z

lemma coneExt {a b : (orthData i).obj ⟶ Z}
    (h : (orthData i).inc ≫ a = (orthData i).inc ≫ b)
    (p : ∀ t, (orthData i).path t ≫ a = (orthData i).path t ≫ b) : a = b := by
  apply orthConcrete.ext
  intro n x
  refine Quot.inductionOn x ?_
  rintro (y|⟨t,z⟩)
  · exact congrArg (fun f : Y ⟶ Z => f.level n y) h
  · exact congrArg (fun f : X ⟶ Z => f.level n z) (p t)

variable [SymmetricCategory Sp.{u}]
open BraidedCategory
abbrev dual (A Z : Sp.{u}) := Convolution.obj (Convolution.internal A Z)

def curry (A : Sp.{u}) : (A ⊗ X ⟶ Z) ≃ (X ⟶ dual A Z) :=
  ((Iso.homCongr (β_ A X) (Iso.refl Z)).trans
    (Convolution.dayEquiv (d X A))).trans (Convolution.endEquiv (Convolution.internal A Z)).symm

lemma curryValue (A : Sp.{u}) (f : A ⊗ X ⟶ Z) (a b : ℕ) (x : X.val.level a) (y : A.val.level b) :
    (show SectionMap a A Z from (curry d A f).level a x).app b y =
    ((β_ A X).inv ≫ f : X ⊗ A ⟶ Z).level _ ((d X A).p a b x y) := rfl

include hd in
lemma curryNat (A : Sp.{u}) (f : A ⊗ Y ⟶ Z) :
    curry d A (A ◁ i ≫ f) = i ≫ curry d A f := by
  apply orthConcrete.ext
  intro a x
  apply Convolution.sectionExt
  intro b y
  change (show SectionMap a A Z from (curry d A _).level a x).app b y =
    (show SectionMap a A Z from (curry d A f).level a (i.level a x)).app b y
  rw [curryValue,curryValue,← Category.assoc,← braiding_inv_naturality_left]
  rw [Category.assoc,← tensorHom_id]
  change ((β_ A Y).inv ≫ f : Y ⊗ A ⟶ Z).level _
    ((show Map _ _ from i ⊗ₘ 𝟙 A).level _ _) = _
  rw [hd]
  rfl

open private continuous_to_kification from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
lemma curryFamily (A : Sp.{u}) (f : I → (A ⊗ X ⟶ Z)) (h : family orth f) :
    family orth (fun t => curry d A (f t)) := by
  intro a
  let := (X.property.convenient a).1
  let := compactLeft I (X.val.level a)
  let e := Homeomorph.prodComm I (X.val.level a)
  letI : UCompactlyGeneratedSpace.{u} (X.val.level a × I) :=
    uCompactlyGeneratedSpace_of_coinduced e.continuous e.isQuotientMap.eq_coinduced
  change Continuous (Y := endLevel A Z a) (fun z : X.val.level a × I =>
    (show SectionMap a A Z from (curry d A (f z.2)).level a z.1))
  apply (Convolution.intoEnd _).mpr
  intro b
  apply continuous_from_compactlyGenerated
  intro K g
  have c := (Convolution.pairing (d X A)).cont a b
  exact (h _).comp ((((β_ A X).inv.level _).hom.continuous.comp
    (c.comp (continuous_to_kification (K := K) ⟨_,g.continuous.fst.fst.prodMk g.continuous.snd⟩))).prodMk g.continuous.fst.snd)

include hd in
lemma tensorConeExt (A : Sp.{u}) {a b : A ⊗ (orthData i).obj ⟶ Z}
    (h : A ◁ (orthData i).inc ≫ a = A ◁ (orthData i).inc ≫ b)
    (p : ∀ t, A ◁ (orthData i).path t ≫ a = A ◁ (orthData i).path t ≫ b) : a = b := by
  apply (curry d A).injective
  apply coneExt i
  · rw [← curryNat d hd,← curryNat d hd,h]
  · intro t
    rw [← curryNat d hd,← curryNat d hd,p]
end Cones
section ModuleCone
variable [SymmetricCategory Sp.{u}]
variable {X Y : CategoryTheory.Mod Sp A} (i : X ⟶ Y)
include hd

lemma coneActionExists :
    ∃ m : A ⊗ (orthData i.hom).obj ⟶ (orthData i.hom).obj,
      A ◁ (orthData i.hom).inc ≫ m = action Y ≫ (orthData i.hom).inc ∧
      ∀ t, A ◁ (orthData i.hom).path t ≫ m = action X ≫ (orthData i.hom).path t := by
  let C := orthData i.hom
  let b := action Y ≫ C.inc
  let a := fun t => action X ≫ C.path t
  have ha : family orth a := fun n => (C.cont n).comp
    ((((action X).level n).hom.continuous.comp continuous_fst).prodMk continuous_snd)
  have h : curry d A (a 0) = i.hom ≫ curry d A b := by
    unfold a b
    rw [C.start,← Category.assoc,linear,Category.assoc,curryNat d hd]
  have he (n) (x) : (curry d A (a 1)).level n x = ((dual A C.obj).val.level n).point := by
    apply Convolution.sectionExt
    intro k y
    rw [curryValue]
    exact C.finish _ _
  obtain ⟨k,hk,ht⟩ := coneDesc i.hom _ _ (curryFamily d A a ha) h he
  refine ⟨(curry d A).symm k,(curry d A).injective ?_,fun t => (curry d A).injective ?_⟩
  · rw [curryNat d hd,Equiv.apply_symm_apply,hk]
  · rw [curryNat d hd,Equiv.apply_symm_apply,ht]

structure ConeAction where
  mod : ModObj A (orthData i.hom).obj
  inc : A ◁ (orthData i.hom).inc ≫ mod.smul = action Y ≫ (orthData i.hom).inc
  path : ∀ t, A ◁ (orthData i.hom).path t ≫ mod.smul = action X ≫ (orthData i.hom).path t

lemma coneAction : Nonempty (ConeAction i) := by
  let C := orthData i.hom
  obtain ⟨m,hb,ha⟩ := coneActionExists d hd i
  have eu {U : CategoryTheory.Mod Sp A} (f : U.X ⟶ C.obj)
      (e : A ◁ f ≫ m = action U ≫ f) :
      (𝟙_ Sp) ◁ f ≫ η[A] ▷ C.obj ≫ m = (𝟙_ Sp) ◁ f ≫ (λ_ C.obj).hom := by
    rw [whisker_exchange_assoc,e,← Category.assoc,unitLaw,leftUnitor_naturality]
  have em {U : CategoryTheory.Mod Sp A} (f : U.X ⟶ C.obj)
      (e : A ◁ f ≫ m = action U ≫ f) :
      (A ⊗ A) ◁ f ≫ μ[A] ▷ C.obj ≫ m =
      (A ⊗ A) ◁ f ≫ (α_ A A C.obj).hom ≫ A ◁ m ≫ m := by
    rw [whisker_exchange_assoc,e,← Category.assoc,mulLaw,associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc,e,whiskerLeft_comp_assoc,e,Category.assoc,Category.assoc]
  let N : CategoryTheory.Mod Sp A := {
    X := C.obj
    mod := {
      smul := m
      one_smul := tensorConeExt d hd i.hom _ (by exact eu (U := Y) _ hb)
        (fun t => by exact eu (U := X) _ (ha t))
      mul_smul := tensorConeExt d hd i.hom _ (by exact em (U := Y) _ hb)
        (fun t => by exact em (U := X) _ (ha t)) } }
  exact ⟨N.mod,hb,ha⟩

lemma moduleCone :
    ∃ (N : CategoryTheory.Mod Sp A) (b : Y ⟶ N) (a : I → (X ⟶ N))
        (s : N.X ≅ (orthData i.hom).obj),
      b.hom ≫ s.hom = (orthData i.hom).inc ∧
      ∀ t, (a t).hom ≫ s.hom = (orthData i.hom).path t := by
  let C := orthData i.hom
  obtain ⟨⟨m,hb,ha⟩⟩ := coneAction d hd i
  let N : CategoryTheory.Mod Sp A := { X := C.obj, mod := m }
  exact ⟨N,Mod.Hom.mk' C.inc hb.symm,fun t => Mod.Hom.mk' (C.path t) (ha t).symm,
    Iso.refl _,Category.comp_id _,fun _ => Category.comp_id _⟩
end ModuleCone

section
variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [MonoidalClosed C]
  [HasPushouts C] {R : C} [MonObj R]
  {X Y Z T : CategoryTheory.Mod C R} {i : X ⟶ Y} {j : X ⟶ Z} {l : Y ⟶ T} {r : Z ⟶ T}

theorem forgetPushout (h : IsPushout i j l r) : IsPushout i.hom j.hom l.hom r.hom := by
  let P := pushout i.hom j.hom
  let a : Y.X ⟶ P := pushout.inl _ _
  let b : Z.X ⟶ P := pushout.inr _ _
  have s : IsPushout i.hom j.hom a b := IsPushout.of_hasPushout _ _
  have p (D : C) : IsPushout (D ◁ i.hom) (D ◁ j.hom) (D ◁ a) (D ◁ b) :=
    s.map (tensorLeft D)
  have e : R ◁ i.hom ≫ action Y ≫ a = R ◁ j.hom ≫ action Z ≫ b := by
    rw [← linear_assoc,← linear_assoc,s.w]
  let m := (p R).desc _ _ e
  have ha : R ◁ a ≫ m = action Y ≫ a := (p R).inl_desc _ _ _
  have hb : R ◁ b ≫ m = action Z ≫ b := (p R).inr_desc _ _ _
  have eu {U : CategoryTheory.Mod C R} (f : U.X ⟶ P)
      (w : R ◁ f ≫ m = action U ≫ f) :
      (𝟙_ C) ◁ f ≫ η[R] ▷ P ≫ m = (𝟙_ C) ◁ f ≫ (λ_ P).hom := by
    rw [whisker_exchange_assoc,w,← Category.assoc,unitLaw,leftUnitor_naturality]
  have em {U : CategoryTheory.Mod C R} (f : U.X ⟶ P)
      (w : R ◁ f ≫ m = action U ≫ f) :
      (R ⊗ R) ◁ f ≫ μ[R] ▷ P ≫ m =
      (R ⊗ R) ◁ f ≫ (α_ R R P).hom ≫ R ◁ m ≫ m := by
    rw [whisker_exchange_assoc,w,← Category.assoc,mulLaw,associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc,w,whiskerLeft_comp_assoc,w,Category.assoc,Category.assoc]
  let N : CategoryTheory.Mod C R := {
    X := P
    mod := {
      smul := m
      one_smul := (p _).hom_ext (eu (U := Y) a ha) (eu (U := Z) b hb)
      mul_smul := (p _).hom_ext (em (U := Y) a ha) (em (U := Z) b hb) } }
  let u : Y ⟶ N := Mod.Hom.mk' a ha.symm
  let v : Z ⟶ N := Mod.Hom.mk' b hb.symm
  have w : i ≫ u = j ≫ v := Mod.Hom.ext s.w
  let k := h.desc _ _ w
  have ku : l ≫ k = u := h.inl_desc _ _ _
  have kv : r ≫ k = v := h.inr_desc _ _ _
  have kl : l.hom ≫ k.hom = a := congrArg (fun f => f.hom) ku
  have kr : r.hom ≫ k.hom = b := congrArg (fun f => f.hom) kv
  have g : i.hom ≫ l.hom = j.hom ≫ r.hom := congrArg (fun f => f.hom) h.w
  let t := s.desc _ _ g
  have ta : a ≫ t = l.hom := s.inl_desc _ _ _
  have tb : b ≫ t = r.hom := s.inr_desc _ _ _
  have lin : m ≫ t = R ◁ t ≫ action T := by
    apply (p R).hom_ext
    · rw [← Category.assoc,ha,Category.assoc,ta,← whiskerLeft_comp_assoc,ta,linear]
    · rw [← Category.assoc,hb,Category.assoc,tb,← whiskerLeft_comp_assoc,tb,linear]
  let y : N ⟶ T := Mod.Hom.mk' t lin
  have kt : k ≫ y = 𝟙 _ := by
    apply h.hom_ext
    · rw [← Category.assoc,ku,Category.comp_id]; exact Mod.Hom.ext ta
    · rw [← Category.assoc,kv,Category.comp_id]; exact Mod.Hom.ext tb
  have tk : t ≫ k.hom = 𝟙 P := by
    apply s.hom_ext
    · rw [← Category.assoc,ta,kl,Category.comp_id]
    · rw [← Category.assoc,tb,kr,Category.comp_id]
  exact IsPushout.of_iso_pushout ⟨g⟩
    ⟨k.hom,t,congrArg (fun f => f.hom) kt,tk⟩ kl kr
end

variable [SymmetricCategory Sp.{u}]
include hd hc hf hw in
theorem liftConeTrack {X Y : CategoryTheory.Mod Sp A} (i : X ⟶ Y) [Cofibration i] :
    ∃ a : I → (Y.X ⟶ (orthData i.hom).obj), family orth a ∧
      a 0 = (orthData i.hom).inc ∧ ∀ t, i.hom ≫ a t = (orthData i.hom).path t := by
  obtain ⟨N,b,a,s,hb,ha⟩ := moduleCone d hd i
  let C := orthData i.hom
  have ht : family orth (fun t => (a t).hom) := by
    have h (t) : (a t).hom = C.path t ≫ s.inv := by
      unfold C; rw [← ha,Category.assoc,Iso.hom_inv_id,Category.comp_id]
    simp only [h]
    exact fun n => (s.inv.level n).hom.continuous.comp (C.cont n)
  have e : i ≫ b = a 0 := by
    apply Mod.Hom.ext
    apply (cancel_mono s.hom).mp
    change (i.hom ≫ b.hom) ≫ _ = _
    rw [Category.assoc,hb,ha,C.start]
  obtain ⟨l,hl,h₀,hh⟩ := moduleHEP d hd hc hf hw i a ht b e
  refine ⟨fun t => (l t).hom ≫ s.hom,fun n => (s.hom.level n).hom.continuous.comp (hl n),
    by dsimp only; rw [h₀,hb],fun t => ?_⟩
  rw [← Category.assoc]
  change (i ≫ l t).hom ≫ s.hom = _
  rw [hh,ha]

lemma coneInitial {O Z : Sp.{u}} (ho : IsInitial O) (j : O ⟶ Z) :
    IsIso (orthData j).inc := by
  have hz (n) (x) : j.level n x = (Z.val.level n).point := by
    obtain ⟨k,hk⟩ := orthConcrete.zero O Z
    rw [ho.hom_ext j k]
    exact hk n x
  obtain ⟨k,hk,ht⟩ := coneDesc j (𝟙 Z) (fun _ => j)
    (fun n => (j.level n).hom.continuous.comp continuous_fst) (Category.comp_id _).symm hz
  refine ⟨⟨k,hk,coneExt j ?_ (fun _ => ho.hom_ext _ _)⟩⟩
  rw [← Category.assoc,hk,Category.id_comp,Category.comp_id]

variable [MonoidalClosed Sp.{u}]
include hd hc hf hw in
theorem quotientComparison {X Y Z : CategoryTheory.Mod Sp A} (i : X ⟶ Y) (q : Y ⟶ Z)
    (h : SmashSpec.cofiber i q) :
    ∃ k : (orthData i.hom).obj ⟶ Z.X, (orthData i.hom).inc ≫ k = q.hom ∧
      IsIso (ModuleStabilitySpec.underlying.map k) ∧ orthWeak k ∧
      ∃ l : X ⟶ Z, ∀ t, (orthData i.hom).path t ≫ k = l.hom := by
  obtain ⟨_,_,O,ho,f,j,h⟩ := h
  have sq := forgetPushout h
  let C := orthSquare sq.w
  obtain ⟨a,ha,h₀,hh⟩ := liftConeTrack d hd hc hf hw i
  have w : convenientStableEquivalence (restriction.map C.map) :=
    JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence _
      (coneWeak orthConcrete orthPowers sq C a ha h₀ hh)
  have hO : IsInitial O.X :=
    initialIsInitial.ofIso ((U A).mapIso ((moduleInitial A).uniqueUpToIso ho))
  have hj : IsIso C.t.inc := coneInitial hO j.hom
  have hm : IsIso (ModuleStabilitySpec.underlying.map C.map) :=
    convenientStableEquivalence.Q_inverts _ w
  refine ⟨C.map ≫ inv C.t.inc,?_,?_,?_,?_⟩
  · change C.s.inc ≫ C.map ≫ _ = _
    rw [← Category.assoc,C.inc,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  · rw [Functor.map_comp]
    infer_instance
  · intro n
    let P := restriction ⋙ Sequential.stableGroupFunctor n
    have : IsIso (P.map C.map) := w n
    change IsIso (P.map (C.map ≫ inv C.t.inc))
    rw [Functor.map_comp]; infer_instance
  · refine ⟨f ≫ j,fun t => ?_⟩
    change C.s.path t ≫ C.map ≫ _ = f.hom ≫ j.hom
    rw [← Category.assoc,C.path,Category.assoc,hO.hom_ext (C.t.path t ≫ inv C.t.inc) j.hom]

open StableConesSpec
def coneIso {X Y : Sp.{u}} (f : X ⟶ Y) :
    restrict (orthData f).obj ≅ convenientMappingCofiber (restriction.map f) := by
  let g := restriction.map f
  let a : (restrict (orthData f).obj).obj ≅ mappingCofiber g.hom := {
    hom := ⟨fun _ => BasedMap.id _,by
      intro n t x; refine Quot.inductionOn x ?_; rintro (_|⟨_,_⟩) <;> rfl⟩
    inv := ⟨fun _ => BasedMap.id _,by
      intro n t x; refine Quot.inductionOn x ?_; rintro (_|⟨_,_⟩) <;> rfl⟩
    hom_inv_id := rfl
    inv_hom_id := rfl }
  have := StableCones.reflectionIso g
  let b := a ≪≫ asIso (reflection g)
  exact ⟨⟨b.hom⟩,⟨b.inv⟩,ObjectProperty.hom_ext _ b.hom_inv_id,
    ObjectProperty.hom_ext _ b.inv_hom_id⟩

lemma coneIso_inc {X Y : Sp.{u}} (f : X ⟶ Y) :
    restriction.map (orthData f).inc ≫ (coneIso f).hom =
      convenientCofiberInclusion (restriction.map f) := rfl

include hd hc hf hw in
theorem underlyingComparison {X Y Z : CategoryTheory.Mod Sp A} (i : X ⟶ Y) (q : Y ⟶ Z)
    (h : SmashSpec.cofiber i q) :
    ∃ c : L.obj (restrict Z.X) ≅ L.obj (convenientMappingCofiber (restriction.map i.hom)),
      L.map (restriction.map q.hom) ≫ c.hom =
        L.map (convenientCofiberInclusion (restriction.map i.hom)) := by
  obtain ⟨k,hk,hiso,_⟩ := quotientComparison d hd hc hf hw i q h
  have : IsIso (L.map (restriction.map k)) := hiso
  refine ⟨(asIso (L.map (restriction.map k))).symm ≪≫ L.mapIso (coneIso i.hom),?_⟩
  change L.map _ ≫ inv _ ≫ L.map (coneIso i.hom).hom = _
  rw [← hk,Functor.map_comp,Functor.map_comp,Category.assoc,IsIso.hom_inv_id_assoc,
    ← L.map_comp,coneIso_inc]

include hd hc hf hw in
theorem forgottenConePair [Preadditive H.{u}] (V : (W A).Localization ⥤ H.{u})
    (v : (W A).Q ⋙ V ≅ U A ⋙ ModuleStabilitySpec.underlying)
    {X Y Z : CategoryTheory.Mod Sp A} (i : X ⟶ Y) (q : Y ⟶ Z) (h : SmashSpec.cofiber i q) :
    conePair (V.map ((W A).Q.map i)) (V.map ((W A).Q.map q)) := by
  obtain ⟨c,e⟩ := underlyingComparison d hd hc hf hw i q h
  refine ⟨restrict X.X,restrict Y.X,restriction.map i.hom,v.app X,v.app Y,
    (v.app Z) ≪≫ c,v.hom.naturality i,?_⟩
  have w : V.map ((W A).Q.map q) ≫ v.hom.app Z =
      v.hom.app Y ≫ L.map (restriction.map q.hom) := v.hom.naturality q
  change _ ≫ v.hom.app Z ≫ c.hom = _
  rw [← Category.assoc,w,Category.assoc,e]
  rfl

section ConeMaps
variable {X Y Z N : CategoryTheory.Mod Sp A} {i : X ⟶ Y}
  {b : Y ⟶ N} {a : I → (X ⟶ N)} (s : N.X ≅ (orthData i.hom).obj)
  (hb : b.hom ≫ s.hom = (orthData i.hom).inc)
  (ha : ∀ t, (a t).hom ≫ s.hom = (orthData i.hom).path t)
include hd hb ha

lemma linearOfCone (k : (orthData i.hom).obj ⟶ Z.X)
    (f : Y ⟶ Z) (l : I → (X ⟶ Z))
    (e : (orthData i.hom).inc ≫ k = f.hom)
    (r : ∀ t, (orthData i.hom).path t ≫ k = (l t).hom) :
    ∃ u : N ⟶ Z, u.hom = s.hom ≫ k := by
  have aux {T : CategoryTheory.Mod Sp A} (x : T ⟶ N) (y : T ⟶ Z)
      (w : x.hom ≫ s.hom ≫ k = y.hom) :
      A ◁ x.hom ≫ action N ≫ s.hom ≫ k =
        A ◁ x.hom ≫ A ◁ (s.hom ≫ k) ≫ action Z := by
    rw [← linear_assoc,w,← whiskerLeft_comp_assoc,w,linear]
  refine ⟨Mod.Hom.mk' (s.hom ≫ k) ?_,rfl⟩
  change action N ≫ _ = A ◁ _ ≫ action Z
  apply (cancel_epi (A ◁ s.inv)).mp
  apply tensorConeExt d hd i.hom
  · rw [← hb,← whiskerLeft_comp_assoc,← whiskerLeft_comp_assoc,
      Category.assoc,Iso.hom_inv_id,Category.comp_id]
    exact aux b f (by rw [← Category.assoc,hb,e])
  · intro t
    rw [← ha,← whiskerLeft_comp_assoc,← whiskerLeft_comp_assoc,
      Category.assoc,Iso.hom_inv_id,Category.comp_id]
    exact aux (a t) (l t) (by rw [← Category.assoc,ha,r])
end ConeMaps

include hd hc hf hw in
theorem moduleQuotient {X Y Z N : CategoryTheory.Mod Sp A} (i : X ⟶ Y) (q : Y ⟶ Z)
    (h : SmashSpec.cofiber i q)
    {b : Y ⟶ N} {a : I → (X ⟶ N)} (s : N.X ≅ (orthData i.hom).obj)
    (hb : b.hom ≫ s.hom = (orthData i.hom).inc)
    (ha : ∀ t, (a t).hom ≫ s.hom = (orthData i.hom).path t) :
    ∃ u : N ⟶ Z, b ≫ u = q ∧ (W A) u := by
  obtain ⟨k,hk,_,wk,l,hl⟩ := quotientComparison d hd hc hf hw i q h
  obtain ⟨u,hu⟩ := linearOfCone d hd s hb ha k q (fun _ => l) hk hl
  refine ⟨u,Mod.Hom.ext ?_,?_⟩
  · change b.hom ≫ u.hom = _
    rw [hu,← Category.assoc,hb,hk]
  · change orthWeak u.hom
    rw [hu]
    intro n
    let P := restriction ⋙ Sequential.stableGroupFunctor n
    have : IsIso (P.map k) := wk n
    change IsIso (P.map (s.hom ≫ k))
    rw [Functor.map_comp]; infer_instance

section Boundary
open JointGeometry.StableExcision.Specs
variable {X Y O : Sp.{u}} (i : X ⟶ Y)
def boundary : restrict (orthData i).obj ⟶ convenientSuspension (restrict X) :=
  (coneIso i).hom ≫ convenientBoundary (restriction.map i)

lemma boundaryValue (n : ℕ) (x : mappingCone (i.level n)) :
    (boundary i).hom.level n x = coneBoundary (i.level n) x := by
  let g := restriction.map i
  have w : reflection g ≫ (convenientBoundary g).hom = cofiberBoundary g.hom :=
    spectrumReflectionDesc_fac _ (F := convenientSuspension (restrict X)) _
  exact congrArg (fun f => f.level n x) w

lemma pointInitial (ho : IsInitial O) (n) (x : O.val.level n) : x = (O.val.level n).point := by
  obtain ⟨k,hk⟩ := orthConcrete.zero O O
  exact (congrArg (fun f : O ⟶ O => f.level n x) (ho.hom_ext (𝟙 O) k)).trans (hk n x)

def suspensionInv (ho : IsInitial O) (j : X ⟶ O) :
    convenientSuspension (restrict X) ⟶ restrict (orthData j).obj :=
  ⟨{
    level := fun n => suspDesc (Y := mappingCone (j.level n)) (X := X.val.level n)
      (coneCylinder (j.level n)) (by
        rintro ⟨t,x⟩ (ht|ht|hx)
        · change t = 0 at ht; subst t
          exact (coneCylinder_zero _ _).trans (congrArg (coneInclusion (j.level n))
            (pointInitial ho n _))
        · change t = 1 at ht; subst t; exact coneCylinder_one _ _
        · change x = _ at hx; subst x; exact coneCylinder_point _ _)
    commute := by
      intro n t x
      refine Quot.inductionOn x ?_
      rintro ⟨s,y⟩; rfl }⟩

def suspensionIso (ho : IsInitial O) (j : X ⟶ O) :
    restrict (orthData j).obj ≅ convenientSuspension (restrict X) where
  hom := boundary j
  inv := suspensionInv ho j
  hom_inv_id := by
    apply ObjectProperty.hom_ext _
    apply SpectrumMap.ext
    intro n x
    change (suspensionInv ho j).hom.level n ((boundary j).hom.level n x) = x
    rw [boundaryValue]
    refine Quot.inductionOn x ?_
    rintro (y|⟨s,z⟩)
    · exact ((suspensionInv ho j).hom.level n).point_eq.trans
        (congrArg (coneInclusion (j.level n)) (pointInitial ho n y)).symm
    · rfl
  inv_hom_id := by
    apply ObjectProperty.hom_ext _
    apply SpectrumMap.ext
    intro n x
    refine Quot.inductionOn x ?_
    rintro ⟨s,z⟩
    exact boundaryValue j n (Quot.mk _ (Sum.inr (s,z)))
end Boundary

section Connecting
variable {X Y N D : CategoryTheory.Mod Sp A} (i : X ⟶ Y)
  {b : Y ⟶ N} {a : I → (X ⟶ N)} (s : N.X ≅ (orthData i.hom).obj)
  (hb : b.hom ≫ s.hom = (orthData i.hom).inc)
  (ha : ∀ t, (a t).hom ≫ s.hom = (orthData i.hom).path t)
  (j : X ⟶ zeroModule A)
  {c : zeroModule A ⟶ D} {l : I → (X ⟶ D)} (r : D.X ≅ (orthData j.hom).obj)
  (hc' : c.hom ≫ r.hom = (orthData j.hom).inc)
  (hl : ∀ t, (l t).hom ≫ r.hom = (orthData j.hom).path t)
include hd hb ha hc' hl in
lemma connecting :
    ∃ m : N ⟶ D, restriction.map m.hom ≫ restriction.map r.hom ≫ boundary j.hom =
      restriction.map s.hom ≫ boundary i.hom := by
  let z := (moduleTerminal A).from Y
  have e : i.hom ≫ z.hom = 𝟙 X.X ≫ j.hom := initialTerminal.hom_ext _ _
  let C := orthSquare e
  have e₁ : C.s.inc ≫ C.map ≫ r.inv = (z ≫ c).hom := by
    erw [← Category.assoc,C.inc,Category.assoc,← hc',Category.assoc,Iso.hom_inv_id,
      Category.comp_id]; rfl
  have e₂ (t) : C.s.path t ≫ C.map ≫ r.inv = (l t).hom := by
    erw [← Category.assoc,C.path,Category.id_comp,← hl,Category.assoc,Iso.hom_inv_id,
      Category.comp_id]
  obtain ⟨m,hm⟩ := linearOfCone d hd s hb ha _ (z ≫ c) l e₁ e₂
  refine ⟨m,?_⟩
  rw [hm,Functor.map_comp,Functor.map_comp,Category.assoc,Category.assoc,← restriction.map_comp_assoc r.inv r.hom,
    Iso.inv_hom_id,restriction.map_id,Category.id_comp]
  congr 1
  apply ObjectProperty.hom_ext _
  apply SpectrumMap.ext
  intro n x
  change (boundary j.hom).hom.level n (C.map.level n x) = (boundary i.hom).hom.level n x
  rw [boundaryValue,boundaryValue]
  refine Quot.inductionOn x ?_
  rintro (_|⟨_,_⟩) <;> rfl
end Connecting

section Suspension
abbrev toZero (X : CategoryTheory.Mod Sp A) := (moduleTerminal A).from X

structure Suspension (X : CategoryTheory.Mod Sp A) where
  obj : CategoryTheory.Mod Sp A
  base : zeroModule A ⟶ obj
  track : I → (X ⟶ obj)
  iso : obj.X ≅ (orthData (toZero X).hom).obj
  base_eq : base.hom ≫ iso.hom = (orthData (toZero X).hom).inc
  track_eq : ∀ t, (track t).hom ≫ iso.hom = (orthData (toZero X).hom).path t

variable {X Y : CategoryTheory.Mod Sp A}
namespace Suspension
variable (D : Suspension X) (E : Suspension Y)

def compare : restrict D.obj.X ≅ convenientSuspension (restrict X.X) :=
  restriction.mapIso D.iso ≪≫ suspensionIso initialIsInitial (toZero X).hom

lemma ext {T : CategoryTheory.Mod Sp A} {f g : D.obj ⟶ T}
    (h : ∀ t, D.track t ≫ f = D.track t ≫ g) : f = g := by
  apply Mod.Hom.ext
  apply (cancel_epi D.iso.inv).mp
  apply coneExt
  · exact initialIsInitial.hom_ext _ _
  · intro t
    rw [← D.track_eq,Category.assoc, Iso.hom_inv_id_assoc,Category.assoc, Iso.hom_inv_id_assoc]
    exact congrArg (fun k => k.hom) (h t)

include hd in
lemma mapExists (f : X ⟶ Y) :
    ∃ m : D.obj ⟶ E.obj, (∀ t, D.track t ≫ m = f ≫ E.track t) ∧
      restriction.map m.hom ≫ E.compare.hom =
        D.compare.hom ≫ convenientSuspendedMap (restriction.map f.hom) := by
  have e : (toZero X).hom ≫ 𝟙 (zeroModule A).X = f.hom ≫ (toZero Y).hom :=
    initialTerminal.hom_ext _ _
  let C := orthSquare e
  have e₁ : C.s.inc ≫ C.map ≫ E.iso.inv = E.base.hom := initialIsInitial.hom_ext _ _
  have e₂ (t) : C.s.path t ≫ C.map ≫ E.iso.inv = (f ≫ E.track t).hom := by
    erw [← Category.assoc,C.path,Category.assoc,← E.track_eq,Category.assoc,
      Iso.hom_inv_id,Category.comp_id]; rfl
  obtain ⟨m,hm⟩ := linearOfCone d hd D.iso D.base_eq D.track_eq _ E.base
    (fun t => f ≫ E.track t) e₁ e₂
  refine ⟨m,?_,?_⟩
  · intro t
    apply Mod.Hom.ext
    change (D.track t).hom ≫ m.hom = _
    rw [hm,← Category.assoc,D.track_eq]
    exact e₂ t
  · change _ ≫ restriction.map E.iso.hom ≫ boundary (toZero Y).hom =
      (restriction.map D.iso.hom ≫ boundary (toZero X).hom) ≫ _
    rw [hm,Functor.map_comp,Functor.map_comp,Category.assoc,Category.assoc,
      ← restriction.map_comp_assoc E.iso.inv E.iso.hom,Iso.inv_hom_id,
      restriction.map_id,Category.id_comp,Category.assoc]
    congr 1
    apply ObjectProperty.hom_ext _
    apply SpectrumMap.ext
    intro n x
    change (boundary (toZero Y).hom).hom.level n (C.map.level n x) =
      (convenientSuspendedMap (restriction.map f.hom)).hom.level n
        ((boundary (toZero X).hom).hom.level n x)
    rw [boundaryValue,boundaryValue]
    refine Quot.inductionOn x ?_
    rintro (y|⟨t,u⟩)
    · exact ((convenientSuspendedMap (restriction.map f.hom)).hom.level n).point_eq.symm
    · rfl
end Suspension

include hd in
theorem functorialSuspension (A : Sp.{u}) [MonObj A] [ModelCategory (CategoryTheory.Mod Sp A)] :
    ∃ (D : ∀ X : CategoryTheory.Mod Sp A, Suspension X)
      (M : ∀ {X Y : CategoryTheory.Mod Sp A}, (X ⟶ Y) → ((D X).obj ⟶ (D Y).obj)),
      (∀ X, M (𝟙 X) = 𝟙 _) ∧
      (∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), M (f ≫ g) = M f ≫ M g) ∧
      ∀ {X Y} (f : X ⟶ Y), (∀ t, (D X).track t ≫ M f = f ≫ (D Y).track t) ∧
        restriction.map (M f).hom ≫ (D Y).compare.hom =
          (D X).compare.hom ≫ convenientSuspendedMap (restriction.map f.hom) := by
  have aux (X : CategoryTheory.Mod Sp A) : Nonempty (Suspension X) := by
    obtain ⟨N,b,a,s,hb,ha⟩ := moduleCone d hd (toZero X)
    exact ⟨⟨N,b,a,s,hb,ha⟩⟩
  let D := fun X => (aux X).some
  let M := fun {X Y} (f : X ⟶ Y) => (Suspension.mapExists d hd (D X) (D Y) f).choose
  have h {X Y} (f : X ⟶ Y) := (Suspension.mapExists d hd (D X) (D Y) f).choose_spec
  have t {X Y} (f : X ⟶ Y) (u) : (D X).track u ≫ M f = f ≫ (D Y).track u := (h f).1 u
  refine ⟨D,@M,?_,?_,fun f => h f⟩
  · intro X
    apply Suspension.ext
    intro u
    rw [t,Category.id_comp,Category.comp_id]
  · intro X Y Z f g
    apply Suspension.ext
    intro u
    rw [t,← Category.assoc ((D X).track u),t,Category.assoc f ((D Y).track u),t,Category.assoc]
end Suspension

include hd hc hf hw in
theorem geometricCofibers (V : (W A).Localization ⥤ H.{u})
    (v : (W A).Q ⋙ V ≅ U A ⋙ ModuleStabilitySpec.underlying)
    {X : CategoryTheory.Mod Sp A} (G : Suspension X) :
    let e := v.app G.obj ≪≫ L.mapIso G.compare
    ∀ {Y Z : CategoryTheory.Mod Sp A} (i : X ⟶ Y) (q : Y ⟶ Z),
      SmashSpec.cofiber i q →
      ∃ (δ : (W A).Q.obj Z ⟶ (W A).Q.obj G.obj)
        (c : V.obj ((W A).Q.obj Z) ≅ L.obj (convenientMappingCofiber (restriction.map i.hom))),
        V.map ((W A).Q.map q) ≫ c.hom =
          v.hom.app Y ≫ L.map (convenientCofiberInclusion (restriction.map i.hom)) ∧
        V.map δ ≫ e.hom = c.hom ≫ L.map (convenientBoundary (restriction.map i.hom)) := by
  rcases G with ⟨D,c,l,r,hc',hl⟩
  let j := toZero X
  let R := restriction.mapIso r ≪≫ suspensionIso initialIsInitial j.hom
  dsimp only
  intro Y Z i q h
  obtain ⟨N,b,a,s,hb,ha⟩ := moduleCone d hd i
  obtain ⟨u,hu,wu⟩ := moduleQuotient d hd hc hf hw i q h s hb ha
  obtain ⟨m,hm⟩ := connecting d hd i s hb ha j r hc' hl
  let Q := (W A).Q
  have : IsIso (Q.map u) := (W A).Q_inverts _ wu
  let S := restriction.mapIso s ≪≫ coneIso i.hom
  let k := asIso (Q.map u)
  refine ⟨k.inv ≫ Q.map m,V.mapIso k.symm ≪≫ v.app N ≪≫ L.mapIso S,?_,?_⟩
  · have eq : V.map (Q.map b) ≫ v.hom.app N =
        v.hom.app Y ≫ L.map (restriction.map b.hom) := v.hom.naturality b
    change V.map (Q.map q) ≫ V.map k.inv ≫ v.hom.app N ≫ L.map S.hom = _
    rw [← hu,Q.map_comp,V.map_comp,Category.assoc]
    change _ ≫ V.map k.hom ≫ _ = _
    rw [← V.map_comp_assoc k.hom k.inv,Iso.hom_inv_id,V.map_id,Category.id_comp,
      ← Category.assoc,eq,Category.assoc,← L.map_comp]
    have w : restriction.map b.hom ≫ S.hom =
        convenientCofiberInclusion (restriction.map i.hom) := by
      change _ ≫ restriction.map s.hom ≫ _ = _
      rw [← restriction.map_comp_assoc,hb,coneIso_inc]
    rw [w]
  · have eq : V.map (Q.map m) ≫ v.hom.app D =
        v.hom.app N ≫ L.map (restriction.map m.hom) := v.hom.naturality m
    have w : restriction.map m.hom ≫ R.hom =
        S.hom ≫ convenientBoundary (restriction.map i.hom) := by
      change _ ≫ restriction.map r.hom ≫ boundary j.hom =
        (restriction.map s.hom ≫ (coneIso i.hom).hom) ≫ _
      rw [Category.assoc,hm]; rfl
    change V.map (k.inv ≫ Q.map m) ≫ v.hom.app D ≫ L.map R.hom =
      (V.map k.inv ≫ v.hom.app N ≫ L.map S.hom) ≫ _
    rw [V.map_comp,Category.assoc,← Category.assoc (V.map (Q.map m)),eq,
      Category.assoc,← L.map_comp,w,L.map_comp,Category.assoc,Category.assoc]

section Descent
variable {C E G : Type*} [Category* C] [Category* E] [Category* G]

lemma extendIso (Q : C ⥤ E) (W : MorphismProperty C) [Q.IsLocalization W]
    (F G' : E ⥤ G) (e : ∀ X, F.obj (Q.obj X) ≅ G'.obj (Q.obj X))
    (h : ∀ {X Y} (f : X ⟶ Y), F.map (Q.map f) ≫ (e Y).hom = (e X).hom ≫ G'.map (Q.map f)) :
    ∃ c : F ≅ G', ∀ X, c.hom.app (Q.obj X) = (e X).hom := by
  let i : Q ⋙ F ≅ Q ⋙ G' := NatIso.ofComponents e h
  refine ⟨Localization.liftNatIso Q W (Q ⋙ F) (Q ⋙ G') F G' i,fun X => ?_⟩
  rw [Localization.liftNatIso_hom,Localization.liftNatTrans_app]
  change 𝟙 _ ≫ (e X).hom ≫ 𝟙 _ = _
  rw [Category.id_comp,Category.comp_id]
end Descent

section Comparison
variable (forgetDerived : (W A).Localization ⥤ H.{u})
variable (forgetIso : (W A).Q ⋙ forgetDerived ≅ U A ⋙ ModuleStabilitySpec.underlying)
variable (B : H.{u} ⥤ H.{u}) (sig : suspensionFunctor ⋙ L ≅ L ⋙ B)
variable (S : (W A).Localization ⥤ (W A).Localization)
variable (D : ∀ X : CategoryTheory.Mod Sp A, Suspension X)
variable (tau : ∀ X : CofibrantObject (CategoryTheory.Mod Sp A),
      S.obj ((W A).Q.obj X.obj) ≅ (W A).Q.obj (D X.obj).obj)

def shifted (X : CofibrantObject (CategoryTheory.Mod Sp A)) :
    forgetDerived.obj (S.obj ((W A).Q.obj X.obj)) ≅ B.obj (forgetDerived.obj ((W A).Q.obj X.obj)) :=
  forgetDerived.mapIso (tau X) ≪≫ forgetIso.app (D X.obj).obj ≪≫ L.mapIso (D X.obj).compare ≪≫
    sig.app (restrict X.obj.X) ≪≫ B.mapIso (forgetIso.app X.obj).symm

variable (htau : ∀ {X Y : CofibrantObject (CategoryTheory.Mod Sp A)} (f : X ⟶ Y),
    ∃ m : (D X.obj).obj ⟶ (D Y.obj).obj,
      restriction.map m.hom ≫ (D Y.obj).compare.hom =
        (D X.obj).compare.hom ≫ convenientSuspendedMap (restriction.map f.hom.hom) ∧
      S.map ((W A).Q.map f.hom) ≫ (tau Y).hom = (tau X).hom ≫ (W A).Q.map m)

include htau in
lemma shifted_naturality {X Y : CofibrantObject (CategoryTheory.Mod Sp A)} (f : X ⟶ Y) :
    forgetDerived.map (S.map ((W A).Q.map f.hom)) ≫ (shifted forgetDerived forgetIso B sig S D tau Y).hom =
      (shifted forgetDerived forgetIso B sig S D tau X).hom ≫ B.map (forgetDerived.map ((W A).Q.map f.hom)) := by
  let Q := (W A).Q
  obtain ⟨m,hm,ht⟩ := htau f
  have vm : forgetDerived.map (Q.map m) ≫ forgetIso.hom.app (D Y.obj).obj =
      forgetIso.hom.app (D X.obj).obj ≫ L.map (restriction.map m.hom) := forgetIso.hom.naturality m
  have vf : L.map (restriction.map f.hom.hom) ≫ forgetIso.inv.app Y.obj =
      forgetIso.inv.app X.obj ≫ forgetDerived.map (Q.map f.hom) := forgetIso.inv.naturality f.hom
  have sf : L.map (convenientSuspendedMap (restriction.map f.hom.hom)) ≫
      sig.hom.app (restrict Y.obj.X) = sig.hom.app (restrict X.obj.X) ≫
      B.map (L.map (restriction.map f.hom.hom)) := sig.hom.naturality _
  change forgetDerived.map _ ≫ forgetDerived.map (tau Y).hom ≫ forgetIso.hom.app (D Y.obj).obj ≫ L.map (D Y.obj).compare.hom ≫
      sig.hom.app (restrict Y.obj.X) ≫ B.map (forgetIso.inv.app Y.obj) =
    (forgetDerived.map (tau X).hom ≫ forgetIso.hom.app (D X.obj).obj ≫ L.map (D X.obj).compare.hom ≫
      sig.hom.app (restrict X.obj.X) ≫ B.map (forgetIso.inv.app X.obj)) ≫ _
  rw [← forgetDerived.map_comp_assoc,ht,forgetDerived.map_comp_assoc,← Category.assoc (forgetDerived.map (Q.map m)),vm,
    Category.assoc,← L.map_comp_assoc,hm,L.map_comp_assoc,
    ← Category.assoc (L.map (convenientSuspendedMap _)),sf,Category.assoc,← B.map_comp,vf,
    B.map_comp]
  simp only [Category.assoc]
  rfl

include htau hd hc hf hw forgetIso in
theorem compatibleBoundaries (he : weakEquivalences Sp.{u} = orthWeak) :
    ∃ c : S ⋙ forgetDerived ≅ forgetDerived ⋙ B, ∀ {X Y Z : CategoryTheory.Mod Sp A} (i : X ⟶ Y) (q : Y ⟶ Z),
      SmashSpec.cofiber i q →
      ∃ δ : (W A).Q.obj Z ⟶ S.obj ((W A).Q.obj X),
        coneTriangle B sig (forgetDerived.map ((W A).Q.map i)) (forgetDerived.map ((W A).Q.map q))
          (forgetDerived.map δ ≫ c.hom.app _) := by
  have := FreeComparison.moduleLocalization he A hw
  let Q := (W A).Q
  let P := CofibrantObject.ι ⋙ Q
  obtain ⟨c,hc₁⟩ := extendIso P (weakEquivalences _) (S ⋙ forgetDerived) (forgetDerived ⋙ B)
    (shifted forgetDerived forgetIso B sig S D tau) (fun f => shifted_naturality forgetDerived forgetIso B sig S D tau htau f)
  refine ⟨c,?_⟩
  intro X Y Z i q h
  let T : CofibrantObject (CategoryTheory.Mod Sp A) := ⟨X,h.1⟩
  obtain ⟨δ,k,ek,ed⟩ := geometricCofibers d hd hc hf hw forgetDerived forgetIso (D X) i q h
  refine ⟨δ ≫ (tau T).inv,restrict X.X,restrict Y.X,restriction.map i.hom,forgetIso.app X,forgetIso.app Y,k,
    forgetIso.hom.naturality i,ek,?_⟩
  rw [forgetDerived.map_comp,show c.hom.app ((W A).Q.obj X) = (shifted forgetDerived forgetIso B sig S D tau T).hom from hc₁ T]
  change ((forgetDerived.map δ ≫ forgetDerived.map (tau T).inv) ≫ forgetDerived.map (tau T).hom ≫ forgetIso.hom.app (D X).obj ≫ L.map (D X).compare.hom ≫
    sig.hom.app (restrict X.X) ≫ B.map (forgetIso.inv.app X)) ≫ B.map (forgetIso.hom.app X) = _
  simp only [Category.assoc,← forgetDerived.map_comp_assoc (tau T).inv,Iso.inv_hom_id,forgetDerived.map_id,
    Category.id_comp,← B.map_comp,Iso.inv_hom_id_app]
  erw [B.map_id,Category.comp_id]
  rw [← Category.assoc (forgetIso.hom.app (D X).obj),← Category.assoc]
  exact (congrArg (fun p => p ≫ sig.hom.app (restrict X.X)) ed).trans (Category.assoc _ _ _)
end Comparison
end IndexGeometry.TOP05.ModuleCofiberTriangles
namespace IndexGeometry.TOP05.ModuleCofiberTriangles
open ModuleStabilitySpec TelescopeSpec TriangleSpec ConvolutionSpec OrthogonalComparison LevelSpec OrthogonalSpec LevelModel
open scoped unitInterval
universe u v w
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/- The following strict free adjunction, derived comparison and balanced quotient
calculations are adapted from the shared ModuleStability draft in this split.
All proofs here are internal to the child. -/
namespace FreeComparison
open MonObj

section
variable {C : Type v} [Category.{w} C] [MonoidalCategory C] (A : C) [MonObj A]

/-- Use the actual tensor on morphisms, so that the monoidal comparison
on pairs of free modules can be tested on the two generators. -/
def induced (X : C) : CategoryTheory.Mod C A where
  X := A ⊗ X
  mod := {
    smul := (α_ A A X).inv ≫ μ[A] ▷ X
    one_smul := by
      change η[A] ▷ (A ⊗ X) ≫ _ = (λ_ (A ⊗ X)).hom
      rw [associator_inv_naturality_left_assoc,← comp_whiskerRight,MonObj.one_mul,
        leftUnitor_whiskerRight,Iso.inv_hom_id_assoc]
    mul_smul := by
      change μ[A] ▷ (A ⊗ X) ≫ _ = (α_ A A (A ⊗ X)).hom ≫ A ◁ _ ≫ _
      rw [associator_inv_naturality_left_assoc,← comp_whiskerRight,MonObj.mul_assoc,
        comp_whiskerRight,comp_whiskerRight,whiskerLeft_comp,Category.assoc,
        associator_inv_naturality_middle_assoc,← pentagon_inv_hom_hom_hom_inv_assoc,
        Iso.hom_inv_id_assoc] }

def free : C ⥤ CategoryTheory.Mod C A where
  obj := induced A
  map {X Y} f := Mod.Hom.mk' (A ◁ f) (by
    change ((α_ A A X).inv ≫ μ[A] ▷ X) ≫ A ◁ f = A ◁ A ◁ f ≫ (α_ A A Y).inv ≫ μ[A] ▷ Y
    rw [Category.assoc,← whisker_exchange,associator_inv_naturality_right_assoc])
  map_id X := Mod.hom_ext _ _ (whiskerLeft_id _ _)
  map_comp f g := Mod.hom_ext _ _ (whiskerLeft_comp _ _ _)

def adj : free A ⊣ Mod.forget (D := C) A where
  unit := {
    app := fun X => (λ_ X).inv ≫ η[A] ▷ X
    naturality := by
      intro X Y f
      change f ≫ (λ_ Y).inv ≫ η[A] ▷ Y = ((λ_ X).inv ≫ η[A] ▷ X) ≫ A ◁ f
      rw [Category.assoc,← whisker_exchange,← Category.assoc, leftUnitor_inv_naturality,
        Category.assoc] }
  counit := {
    app := fun M => Mod.Hom.mk' γ[A,M.X] (by
      change ((α_ A A M.X).inv ≫ μ[A] ▷ M.X) ≫ γ[A,M.X] = A ◁ γ[A,M.X] ≫ γ[A,M.X]
      rw [Category.assoc]
      exact (ModObj.assoc_flip (M := A) M.X).symm)
    naturality := by
      intro X Y f
      apply Mod.hom_ext
      exact (IsModHom.smul_hom (A := A) (f := f.hom)).symm }
  left_triangle_components X := by
    apply Mod.hom_ext
    change A ◁ ((λ_ X).inv ≫ η[A] ▷ X) ≫ (α_ A A X).inv ≫ μ[A] ▷ X = 𝟙 _
    rw [whiskerLeft_comp,Category.assoc,associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight,MonObj.mul_one,triangle_assoc_comp_right,
      ← whiskerLeft_comp,Iso.inv_hom_id,whiskerLeft_id]
  right_triangle_components M := by
    change ((λ_ M.X).inv ≫ η[A] ▷ M.X) ≫ γ[A,M.X] = 𝟙 _
    rw [Category.assoc,show η[A] ▷ M.X ≫ γ[A,M.X] = (λ_ M.X).hom from
      ModObj.one_smul (M := A) M.X,Iso.inv_hom_id]

end
end FreeComparison

namespace FreeComparison
section
variable {C D : Type*} [Category* C] [Category* D] [ModelCategory C] [ModelCategory D]
  {G : C ⥤ D} {T : D ⥤ C} (a : G ⊣ T)
  (fib : ∀ {X Y : D} (p : X ⟶ Y), Fibration p → Fibration (T.map p))

include a fib in
lemma preservesWeak {X Y : C} [IsCofibrant X] [IsCofibrant Y] (f : X ⟶ Y)
    [WeakEquivalence f] : WeakEquivalence (G.map f) := by
  have acyclic {K L : C} (i : K ⟶ L) [Cofibration i] [WeakEquivalence i] :
      WeakEquivalence (G.map i) := by
    apply ((mem_trivialCofibrations_iff _).mp ?_).2
    rw [← fibrations_llp]
    intro M N p hp
    rw [a.hasLiftingProperty_iff]
    have := fib p ((fibration_iff _).mpr hp)
    exact ModelCategory.cm4a _ _
  obtain ⟨m⟩ := (inferInstance : Nonempty (CofibrantBrownFactorization f))
  have := acyclic m.i
  have := acyclic m.s
  have : WeakEquivalence (G.map m.p) := weakEquivalence_of_precomp_of_fac
    (show G.map m.s ≫ G.map m.p = 𝟙 _ by rw [← G.map_comp,m.s_p,G.map_id])
  rw [← m.fac,G.map_comp]
  infer_instance

variable {H₁ H₂ : Type*} [Category* H₁] [Category* H₂]
    (L₁ : C ⥤ H₁) (L₂ : D ⥤ H₂) [L₁.IsLocalization (weakEquivalences C)]
    [L₂.IsLocalization (weakEquivalences D)] {F : H₁ ⥤ H₂} {V : H₂ ⥤ H₁}
    (b : F ⊣ V) (v : L₂ ⋙ V ≅ T ⋙ L₁)

include fib in
theorem comparison :
    ∃ c : L₁ ⋙ F ⟶ G ⋙ L₂,
      (∀ X, IsCofibrant X → IsIso (c.app X)) ∧
      ∀ X, b.unit.app (L₁.obj X) ≫ V.map (c.app X) =
        L₁.map (a.unit.app X) ≫ v.inv.app (G.obj X) := by
  let S := weakEquivalences C
  let W := weakEquivalences D
  have d : (CofibrantObject.localizerMorphism C).Derives (G ⋙ L₂) := by
    intro X Y f hf
    have : WeakEquivalence f.hom := (weakEquivalence_iff _).mpr hf
    exact Localization.inverts L₂ W _ ((weakEquivalence_iff _).mp (preservesWeak a fib f.hom))
  have := d.hasPointwiseLeftDerivedFunctor
  let K := (G ⋙ L₂).totalLeftDerived L₁ S
  let α := (G ⋙ L₂).totalLeftDerivedCounit L₁ S
  have hi (X : CofibrantObject C) : IsIso (α.app X.obj) := d.isIso' α X
  have d' : (CofibrantObject.localizerMorphism C).Derives ((G ⋙ L₂) ⋙ V) := by
    intro X Y f hf
    have : IsIso ((G ⋙ L₂).map f.hom) := d f hf
    exact V.map_isIso ((G ⋙ L₂).map f.hom)
  have : (K ⋙ V).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α V) S :=
    d'.isLeftDerivedFunctor_of_isIso _ fun X => by
      have := hi X
      change IsIso (𝟙 _ ≫ V.map (α.app X.obj))
      infer_instance
  have := Functor.isRightDerivedFunctor_of_inverts W V v
  have : (V ⋙ K).IsRightDerivedFunctor
      (Functor.whiskerRight v.inv K ≫ (Functor.associator _ _ _).hom) W :=
    Functor.isRightDerivedFunctor_of_inverts W _ ((Functor.associator L₂ V K).symm ≪≫
      Functor.isoWhiskerRight v K)
  let a' := a.derived S W α v.inv
  let e := b.leftAdjointUniq a'
  refine ⟨Functor.whiskerLeft L₁ e.hom ≫ α,?_,?_⟩
  · intro X h
    have : IsIso (α.app X) := hi ⟨X,h⟩
    change IsIso (e.hom.app _ ≫ α.app X)
    infer_instance
  · intro X
    change _ ≫ V.map (e.hom.app (L₁.obj X) ≫ α.app X) = _
    rw [V.map_comp,← Category.assoc,Adjunction.unit_leftAdjointUniq_hom_app]
    exact a.derivedη_fac_app S α v.inv X
end
end FreeComparison

namespace FreeComparison
section
variable [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}]
    (hw : weakEquivalences Sp.{u} = orthWeak)
    (A : Sp.{u}) [MonObj A] [ModelCategory (CategoryTheory.Mod Sp A)]
    (fib : ∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), Fibration p ↔ Fibration p.hom)
    (tr : ∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), WeakEquivalence p ↔ WeakEquivalence p.hom)

include hw in
theorem spectrumLocalization : ModuleStabilitySpec.underlying.{u}.IsLocalization (weakEquivalences Sp.{u}) := by
  rw [hw]
  obtain ⟨_,_,e,_,_,_,_,⟨t⟩,_⟩ := OrthogonalComparison.theorem1_8.{u}
  exact Functor.IsLocalization.of_iso orthWeak (L₁ := orthQ ⋙ e.inverse) t

variable {F : H.{u} ⥤ (W A).Localization} {V : (W A).Localization ⥤ H.{u}}
    (b : F ⊣ V) (v : (W A).Q ⋙ V ≅ U A ⋙ ModuleStabilitySpec.underlying)

include hw tr fib in
theorem onCofibrants :
    ∃ c : ModuleStabilitySpec.underlying ⋙ F ⟶ free A ⋙ (W A).Q,
      (∀ X, IsCofibrant X → IsIso (c.app X)) ∧
      ∀ X, b.unit.app (ModuleStabilitySpec.underlying.obj X) ≫ V.map (c.app X) =
        ModuleStabilitySpec.underlying.map ((adj A).unit.app X) ≫ v.inv.app ((free A).obj X) := by
  have := moduleLocalization hw A tr
  have := spectrumLocalization hw
  exact comparison (adj A) (fun p => (fib p).mp) ModuleStabilitySpec.underlying (W A).Q b v
end
end FreeComparison
namespace Wedges
open MonObj
variable [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}] [MonoidalClosed Sp.{u}]
    {A : Sp.{u}} [MonObj A] [MonoidalCategory (CategoryTheory.Mod Sp A)]
    [SymmetricCategory (CategoryTheory.Mod Sp A)]
    (r : Relative A) (X : CategoryTheory.Mod Sp A)

lemma epi (Y : CategoryTheory.Mod Sp A) : Epi (r.q X Y) where
  left_cancellation {Z} f g eq := by
    obtain ⟨k,hk,hu⟩ := r.universal X Y Z (r.q X Y ≫ f) (by
      rw [← Category.assoc,r.balanced,Category.assoc,Category.assoc])
    exact (hu f rfl).trans (hu g eq.symm).symm
end Wedges
namespace FreeComparison
open MonObj BraidedCategory
variable [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
    {A : Sp.{u}} [MonObj A] [MonoidalCategory (CategoryTheory.Mod Sp A)]
    [SymmetricCategory (CategoryTheory.Mod Sp A)] (r : Relative A)
def rightAct (M : CategoryTheory.Mod Sp A) : M.X ⊗ A ⟶ M.X :=
  (β_ M.X A).hom ≫ action M

lemma rightUnit (M : CategoryTheory.Mod Sp A) :
    M.X ◁ η[A] ≫ rightAct M = (ρ_ M.X).hom := by
  unfold rightAct action
  rw [braiding_naturality_right_assoc,show η[A] ▷ M.X ≫ γ[A,M.X] = (λ_ M.X).hom
    from ModObj.one_smul (M := A) M.X,braiding_leftUnitor]

include r in
lemma rightAssoc (M : CategoryTheory.Mod Sp A) :
    rightAct M ▷ A ≫ rightAct M =
      (α_ M.X A A).hom ≫ M.X ◁ μ[A] ≫ rightAct M := by
  let R := Mod.regular A
  let t := (β_ M R).hom ≫ r.unit.hom ▷ M ≫ (λ_ M).hom
  have ht : r.q M R ≫ t.hom = rightAct M := by
    change r.q M R ≫ (β_ M R).hom.hom ≫ (r.unit.hom ▷ M ≫ (λ_ M).hom).hom = _
    rw [← Category.assoc,r.symmetry,Category.assoc,r.left]
    rfl
  have h := congrArg (fun k => k ≫ t.hom) (r.balanced M R)
  simp only [Category.assoc,ht] at h
  exact h
end FreeComparison

namespace FreeComparison
open MonObj BraidedCategory
variable [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
    {A : Sp.{u}} [MonObj A] [MonoidalCategory (CategoryTheory.Mod Sp A)]
    [SymmetricCategory (CategoryTheory.Mod Sp A)] (r : Relative A)
    (M : CategoryTheory.Mod Sp A) (Y : Sp.{u})

def reduceFree : M.X ⊗ (A ⊗ Y) ⟶ M.X ⊗ Y :=
  (α_ M.X A Y).inv ≫ rightAct M ▷ Y

include r in
lemma balancedFree :
    rightAct M ▷ (A ⊗ Y) ≫ reduceFree M Y =
      (α_ M.X A (A ⊗ Y)).hom ≫ M.X ◁ action ((free A).obj Y) ≫ reduceFree M Y := by
  change _ = (α_ M.X A (A ⊗ Y)).hom ≫ M.X ◁ ((α_ A A Y).inv ≫ μ[A] ▷ Y) ≫ _
  unfold reduceFree
  rw [associator_inv_naturality_left_assoc,← comp_whiskerRight,rightAssoc r,
    comp_whiskerRight,comp_whiskerRight,whiskerLeft_comp,
    Category.assoc,associator_inv_naturality_middle_assoc,pentagon_hom_inv_inv_inv_hom_assoc]

def insertFree : M.X ⊗ Y ⟶ (M ⊗ (free A).obj Y).X :=
  M.X ◁ (adj A).unit.app Y ≫ r.q M _

lemma reduceInsert : reduceFree M Y ≫ insertFree r M Y = r.q M ((free A).obj Y) := by
  unfold reduceFree insertFree
  have h : rightAct M ▷ (A ⊗ Y) ≫ r.q M ((free A).obj Y) =
      (α_ M.X A (A ⊗ Y)).hom ≫ M.X ◁ action ((free A).obj Y) ≫ r.q M _ :=
    r.balanced M _
  have e : A ◁ (adj A).unit.app Y ≫ action ((free A).obj Y) = 𝟙 (A ⊗ Y) :=
    congrArg (fun f => f.hom) ((adj A).left_triangle_components Y)
  erw [Category.assoc,← whisker_exchange_assoc,h,associator_naturality_right_assoc,
    Iso.inv_hom_id_assoc,← whiskerLeft_comp_assoc,e,whiskerLeft_id,Category.id_comp]

lemma insertReduce :
    M.X ◁ (adj A).unit.app Y ≫ reduceFree M Y = 𝟙 (M.X ⊗ Y) := by
  change M.X ◁ ((λ_ Y).inv ≫ η[A] ▷ Y) ≫ (α_ M.X A Y).inv ≫ rightAct M ▷ Y = _
  rw [whiskerLeft_comp,Category.assoc,associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight,rightUnit,triangle_assoc_comp_right,← whiskerLeft_comp,
    Iso.inv_hom_id,whiskerLeft_id]

lemma insertIso [MonoidalClosed Sp.{u}] : IsIso (insertFree r M Y) := by
  obtain ⟨k,hk,_⟩ := r.universal M ((free A).obj Y) _ (reduceFree M Y) (balancedFree r M Y)
  have := Wedges.epi r M ((free A).obj Y)
  refine ⟨k,?_,?_⟩
  · unfold insertFree
    rw [Category.assoc,hk,insertReduce]
  · apply (cancel_epi (r.q M ((free A).obj Y))).mp
    rw [← Category.assoc,hk,reduceInsert,Category.comp_id]
end FreeComparison

section
variable [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}] {X Y : Sp.{u}}
abbrev pt (X : Sp.{u}) := initialTerminal.from X
abbrev sus (X : Sp.{u}) := (StableModel.orthData (pt X)).obj
abbrev frame (X : Sp.{u}) := (StableModel.orthData (pt X)).path
def zero (X Y : Sp.{u}) : X ⟶ Y := pt X ≫ initial.to Y

lemma zeroValue (X Y : Sp.{u}) (n) (x) : (zero X Y).level n x = (Y.val.level n).point := by
  obtain ⟨k,hk⟩ := orthConcrete.zero (⊥_ Sp.{u}) Y
  unfold zero
  rw [initial.hom_ext (initial.to Y) k]
  exact hk n _

lemma null_comp {Z : Sp.{u}} (g : Y ⟶ Z) : zero X Y ≫ g = zero X Z := by
  unfold zero
  rw [Category.assoc,initial.hom_ext (initial.to Y ≫ g) (initial.to Z)]

lemma comp_null {Z : Sp.{u}} (g : X ⟶ Y) : g ≫ zero Y Z = zero X Z := by
  unfold zero
  rw [← Category.assoc,initialTerminal.hom_ext (g ≫ pt Y) (pt X)]

lemma ends (t : I) (ht : t = 0 ∨ t = 1) : frame X t = zero X (sus X) := by
  rcases ht with rfl|rfl
  · exact (StableModel.orthData (pt X)).start.trans
      (congrArg (pt X ≫ ·) (initial.hom_ext _ _))
  · exact orthConcrete.ext (fun n x =>
      ((StableModel.orthData (pt X)).finish n x).trans (zeroValue X (sus X) n x).symm)

lemma susExt {f g : sus X ⟶ Y} (e : ∀ t, frame X t ≫ f = frame X t ≫ g) : f = g :=
  coneExt _ (initial.hom_ext _ _) e

lemma susDesc (a : I → (X ⟶ Y)) (ha : family orth a)
    (e : ∀ t : I, t = 0 ∨ t = 1 → a t = zero X Y) :
    ∃ k : sus X ⟶ Y, ∀ t, frame X t ≫ k = a t := by
  obtain ⟨k,_,h⟩ := coneDesc (pt X) (initial.to Y) a ha (e 0 (.inl rfl))
    (by intro n x; rw [e 1 (.inr rfl)]; exact zeroValue _ _ n x)
  exact ⟨k,h⟩

lemma trivialLevel (hc : cofibrations Sp.{u} = cof orth) :
    trivialFibrations Sp.{u} = fib orth ⊓ weak orth := by
  rw [← cofibrations_rlp,hc,cof,← bdRight orthConcrete.cg (boundaries orthFree),
    MorphismProperty.rlp_llp_rlp]

lemma susCofibrant (hc : cofibrations Sp.{u} = cof orth) (X : Sp.{u}) [IsCofibrant X] :
    IsCofibrant (sus X) := by
  have hx : cof orth (initial.to X) := by
    rw [← hc,← cofibration_iff]; infer_instance
  rw [isCofibrant_iff,cofibration_iff,← trivialFibrations_llp,trivialLevel hc]
  intro Y Z p hp
  constructor
  intro f g sq
  have e (t : I) (ht : t = 0 ∨ t = 1) : zero X Y ≫ p = frame X t ≫ g := by
    rw [ends t ht,null_comp,null_comp]
  obtain ⟨l,hl,h₀,h₁,hlp⟩ := StableModel.relativePath orthConcrete orthPowers orthFree hx hp
    (zero X Y) (zero X Y) (fun t => frame X t ≫ g)
    (fun n => (g.level n).hom.continuous.comp ((StableModel.orthData (pt X)).cont n))
    (e 0 (.inl rfl)) (e 1 (.inr rfl))
  obtain ⟨k,hk⟩ := susDesc l hl (by rintro _ (rfl|rfl); exact h₀; exact h₁)
  exact ⟨⟨k,initial.hom_ext _ _,susExt (fun t => by rw [← Category.assoc,hk,hlp])⟩⟩
end

section Tensor
variable [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
    [MonoidalClosed Sp.{u}] (d : ∀ X Y : Sp.{u}, Day X Y (X ⊗ Y))
    (hd : ∀ {X Y Z T : Sp.{u}} (f : X ⟶ Y) (g : Z ⟶ T),
      PushoutProductSpec.induced (d X Z) (d Y T) f g (f ⊗ₘ g))
    {X Y : Sp.{u}}

abbrev circleObj := sus (𝟙_ Sp.{u})
def tensorFrame (X : Sp.{u}) (t : I) : X ⟶ X ⊗ circleObj :=
  (ρ_ X).inv ≫ X ◁ frame (𝟙_ Sp) t

lemma tensorFrame_nat (f : X ⟶ Y) (t : I) :
    tensorFrame X t ≫ f ▷ circleObj = f ≫ tensorFrame Y t := by
  unfold tensorFrame
  rw [Category.assoc,whisker_exchange,← Category.assoc,← rightUnitor_inv_naturality,Category.assoc]

lemma tensorFrame_end (X : Sp.{u}) (t : I) (ht : t = 0 ∨ t = 1) :
    tensorFrame X t = zero X _ := by
  unfold tensorFrame
  rw [ends t ht]
  have hi := initialIsInitial.isInitialObj (tensorLeft X) (⊥_ Sp.{u})
  have h : X ◁ initial.to circleObj = (initialTerminal.from (X ⊗ (⊥_ Sp))) ≫
      initial.to (X ⊗ circleObj) := hi.hom_ext _ _
  unfold zero
  rw [whiskerLeft_comp,h,← Category.assoc,← Category.assoc]
  exact congrArg (· ≫ initial.to (X ⊗ circleObj)) (initialTerminal.hom_ext _ (pt X))

include hd in
lemma tensorFrame_cont (X : Sp.{u}) : family orth (tensorFrame X) := by
  have ht := tensorFamily d hd X _ (StableModel.orthData (pt (𝟙_ Sp.{u}))).cont
  exact fun n => (ht n).comp ((((ρ_ X).inv.level n).hom.continuous.comp
    continuous_fst).prodMk continuous_snd)

include hd in
lemma tensorFrame_ext {a b : X ⊗ circleObj ⟶ Y}
    (h : ∀ t, tensorFrame X t ≫ a = tensorFrame X t ≫ b) : a = b := by
  apply tensorConeExt d hd (pt (𝟙_ Sp)) X
  · exact (initialIsInitial.isInitialObj (tensorLeft X) _).hom_ext _ _
  · intro t
    apply (cancel_epi (ρ_ X).inv).mp
    simpa only [tensorFrame,Category.assoc] using h t

lemma curry_zero : curry d X (zero (X ⊗ Y) (sus X)) = zero Y (dual X (sus X)) := by
  apply orthConcrete.ext
  intro a x
  apply Convolution.sectionExt
  intro b y
  change (show SectionMap a X (sus X) from (curry d X _).level a x).app b y =
    (show SectionMap a X (sus X) from (zero Y (dual X (sus X))).level a x).app b y
  rw [curryValue,comp_null,zeroValue,zeroValue]
  rfl

include hd in
lemma tensorSuspension (X : Sp.{u}) :
    ∃ k : sus X ≅ X ⊗ circleObj, ∀ t, frame X t ≫ k.hom = tensorFrame X t := by
  obtain ⟨g,hg⟩ := susDesc _ (tensorFrame_cont d hd X) (tensorFrame_end X)
  let a := fun t => (ρ_ X).hom ≫ frame X t
  have h : family orth a := fun n => ((StableModel.orthData (pt X)).cont n).comp
    ((((ρ_ X).hom.level n).hom.continuous.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨k,hk⟩ := susDesc _ (curryFamily d X a h) (by
    intro t ht
    unfold a
    rw [ends t ht,comp_null,curry_zero])
  let r := (curry d X).symm k
  have hr (t) : tensorFrame X t ≫ r = frame X t := by
    have w : X ◁ frame (𝟙_ Sp) t ≫ r = a t := by
      apply (curry d X).injective
      rw [curryNat d hd,show curry d X r = k from Equiv.apply_symm_apply _ _,hk]
    unfold tensorFrame
    rw [Category.assoc,w]
    exact Iso.inv_hom_id_assoc _ _
  refine ⟨⟨g,r,susExt ?_,tensorFrame_ext d hd ?_⟩,hg⟩
  · intro t
    rw [← Category.assoc,hg,hr,Category.comp_id]
  · intro t
    rw [← Category.assoc,hr,hg,Category.comp_id]

open FreeComparison
variable {A : Sp.{u}} [MonObj A] [ModelCategory (CategoryTheory.Mod Sp A)]
  [MonoidalCategory (CategoryTheory.Mod Sp A)] [SymmetricCategory (CategoryTheory.Mod Sp A)]
  (r : Relative A) (M : CategoryTheory.Mod Sp A)

abbrev P := (free A).obj circleObj

lemma insertLinear (Y : Sp.{u}) :
    A ◁ insertFree r M Y ≫ action (M ⊗ (free A).obj Y) =
      (α_ A M.X Y).inv ≫ action M ▷ Y ≫ insertFree r M Y := by
  have h : A ◁ r.q M ((free A).obj Y) ≫ action (M ⊗ (free A).obj Y) =
      (α_ A M.X (A ⊗ Y)).inv ≫ action M ▷ (A ⊗ Y) ≫ r.q M ((free A).obj Y) :=
    r.linear M _
  unfold insertFree
  erw [whiskerLeft_comp,Category.assoc,h,associator_inv_naturality_right_assoc,
    whisker_exchange_assoc]

def moduleFrame (t : I) : M ⟶ M ⊗ P (A := A) :=
  Mod.Hom.mk' (tensorFrame M.X t ≫ insertFree r M circleObj) (by
    change action M ≫ _ = A ◁ _ ≫ action (M ⊗ (free A).obj circleObj)
    unfold tensorFrame
    rw [whiskerLeft_comp,Category.assoc (A ◁ _),insertLinear,
      whiskerLeft_comp,Category.assoc (A ◁ _),associator_inv_naturality_right_assoc,
      whisker_exchange_assoc,whiskerLeft_rightUnitor_inv_assoc,
      Iso.hom_inv_id_assoc,Category.assoc,rightUnitor_inv_naturality_assoc])

lemma moduleFrame_nat {M N : CategoryTheory.Mod Sp A} (f : M ⟶ N) (t : I) :
    moduleFrame r M t ≫ f ▷ P = f ≫ moduleFrame r N t := by
  have e : r.q M P ≫ (f ▷ P).hom = f.hom ▷ P.X ≫ r.q N P := by
    simpa only [tensorHom_id,Mod.id_hom'] using r.natural f (𝟙 P)
  apply Mod.Hom.ext
  change (tensorFrame M.X t ≫ insertFree r M circleObj) ≫ (f ▷ P).hom =
    f.hom ≫ tensorFrame N.X t ≫ insertFree r N circleObj
  unfold insertFree
  rw [Category.assoc,Category.assoc (M.X ◁ _)]
  erw [e,whisker_exchange_assoc]
  rw [← Category.assoc,tensorFrame_nat,Category.assoc]

include hd in
lemma toFreeTensor (G : Suspension M) :
    ∃ k : G.obj ⟶ M ⊗ P, IsIso k.hom ∧ ∀ t, G.track t ≫ k = moduleFrame r M t := by
  obtain ⟨e,he⟩ := tensorSuspension d hd M.X
  let g := e.hom ≫ insertFree r M circleObj
  have h (t) : frame M.X t ≫ g = (moduleFrame r M t).hom := by
    unfold g
    rw [← Category.assoc,he]
    rfl
  obtain ⟨k,hk⟩ := linearOfCone d hd G.iso G.base_eq G.track_eq g
    ((moduleInitial A).to _) (moduleFrame r M) (initial.hom_ext _ _) h
  refine ⟨k,?_,fun t => Mod.Hom.ext ?_⟩
  · have := insertIso r M circleObj
    rw [hk]
    unfold g
    infer_instance
  · change (G.track t).hom ≫ k.hom = _
    rw [hk,← Category.assoc,G.track_eq]
    exact h t

end Tensor

open FreeComparison BraidedCategory
section
variable {C E : Type*} [Category* C] [Category* E] [MonoidalCategory C]
    [MonoidalCategory E] [BraidedCategory E] (G : C ⥤ E) [G.Monoidal]
    {U : E} {Y : C} (e : U ≅ G.obj Y)

def monoidalShift (X : C) : U ⊗ G.obj X ≅ G.obj (X ⊗ Y) :=
  (β_ _ _) ≪≫ whiskerLeftIso _ e ≪≫ Functor.Monoidal.μIso G X Y

lemma monoidalShift_nat {X Z : C} (f : X ⟶ Z) :
    U ◁ G.map f ≫ (monoidalShift G e Z).hom =
      (monoidalShift G e X).hom ≫ G.map (f ▷ Y) := by
  change _ ≫ (β_ _ _).hom ≫ G.obj Z ◁ e.hom ≫ Functor.LaxMonoidal.μ G Z Y =
    ((β_ _ _).hom ≫ G.obj X ◁ e.hom ≫ Functor.LaxMonoidal.μ G X Y) ≫ _
  rw [braiding_naturality_right_assoc,← whisker_exchange_assoc,
    Functor.LaxMonoidal.μ_natural_left,Category.assoc,Category.assoc]
end

section Derived
variable [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
  [MonoidalClosed Sp.{u}]
  (d : ∀ X Y : Sp.{u}, Day X Y (X ⊗ Y))
  (hd : ∀ {X Y Z T : Sp.{u}} (f : X ⟶ Y) (g : Z ⟶ T),
      PushoutProductSpec.induced (d X Z) (d Y T) f g (f ⊗ₘ g))
  {A : Sp.{u}} [MonObj A] [ModelCategory (CategoryTheory.Mod Sp A)]
  (hco : cofibrations Sp.{u} = cof orth)
  (he : weakEquivalences Sp.{u} = orthWeak)
  (hf : ∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), Fibration p ↔ Fibration p.hom)
  (hw : ∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), WeakEquivalence p ↔ WeakEquivalence p.hom)
  [MonoidalCategory (CategoryTheory.Mod Sp A)] [SymmetricCategory (CategoryTheory.Mod Sp A)]
  [(cofibrantObjects (CategoryTheory.Mod Sp A)).IsMonoidal] (r : Relative A)
  [MonoidalCategory (W A).Localization] [SymmetricCategory (W A).Localization]
  [(CofibrantObject.ι ⋙ (W A).Q).Braided]

lemma isoUnderlying {X Y : CategoryTheory.Mod Sp A} (f : X ⟶ Y) [IsIso f.hom] :
    IsIso ((W A).Q.map f) := by
  apply (W A).Q_inverts
  intro n
  exact (restriction ⋙ Sequential.stableGroupFunctor n).map_isIso f.hom

include hf hw in
lemma freeCofibrant (X : Sp.{u}) [IsCofibrant X] : IsCofibrant ((free A).obj X) := by
  let a := adj A
  let := a.isLeftAdjoint
  rw [isCofibrant_iff_of_isInitial ((free A).map (initial.to X))
    (IsInitial.isInitialObj (free A) _ initialIsInitial),cofibration_iff,← trivialFibrations_llp]
  intro Y Z p hp
  obtain ⟨h₁,h₂⟩ := (mem_trivialFibrations_iff p).mp hp
  rw [a.hasLiftingProperty_iff]
  have := (hf p).mp h₁
  have := (hw p).mp h₂
  exact ModelCategory.cm4b (initial.to X) p.hom

variable [(cofibrantObjects Sp.{u}).IsMonoidal]
    [MonoidalCategory H.{u}] [SymmetricCategory H.{u}]
    [(CofibrantObject.ι ⋙ underlying.{u}).Braided]
    {F : H.{u} ⥤ (W A).Localization} {V : (W A).Localization ⥤ H.{u}}
    (b : F ⊣ V) (v : (W A).Q ⋙ V ≅ U A ⋙ underlying)
    (s : ConvenientSpectrum.{u}) (sig : suspensionFunctor ⋙ L ≅ L ⋙ tensorLeft (sphere s 1))

include sig in
def circleIso : underlying.obj circleObj ≅ sphere s 1 :=
  L.mapIso (suspensionIso initialIsInitial (pt (𝟙_ Sp))) ≪≫
    sig.app (restrict (𝟙_ Sp)) ≪≫
    whiskerLeftIso _ (Functor.Monoidal.εIso (CofibrantObject.ι ⋙ underlying)).symm ≪≫
    ρ_ _

include b v sig he hf hw hco in
lemma freeCircle :
    IsCofibrant (P (A := A)) ∧ Nonempty (F.obj (sphere s 1) ≅ (W A).Q.obj P) := by
  have : IsCofibrant (𝟙_ Sp.{u}) := (cofibrantObjects Sp.{u}).prop_unit
  have h : IsCofibrant circleObj.{u} := susCofibrant hco _
  obtain ⟨c,hc,_⟩ := onCofibrants he A hf hw b v
  have := hc _ h
  exact ⟨freeCofibrant hf hw circleObj,⟨F.mapIso (circleIso s sig).symm ≪≫ asIso (c.app circleObj)⟩⟩

include hd b v sig he hf hw hco r in
theorem tensorComparison (D : ∀ X : CategoryTheory.Mod Sp A, Suspension X) :
    let S := tensorLeft (F.obj (sphere s 1))
    let Q := (W A).Q
    ∃ tau : ∀ X : CofibrantObject (CategoryTheory.Mod Sp A),
      S.obj (Q.obj X.obj) ≅ Q.obj (D X.obj).obj,
    ∀ {X Y : CofibrantObject (CategoryTheory.Mod Sp A)} (f : X ⟶ Y)
      (m : (D X.obj).obj ⟶ (D Y.obj).obj),
      (∀ t, (D X.obj).track t ≫ m = f.hom ≫ (D Y.obj).track t) →
      S.map (Q.map f.hom) ≫ (tau Y).hom = (tau X).hom ≫ Q.map m := by
  intro S Q
  obtain ⟨hp,⟨e⟩⟩ := freeCircle hco he hf hw b v s sig
  let J : CofibrantObject (CategoryTheory.Mod Sp A) := ⟨P,hp⟩
  let G := CofibrantObject.ι ⋙ Q
  let u : F.obj (sphere s 1) ≅ G.obj J := e
  choose k hk kt using fun X => toFreeTensor d hd r X (D X)
  have h (X) : IsIso (Q.map (k X)) := isoUnderlying (k X)
  let a (X : CofibrantObject (CategoryTheory.Mod Sp A)) :
      S.obj (Q.obj X.obj) ≅ Q.obj (X.obj ⊗ P) := monoidalShift G u X
  refine ⟨fun X => a X ≪≫ (asIso (Q.map (k X.obj))).symm,?_⟩
  intro X Y f m hm
  have w : k X.obj ≫ f.hom ▷ P = m ≫ k Y.obj := by
    apply Suspension.ext
    intro t
    rw [← Category.assoc,kt,moduleFrame_nat,← Category.assoc,hm,Category.assoc,kt]
  have ha : S.map (Q.map f.hom) ≫ (a Y).hom = (a X).hom ≫ Q.map (f.hom ▷ P) :=
    monoidalShift_nat G u f
  change S.map _ ≫ (a Y).hom ≫ inv (Q.map (k Y.obj)) =
    ((a X).hom ≫ inv (Q.map (k X.obj))) ≫ Q.map m
  apply (cancel_mono (Q.map (k Y.obj))).mp
  rw [Category.assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id,ha,
    Category.assoc,Category.assoc,← Q.map_comp,← w,Q.map_comp,IsIso.inv_hom_id_assoc]

include hd b v sig he hf hw hco r in
theorem tensorBoundaries :
    let S := tensorLeft (F.obj (sphere s 1))
    let B := tensorLeft (sphere s 1)
    let Q := (W A).Q
    ∃ c : S ⋙ V ≅ V ⋙ B, ∀ {X Y Z : CategoryTheory.Mod Sp A} (i : X ⟶ Y) (q : Y ⟶ Z),
      SmashSpec.cofiber i q →
      ∃ δ : Q.obj Z ⟶ S.obj (Q.obj X),
        coneTriangle B sig (V.map (Q.map i)) (V.map (Q.map q)) (V.map δ ≫ c.hom.app _) := by
  obtain ⟨D,M,_,_,hm⟩ := functorialSuspension d hd A
  obtain ⟨tau,ht⟩ := tensorComparison d hd hco he hf hw r b v s sig D
  refine compatibleBoundaries d hd hco hf hw V v _ sig _ D tau ?_ he
  intro X Y f
  exact ⟨M f.hom,(hm f.hom).2,ht f _ (hm f.hom).1⟩
end Derived

open StableModel
structure Geometry (A : Sp.{u}) [MonoidalCategory Sp.{u}] [MonObj A] where
  day : ∀ X Y : Sp.{u}, Day X Y (X ⊗ Y)
  induced : ∀ {X Y Z T : Sp.{u}} (f : X ⟶ Y) (g : Z ⟶ T),
      PushoutProductSpec.induced (day X Z) (day Y T) f g (f ⊗ₘ g)
  act : ∀ {X Y : CategoryTheory.Mod Sp A} (i : X ⟶ Y), ConeAction i

namespace Geometry
variable [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}] {A : Sp.{u}} [MonObj A]
    (G : Geometry A)
    {X Y X' Y' : CategoryTheory.Mod Sp A} (i : X ⟶ Y) (j : X' ⟶ Y')

def cone : CategoryTheory.Mod Sp A := { X := (orthData i.hom).obj, mod := (G.act i).mod }

def inc : Y ⟶ G.cone i := Mod.Hom.mk' (orthData i.hom).inc (G.act i).inc.symm

def path (t : I) : X ⟶ G.cone i :=
  Mod.Hom.mk' ((orthData i.hom).path t) ((G.act i).path t).symm

variable [ModelCategory Sp.{u}] [ModelCategory (CategoryTheory.Mod Sp A)] [MonoidalClosed Sp.{u}]
lemma ext {Z : CategoryTheory.Mod Sp A} {f g : G.cone i ⟶ Z}
    (h : G.inc i ≫ f = G.inc i ≫ g)
    (r : ∀ t, G.path i t ≫ f = G.path i t ≫ g) : f = g := by
  apply Mod.Hom.ext
  exact coneExt i.hom (congrArg (fun k => k.hom) h) (fun t => congrArg (fun k => k.hom) (r t))

variable {i j} {a : X ⟶ X'} {b : Y ⟶ Y'} (w : i ≫ b = a ≫ j)

include w in
lemma underlyingSquare : i.hom ≫ b.hom = a.hom ≫ j.hom :=
  congrArg (fun k => k.hom) w

lemma map_exists :
    ∃ m : G.cone i ⟶ G.cone j, m.hom = (orthSquare (underlyingSquare w)).map := by
  let C := orthSquare (underlyingSquare w)
  obtain ⟨u,hu⟩ := linearOfCone G.day G.induced (Z := G.cone j) (i := i) (b := G.inc i) (a := G.path i)
    (Iso.refl _) (Category.comp_id _) (fun _ => Category.comp_id _)
    C.map (b ≫ G.inc j) (fun t => a ≫ G.path j t) C.inc C.path
  exact ⟨u,hu.trans (Category.id_comp _)⟩

def map := (G.map_exists w).choose

@[reassoc] lemma inc_map : G.inc i ≫ G.map w = b ≫ G.inc j := by
  apply Mod.Hom.ext
  change (orthData i.hom).inc ≫ (G.map w).hom = _
  rw [show (G.map w).hom = _ from (G.map_exists w).choose_spec]
  exact (orthSquare (underlyingSquare w)).inc

@[reassoc] lemma path_map (t : I) : G.path i t ≫ G.map w = a ≫ G.path j t := by
  apply Mod.Hom.ext
  change (orthData i.hom).path t ≫ (G.map w).hom = _
  rw [show (G.map w).hom = _ from (G.map_exists w).choose_spec]
  exact (orthSquare (underlyingSquare w)).path t

open JointGeometry.StableExcision.Specs
def rawIso {U V : Sp.{u}} (f : U ⟶ V) :
    (restrict (orthData f).obj).obj ≅ mappingCofiber (restriction.map f).hom where
  hom := ⟨fun _ => BasedMap.id _,by
    intro n t x; refine Quot.inductionOn x ?_; rintro (_|⟨_,_⟩) <;> rfl⟩
  inv := ⟨fun _ => BasedMap.id _,by
    intro n t x; refine Quot.inductionOn x ?_; rintro (_|⟨_,_⟩) <;> rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma map_weak [Preadditive H.{u}] (ha : W A a) (hb : W A b) : W A (G.map w) := by
  let f := restriction.map i.hom
  let g := restriction.map j.hom
  have e : f.hom ≫ (restriction.map b.hom).hom = (restriction.map a.hom).hom ≫ g.hom :=
    congrArg (fun k => k.hom) (show f ≫ restriction.map b.hom = restriction.map a.hom ≫ g by
      unfold f g; rw [← restriction.map_comp,underlyingSquare w,restriction.map_comp])
  have h := Triangles.coneEquivalence (f := f) (f' := g)
    (restriction.map a.hom) (restriction.map b.hom) e ha hb
  change orthWeak (G.map w).hom
  rw [show (G.map w).hom = _ from (G.map_exists w).choose_spec]
  have he : (restriction.map (orthSquare (underlyingSquare w)).map).hom =
      (rawIso i.hom).hom ≫ cofiberMap _ _ e ≫ (rawIso j.hom).inv := by
    apply SpectrumMap.ext
    intro n x
    refine Quot.inductionOn x ?_
    rintro (_|⟨_,_⟩) <;> rfl
  intro n
  let P := stablePiFunctor n
  have : IsIso (P.map (cofiberMap _ _ e)) := h n
  change IsIso (P.map (restriction.map (orthSquare (underlyingSquare w)).map).hom)
  rw [he,Functor.map_comp,Functor.map_comp]
  infer_instance


def susp (X : CategoryTheory.Mod Sp A) : Suspension X where
  obj := G.cone (toZero X)
  base := G.inc _
  track := G.path _
  iso := Iso.refl _
  base_eq := Category.comp_id _
  track_eq _ := Category.comp_id _

def smap (a : X ⟶ X') : (G.susp X).obj ⟶ (G.susp X').obj :=
  G.map (show toZero X ≫ 𝟙 _ = a ≫ toZero X' from (moduleTerminal A).hom_ext _ _)

def bd (i : X ⟶ Y) : G.cone i ⟶ (G.susp X).obj :=
  G.map (show i ≫ toZero Y = 𝟙 _ ≫ toZero X from (moduleTerminal A).hom_ext _ _)

@[reassoc] lemma track_smap (a : X ⟶ X') (t : I) :
    (G.susp X).track t ≫ G.smap a = a ≫ (G.susp X').track t :=
  G.path_map _ t

@[reassoc] lemma inc_bd (i : X ⟶ Y) :
    G.inc i ≫ G.bd i = toZero Y ≫ (G.susp X).base := G.inc_map _

@[reassoc] lemma path_bd (i : X ⟶ Y) (t : I) :
    G.path i t ≫ G.bd i = (G.susp X).track t :=
  (G.path_map _ t).trans (Category.id_comp _)

@[reassoc] lemma map_bd : G.map w ≫ G.bd j = G.bd i ≫ G.smap a := by
  apply G.ext
  · rw [G.inc_map_assoc,G.inc_bd,G.inc_bd_assoc,← Category.assoc,
      (moduleTerminal A).hom_ext (b ≫ toZero Y') (toZero Y)]
    congr 1
    exact (moduleInitial A).hom_ext _ _
  · intro t
    rw [G.path_map_assoc,G.path_bd,G.path_bd_assoc,G.track_smap]

lemma bd_value (i : X ⟶ Y) :
    restriction.map (G.bd i).hom ≫ boundary (toZero X).hom = boundary i.hom := by
  unfold bd map
  rw [Exists.choose_spec (G.map_exists (show i ≫ toZero Y = 𝟙 X ≫ toZero X from (moduleTerminal A).hom_ext _ _))]
  apply ObjectProperty.hom_ext _
  apply SpectrumMap.ext
  intro n x
  let C := orthSquare (underlyingSquare (show i ≫ toZero Y = 𝟙 _ ≫ toZero X from (moduleTerminal A).hom_ext _ _))
  change (boundary (toZero X).hom).hom.level n (C.map.level n x) = (boundary i.hom).hom.level n x
  rw [boundaryValue,boundaryValue]
  refine Quot.inductionOn x ?_
  rintro (_|⟨_,_⟩) <;> rfl

lemma collapse_exists (i : X ⟶ Y) :
    ∃ k : G.cone (G.inc i) ⟶ (G.susp X).obj,
      G.inc (G.inc i) ≫ k = G.bd i ∧
      ∀ t, G.path (G.inc i) t ≫ k = toZero Y ≫ (G.susp X).base := by
  let z := toZero Y ≫ (G.susp X).base
  have hz : family orth (fun _ : I => z.hom) :=
    fun n => (z.hom.level n).hom.continuous.comp continuous_fst
  obtain ⟨k,hk,ht⟩ := coneDesc (G.inc i).hom (G.bd i).hom _ hz
    (congrArg (fun m => m.hom) (G.inc_bd i).symm) (by
      intro n x
      change (G.susp X).base.hom.level n ((toZero Y).hom.level n x) = _
      rw [pointInitial initialIsInitial n ((toZero Y).hom.level n x)]
      exact ((G.susp X).base.hom.level n).point_eq)
  obtain ⟨m,hm⟩ := linearOfCone G.day G.induced (Z := (G.susp X).obj) (i := G.inc i) (b := G.inc (G.inc i))
    (a := G.path (G.inc i)) (Iso.refl _) (Category.comp_id _) (fun _ => Category.comp_id _)
    k (G.bd i) (fun _ => z) hk ht
  rw [Iso.refl_hom,Category.id_comp] at hm
  refine ⟨m,Mod.Hom.ext ?_,fun t => Mod.Hom.ext ?_⟩
  · change _ ≫ m.hom = _
    rw [hm]
    exact hk
  · change _ ≫ m.hom = _
    rw [hm]
    exact ht t

def collapse (i : X ⟶ Y) := (G.collapse_exists i).choose

@[reassoc] lemma inc_collapse (i : X ⟶ Y) :
    G.inc (G.inc i) ≫ G.collapse i = G.bd i := (G.collapse_exists i).choose_spec.1

@[reassoc] lemma path_collapse (i : X ⟶ Y) (t : I) :
    G.path (G.inc i) t ≫ G.collapse i = toZero Y ≫ (G.susp X).base :=
  (G.collapse_exists i).choose_spec.2 t

@[reassoc] lemma map_collapse :
    G.map (G.inc_map w) ≫ G.collapse j = G.collapse i ≫ G.smap a := by
  apply G.ext
  · rw [G.inc_map_assoc,G.inc_collapse,G.inc_collapse_assoc,G.map_bd]
  · intro t
    rw [G.path_map_assoc,G.path_collapse,G.path_collapse_assoc,← Category.assoc,
      (moduleTerminal A).hom_ext (b ≫ toZero Y') (toZero Y)]
    congr 1
    exact (moduleInitial A).hom_ext _ _

open JointGeometry.StableExcision
def doubleIso (i : X ⟶ Y) :
    (restrict (G.cone (G.inc i)).X).obj ≅
      mappingCofiber (cofiberInclusion (restriction.map i.hom).hom) where
  hom := ⟨fun _ => BasedMap.id _,by
    intro n t x
    refine Quot.inductionOn x ?_
    rintro (y|⟨_,_⟩)
    · refine Quot.inductionOn y ?_
      rintro (_|⟨_,_⟩) <;> rfl
    · rfl⟩
  inv := ⟨fun _ => BasedMap.id _,by
    intro n t x
    refine Quot.inductionOn x ?_
    rintro (y|⟨_,_⟩)
    · refine Quot.inductionOn y ?_
      rintro (_|⟨_,_⟩) <;> rfl
    · rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma collapse_weak (i : X ⟶ Y) : W A (G.collapse i) := by
  let r := suspensionIso initialIsInitial (toZero X).hom
  let f := (restriction.map i.hom).hom
  have h : (restriction.map (G.collapse i).hom).hom ≫ r.hom.hom =
      (G.doubleIso i).hom ≫ cofiberOfInclusion f := by
    apply SpectrumMap.ext
    intro n x
    refine Quot.inductionOn x ?_
    rintro (y|⟨t,z⟩)
    · have e : restriction.map (G.inc (G.inc i)).hom ≫ restriction.map (G.collapse i).hom ≫
          r.hom = boundary i.hom := by
        rw [← restriction.map_comp_assoc]
        change restriction.map (G.inc (G.inc i) ≫ G.collapse i).hom ≫ _ = _
        rw [G.inc_collapse]
        exact G.bd_value i
      exact (congrArg (fun m => m.hom.level n y) e).trans (boundaryValue _ _ _)
    · have e : (G.path (G.inc i) t).hom ≫ (G.collapse i).hom =
          (toZero Y ≫ (G.susp X).base).hom :=
        congrArg (fun m => m.hom) (G.path_collapse i t)
      change r.hom.hom.level n (((G.path (G.inc i) t).hom ≫ (G.collapse i).hom).level n z) = _
      rw [e]
      change r.hom.hom.level n ((G.susp X).base.hom.level n ((toZero Y).hom.level n z)) = _
      rw [pointInitial initialIsInitial n ((toZero Y).hom.level n z)]
      exact (congrArg (fun v => r.hom.hom.level n v) ((G.susp X).base.hom.level n).point_eq).trans
        (r.hom.hom.level n).point_eq
  let e : (restrict (G.susp X).obj.X).obj ≅ (convenientSuspension (restrict X.X)).obj :=
    { hom := r.hom.hom
      inv := r.inv.hom
      hom_inv_id := congrArg (fun k => k.hom) r.hom_inv_id
      inv_hom_id := congrArg (fun k => k.hom) r.inv_hom_id }
  have he : (restriction.map (G.collapse i).hom).hom =
      (G.doubleIso i).hom ≫ cofiberOfInclusion f ≫ e.inv := by
    rw [← Category.assoc,← h]
    change _ = (_ ≫ e.hom) ≫ e.inv
    rw [Category.assoc,e.hom_inv_id,Category.comp_id]
  intro n
  let P := stablePiFunctor n
  have : IsIso (P.map (cofiberOfInclusion f)) := cofiberOfInclusion_stableEquivalence f n
  change IsIso (P.map (restriction.map (G.collapse i).hom).hom)
  rw [he,Functor.map_comp,Functor.map_comp]
  infer_instance

variable [Preadditive H.{u}] [Preadditive (W A).Localization]
  (he : weakEquivalences Sp.{u} = orthWeak)
  (hc : cofibrations Sp.{u} = cof orth)
  (hf : ∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), Fibration p ↔ Fibration p.hom)
  (hw : ∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), WeakEquivalence p ↔ WeakEquivalence p.hom)

include he hw in
lemma weak {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y) [WeakEquivalence p] : W A p := by
  change orthWeak p.hom
  rw [← he]
  exact (weakEquivalence_iff _).mp ((hw p).mp inferInstance)

include he hc hf hw in
lemma firstOut (i : X ⟶ Y) (T : (W A).Localization) :
    let Q := (W A).Q
    Function.Exact (fun a : Q.obj (G.cone i) ⟶ T => Q.map (G.inc i) ≫ a)
      (fun b : Q.obj Y ⟶ T => Q.map i ≫ b) := by
  intro Q
  obtain ⟨D,hD,p,_,hp⟩ := CofibrantObject.HoCat.exists_resolution X
  let F := MorphismProperty.factorizationData (cofibrations _) (trivialFibrations _) (p ≫ i)
  let q := pushout.inl F.i (toZero D)
  have h : SmashSpec.cofiber F.i q :=
    ⟨hD,inferInstance,_,moduleInitial A,toZero D,_,IsPushout.of_hasPushout _ _⟩
  obtain ⟨u,hu,wu⟩ := moduleQuotient G.day G.induced hc hf hw F.i q h
    (b := G.inc F.i) (a := G.path F.i) (Iso.refl _) (Category.comp_id _) (fun _ => Category.comp_id _)
  have a : W A p := weak he hw p
  have b : W A F.p := weak he hw F.p
  have : IsIso (Q.map p) := (W A).Q_inverts _ a
  have : IsIso (Q.map F.p) := (W A).Q_inverts _ b
  have : IsIso (Q.map u) := (W A).Q_inverts _ wu
  have : IsIso (Q.map (G.map F.fac)) := (W A).Q_inverts _ (G.map_weak F.fac a b)
  refine Triangles.transportOut (f := Q.map F.i) (g := Q.map q) (asIso (Q.map p))
    (asIso (Q.map F.p)) ((asIso (Q.map u)).symm ≪≫ asIso (Q.map (G.map F.fac)))
    ?_ ?_ T (moduleCofiberOut he A hw F.i q h T)
  · change Q.map _ ≫ Q.map _ = Q.map _ ≫ Q.map _
    rw [← Q.map_comp,F.fac,Q.map_comp]
  · change Q.map q ≫ inv (Q.map u) ≫ Q.map (G.map F.fac) = Q.map F.p ≫ Q.map (G.inc i)
    rw [← hu,Q.map_comp,Category.assoc,IsIso.hom_inv_id_assoc,← Q.map_comp,G.inc_map,Q.map_comp]

include he hc hf hw in
lemma secondOut (i : X ⟶ Y) (T : (W A).Localization) :
    let Q := (W A).Q
    Function.Exact (fun a : Q.obj (G.susp X).obj ⟶ T => Q.map (G.bd i) ≫ a)
      (fun b : Q.obj (G.cone i) ⟶ T => Q.map (G.inc i) ≫ b) := by
  intro Q
  have : IsIso (Q.map (G.collapse i)) := (W A).Q_inverts _ (G.collapse_weak i)
  refine Triangles.transportOut (f := Q.map (G.inc i)) (g := Q.map (G.inc (G.inc i)))
    (Iso.refl _) (Iso.refl _) (asIso (Q.map (G.collapse i))) ?_ ?_ T
    (G.firstOut he hc hf hw (G.inc i) T)
  · simp
  · change Q.map _ ≫ Q.map (G.collapse i) = 𝟙 _ ≫ Q.map _
    rw [← Q.map_comp,G.inc_collapse,Category.id_comp]

include he hw in
lemma weak' {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y) (h : W A p) : WeakEquivalence p := by
  rw [hw,weakEquivalence_iff,he]
  exact h

include he hc hf hw in
lemma contract (X : CategoryTheory.Mod Sp A) : W A (toZero (G.cone (𝟙 X))) := by
  obtain ⟨D,hD,p,_,hp⟩ := CofibrantObject.HoCat.exists_resolution X
  have h : SmashSpec.cofiber (𝟙 D) (toZero D) :=
    ⟨hD,inferInstance,_,moduleInitial A,toZero D,_,IsPushout.id_horiz _⟩
  obtain ⟨u,_,wu⟩ := moduleQuotient G.day G.induced hc hf hw _ _ h
    (b := G.inc (𝟙 D)) (a := G.path (𝟙 D)) (Iso.refl _) (Category.comp_id _) (fun _ => Category.comp_id _)
  have e : 𝟙 D ≫ p = p ≫ 𝟙 X := by simp
  have := weak' he hw u wu
  have := weak' he hw _ (G.map_weak e (weak he hw p) (weak he hw p))
  have := weakEquivalence_of_precomp_of_fac
    (show G.map e ≫ toZero (G.cone (𝟙 X)) = u from (moduleTerminal A).hom_ext _ _)
  exact weak he hw _

lemma smap_id (X : CategoryTheory.Mod Sp A) : G.smap (𝟙 X) = 𝟙 _ := by
  apply Suspension.ext
  intro t
  rw [G.track_smap,Category.id_comp,Category.comp_id]

include he hc hf hw in
lemma rotation (i : X ⟶ Y) :
    let Q := (W A).Q
    ∃ e : Q.obj (G.susp Y).obj ≅ Q.obj (G.susp Y).obj,
      Q.map (G.bd (G.inc i)) = Q.map (G.collapse i) ≫ Q.map (G.smap i) ≫ e.hom := by
  intro Q
  let j := 𝟙 Y
  have s : i ≫ 𝟙 Y = i ≫ j := rfl
  have a : G.map (G.inc_map s) ≫ G.bd (G.inc j) = G.bd (G.inc i) := by
    rw [G.map_bd,G.smap_id,Category.comp_id]
  have k : IsIso (Q.map (G.collapse j)) := (W A).Q_inverts _ (G.collapse_weak j)
  have l : IsIso (Q.map (G.bd (G.inc j))) := (W A).Q_inverts _
    (G.map_weak (show G.inc j ≫ toZero _ = 𝟙 Y ≫ toZero Y from (moduleTerminal A).hom_ext _ _) (weak he hw (𝟙 Y)) (G.contract he hc hf hw Y))
  refine ⟨(asIso (Q.map (G.collapse j))).symm ≪≫ asIso (Q.map (G.bd (G.inc j))),?_⟩
  change _ = _ ≫ _ ≫ inv (Q.map (G.collapse j)) ≫ Q.map (G.bd (G.inc j))
  rw [← Category.assoc,← Q.map_comp,← G.map_collapse s,Q.map_comp,Category.assoc,
    IsIso.hom_inv_id_assoc,← Q.map_comp,a]

include he hc hf hw in
lemma thirdOut (i : X ⟶ Y) (T : (W A).Localization) :
    let Q := (W A).Q
    Function.Exact (fun a : Q.obj (G.susp Y).obj ⟶ T => Q.map (G.smap i) ≫ a)
      (fun b : Q.obj (G.susp X).obj ⟶ T => Q.map (G.bd i) ≫ b) := by
  intro Q
  obtain ⟨e,h⟩ := G.rotation he hc hf hw i
  have : IsIso (Q.map (G.collapse i)) := (W A).Q_inverts _ (G.collapse_weak i)
  refine Triangles.transportOut (f := Q.map (G.inc (G.inc i))) (g := Q.map (G.bd (G.inc i)))
    (Iso.refl _) (asIso (Q.map (G.collapse i))) e.symm ?_ ?_ T
    (G.secondOut he hc hf hw (G.inc i) T)
  · change Q.map _ ≫ Q.map (G.collapse i) = 𝟙 _ ≫ Q.map _
    rw [← Q.map_comp,G.inc_collapse,Category.id_comp]
  · change Q.map _ ≫ e.inv = Q.map _ ≫ Q.map _
    rw [h,Category.assoc,Category.assoc,e.hom_inv_id,Category.comp_id]

lemma smap_comp {Z : CategoryTheory.Mod Sp A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    G.smap (f ≫ g) = G.smap f ≫ G.smap g := by
  apply Suspension.ext
  intro t
  rw [G.track_smap,G.track_smap_assoc,G.track_smap,Category.assoc]

variable (S : (W A).Localization ⥤ (W A).Localization)
open CofibrantObject.HoCat in
include he hw in
lemma extendShift (t : ∀ X : CofibrantObject (CategoryTheory.Mod Sp A),
    S.obj ((W A).Q.obj X.obj) ≅ (W A).Q.obj (G.susp X.obj).obj)
    (ht : ∀ {X Y : CofibrantObject (CategoryTheory.Mod Sp A)} (f : X ⟶ Y),
      S.map ((W A).Q.map f.hom) ≫ (t Y).hom = (t X).hom ≫ (W A).Q.map (G.smap f.hom)) :
    let Q := (W A).Q
    ∃ e : ∀ X : CategoryTheory.Mod Sp A, S.obj (Q.obj X) ≅ Q.obj (G.susp X).obj,
      ∀ {X Y} (i : X ⟶ Y), S.map (Q.map i) ≫ (e Y).hom = (e X).hom ≫ Q.map (G.smap i) := by
  intro Q
  let D (X : CategoryTheory.Mod Sp A) := CofibrantObject.mk (resolutionObj X)
  have hp (X : CategoryTheory.Mod Sp A) : IsIso (Q.map (pResolutionObj X)) :=
    (W A).Q_inverts _ (weak he hw _)
  have hs (X : CategoryTheory.Mod Sp A) : IsIso (Q.map (G.smap (pResolutionObj X))) :=
    (W A).Q_inverts _ (G.map_weak (show toZero (resolutionObj X) ≫ 𝟙 _ =
      pResolutionObj X ≫ toZero X from (moduleTerminal A).hom_ext _ _)
      (weak he hw _) (weak he hw _))
  refine ⟨fun X => (asIso (S.map (Q.map (pResolutionObj X)))).symm ≪≫ t (D X) ≪≫
    asIso (Q.map (G.smap (pResolutionObj X))),?_⟩
  intro X Y i
  have h : S.map (Q.map (resolutionMap i)) ≫ (t (D Y)).hom =
      (t (D X)).hom ≫ Q.map (G.smap (resolutionMap i)) :=
    ht (X := D X) (Y := D Y) (CofibrantObject.homMk (resolutionMap i))
  change S.map _ ≫ inv (S.map (Q.map (pResolutionObj Y))) ≫ (t (D Y)).hom ≫
      Q.map (G.smap (pResolutionObj Y)) =
    (inv (S.map (Q.map (pResolutionObj X))) ≫ (t (D X)).hom ≫
      Q.map (G.smap (pResolutionObj X))) ≫ _
  apply (cancel_epi (S.map (Q.map (pResolutionObj X)))).mp
  rw [← S.map_comp_assoc,← Q.map_comp,← resolutionMap_fac,Q.map_comp,S.map_comp,
    Category.assoc,IsIso.hom_inv_id_assoc,← Category.assoc,h,Category.assoc,
    ← Q.map_comp,← G.smap_comp,resolutionMap_fac,G.smap_comp,Q.map_comp]
  simp only [Category.assoc,IsIso.hom_inv_id_assoc]

include he hc hf hw in
lemma rotationSource (i : X ⟶ Y) :
    let Q := (W A).Q
    ∃ e : Q.obj (G.susp X).obj ≅ Q.obj (G.cone (G.inc i)),
      e.hom ≫ Q.map (G.bd (G.inc i)) = Q.map (G.smap i) := by
  intro Q
  let j := 𝟙 X
  have s : j ≫ i = 𝟙 X ≫ i := rfl
  have a : G.map (G.inc_map s) ≫ G.collapse i = G.collapse j := by
    rw [G.map_collapse,G.smap_id,Category.comp_id]
  have k : IsIso (Q.map (G.collapse i)) := (W A).Q_inverts _ (G.collapse_weak i)
  have k' : IsIso (Q.map (G.collapse j)) := (W A).Q_inverts _ (G.collapse_weak j)
  have m : IsIso (Q.map (G.map (G.inc_map s))) := by
    have e : Q.map (G.map (G.inc_map s)) = Q.map (G.collapse j) ≫ inv (Q.map (G.collapse i)) := by
      rw [← a,Q.map_comp,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
    rw [e]
    infer_instance
  have l : IsIso (Q.map (G.bd (G.inc j))) := (W A).Q_inverts _
    (G.map_weak (show G.inc j ≫ toZero _ = 𝟙 X ≫ toZero X from (moduleTerminal A).hom_ext _ _)
      (weak he hw (𝟙 X)) (G.contract he hc hf hw X))
  refine ⟨(asIso (Q.map (G.bd (G.inc j)))).symm ≪≫ asIso (Q.map (G.map (G.inc_map s))),?_⟩
  change (inv (Q.map (G.bd (G.inc j))) ≫ Q.map _) ≫ _ = _
  rw [Category.assoc,← Q.map_comp,G.map_bd,Q.map_comp,IsIso.inv_hom_id_assoc]

variable (e : ∀ X : CategoryTheory.Mod Sp A, S.obj ((W A).Q.obj X) ≅ (W A).Q.obj (G.susp X).obj)
  (nat : ∀ {X Y} (i : X ⟶ Y),
    S.map ((W A).Q.map i) ≫ (e Y).hom = (e X).hom ≫ (W A).Q.map (G.smap i))

include he hw in
lemma strictLift [IsFibrant Y] {D : CategoryTheory.Mod Sp A} [IsCofibrant D]
    (i : X ⟶ Y) (k : D ⟶ X) (h : (W A).Q.map k ≫ (W A).Q.map i = 0) :
    let Q := (W A).Q
    ∃ l, l ≫ Q.map (G.bd i) = Q.map (G.smap k) := by
  intro Q
  have := FreeComparison.moduleLocalization he A hw
  have z := localizedZero Q _ (moduleInitial A) (moduleTerminal A)
  let F := MorphismProperty.factorizationData (cofibrations _) (trivialFibrations _) (toZero D)
  let y := F.p ≫ (moduleInitial A).to Y
  have rel : LeftHomotopyRel (F.i ≫ y) (k ≫ i) := by
    rw [LeftHomotopyRel.iff_map_eq Q,Q.map_comp,Q.map_comp k,h]
    unfold y
    rw [Q.map_comp,z.eq_of_src (Q.map ((moduleInitial A).to Y)) 0,comp_zero,comp_zero]
  obtain ⟨P,_⟩ := PathObject.exists_very_good Y
  let H := rel.rightHomotopy P
  have sq : CommSq H.h F.i P.p₀ y := ⟨H.h₀⟩
  have a : F.i ≫ sq.lift ≫ P.p₁ = k ≫ i := by rw [← Category.assoc,sq.fac_left,H.h₁]
  have t : W A (toZero F.Z) := by
    rw [(moduleTerminal A).hom_ext (toZero F.Z) F.p]
    exact weak he hw _
  have : IsIso (Q.map (G.bd F.i)) := (W A).Q_inverts _
    (G.map_weak (show F.i ≫ toZero F.Z = 𝟙 D ≫ toZero D from (moduleTerminal A).hom_ext _ _)
      (weak he hw _) t)
  refine ⟨inv (Q.map (G.bd F.i)) ≫ Q.map (G.map a),?_⟩
  rw [Category.assoc,← Q.map_comp,G.map_bd,Q.map_comp,IsIso.inv_hom_id_assoc]

open FibrantObject.HoCat in
include he hw nat in
lemma shiftedLift (i : X ⟶ Y) {T : (W A).Localization}
    (k : T ⟶ (W A).Q.obj X) (h : k ≫ (W A).Q.map i = 0) :
    let Q := (W A).Q
    ∃ l, l ≫ Q.map (G.bd i) = S.map k ≫ (e X).hom := by
  intro Q
  have := FreeComparison.moduleLocalization he A hw
  let J := CofibrantObject.ι ⋙ Q
  let := Localization.essSurj J (weakEquivalences (CofibrantObject _))
  let D := J.objPreimage T
  let r : Q.obj D.obj ≅ T := J.objObjPreimageIso T
  let p := iResolutionObj X
  let q := iResolutionObj Y
  let j := resolutionMap i
  have s : i ≫ q = p ≫ j := (resolutionMap_fac i).symm
  obtain ⟨m,hm⟩ := map_surjective_of_isLocalization Q D.obj (resolutionObj X)
    (r.hom ≫ k ≫ Q.map p)
  have w : Q.map m ≫ Q.map j = 0 := by
    rw [hm,Category.assoc,Category.assoc,← Q.map_comp,← s,Q.map_comp,
      ← Category.assoc k,h,zero_comp,comp_zero]
  obtain ⟨l,hl⟩ := G.strictLift he hw j m w
  have : IsIso (Q.map (G.map s)) := (W A).Q_inverts _
    (G.map_weak s (weak he hw p) (weak he hw q))
  have : IsIso (Q.map (G.smap p)) := (W A).Q_inverts _
    (G.map_weak (show toZero X ≫ 𝟙 _ = p ≫ toZero _ from (moduleTerminal A).hom_ext _ _)
      (weak he hw p) (weak he hw _))
  refine ⟨S.map r.inv ≫ (e D.obj).hom ≫ l ≫ inv (Q.map (G.map s)),?_⟩
  apply (cancel_mono (Q.map (G.smap p))).mp
  simp only [Category.assoc]
  rw [← Q.map_comp,← G.map_bd s,Q.map_comp,IsIso.inv_hom_id_assoc,hl,
    ← nat m,hm,← S.map_comp_assoc,r.inv_hom_id_assoc,S.map_comp,Category.assoc,nat p]

variable [S.IsEquivalence] [S.Additive]

include he hc hf hw nat in
lemma thirdIn (i : X ⟶ Y) (T : (W A).Localization) :
    let Q := (W A).Q
    Function.Exact (fun a : T ⟶ Q.obj (G.cone i) => a ≫ Q.map (G.bd i))
      (fun b : T ⟶ Q.obj (G.susp X).obj => b ≫ Q.map (G.smap i)) := by
  intro Q b
  change b ≫ Q.map (G.smap i) = 0 ↔ ∃ a, a ≫ Q.map (G.bd i) = b
  constructor
  · intro h
    let r := S.objObjPreimageIso T
    obtain ⟨k,hk⟩ := S.map_surjective (r.hom ≫ b ≫ (e X).inv)
    have a : S.map k ≫ (e X).hom = r.hom ≫ b := by
      rw [hk,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    have w : k ≫ Q.map i = 0 := by
      apply S.map_injective
      apply (cancel_mono (e Y).hom).mp
      rw [S.map_comp,S.map_zero,zero_comp,Category.assoc,nat,← Category.assoc,a,
        Category.assoc,h,comp_zero]
    obtain ⟨l,hl⟩ := G.shiftedLift he hw S e nat i k w
    exact ⟨r.inv ≫ l,by rw [Category.assoc,hl,a,Iso.inv_hom_id_assoc]⟩
  · rintro ⟨a,rfl⟩
    have z : Q.map (G.bd i) ≫ Q.map (G.smap i) = 0 :=
      (G.thirdOut he hc hf hw i _ _).mpr ⟨𝟙 _,Category.comp_id _⟩
    rw [Category.assoc,z,comp_zero]

include he hc hf hw nat in
lemma firstIn (i : X ⟶ Y) (T : (W A).Localization) :
    let Q := (W A).Q
    Function.Exact (fun a : T ⟶ Q.obj X => a ≫ Q.map i)
      (fun b : T ⟶ Q.obj Y => b ≫ Q.map (G.inc i)) := by
  intro Q b
  change b ≫ Q.map (G.inc i) = 0 ↔ ∃ a, a ≫ Q.map i = b
  constructor
  · intro h
    have w : (S.map b ≫ (e Y).hom) ≫ Q.map (G.smap (G.inc i)) = 0 := by
      rw [Category.assoc,← nat,← Category.assoc,← S.map_comp,h,S.map_zero,zero_comp]
    obtain ⟨l,hl⟩ := (G.thirdIn he hc hf hw S e nat (G.inc i) _ _).mp w
    obtain ⟨r,hr⟩ := G.rotationSource he hc hf hw i
    change l ≫ Q.map (G.bd (G.inc i)) = S.map b ≫ (e Y).hom at hl
    obtain ⟨a,ha⟩ := S.map_surjective (l ≫ r.inv ≫ (e X).inv)
    refine ⟨a,S.map_injective ((cancel_mono (e Y).hom).mp ?_)⟩
    rw [S.map_comp,ha,Category.assoc,← hl]
    rw [nat,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,← hr,Iso.inv_hom_id_assoc]
  · rintro ⟨a,rfl⟩
    have z : Q.map i ≫ Q.map (G.inc i) = 0 :=
      (G.firstOut he hc hf hw i _ _).mpr ⟨𝟙 _,Category.comp_id _⟩
    rw [Category.assoc,z,comp_zero]

include he hc hf hw nat in
lemma secondIn (i : X ⟶ Y) (T : (W A).Localization) :
    let Q := (W A).Q
    Function.Exact (fun a : T ⟶ Q.obj Y => a ≫ Q.map (G.inc i))
      (fun b : T ⟶ Q.obj (G.cone i) => b ≫ Q.map (G.bd i)) := by
  intro Q b
  change b ≫ Q.map (G.bd i) = 0 ↔ _
  rw [← G.inc_collapse i,Q.map_comp,← Category.assoc]
  have : IsIso (Q.map (G.collapse i)) := (W A).Q_inverts _ (G.collapse_weak i)
  have h0 : (0 : T ⟶ Q.obj (G.cone (G.inc i))) ≫ Q.map (G.collapse i) = 0 := zero_comp
  rw [← h0,cancel_mono]
  exact G.firstIn he hc hf hw S e nat (G.inc i) T b

section
variable {C : Type v} [Category.{w} C] [Preadditive C]
  {U V Z U' V' Z' : C} {f : U ⟶ V} {g : V ⟶ Z} {f' : U' ⟶ V'} {g' : V' ⟶ Z'}

lemma moveAdjacent (a : U ≅ U') (b : V ≅ V') (c : Z ≅ Z')
    (u : f ≫ b.hom = a.hom ≫ f') (v : g ≫ c.hom = b.hom ≫ g')
    (h : adjacent f g) : adjacent f' g' := by
  intro T
  refine ⟨Triangles.transportOut a b c u v T (h T).1,?_⟩
  intro y
  change y ≫ g' = 0 ↔ ∃ x, x ≫ f' = y
  constructor
  · intro hy
    have w : (y ≫ b.inv) ≫ g = 0 := by
      apply (cancel_mono c.hom).mp
      rw [Category.assoc,Category.assoc,v,Iso.inv_hom_id_assoc,hy,zero_comp]
    obtain ⟨x,hx⟩ := ((h T).2 _).mp w
    change x ≫ f = y ≫ b.inv at hx
    exact ⟨x ≫ a.hom,by rw [Category.assoc,← u,← Category.assoc,hx,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]⟩
  · rintro ⟨x,rfl⟩
    have z : f ≫ g = 0 := ((h U).2 f).mpr ⟨𝟙 _,Category.id_comp _⟩
    have z' : f' ≫ g' = 0 := by
      apply (cancel_epi a.hom).mp
      rw [← Category.assoc,← u,Category.assoc,← v,← Category.assoc,z,zero_comp,comp_zero]
    rw [Category.assoc,z',comp_zero]
end

include he hc hf hw nat in
lemma triangleOfCone {Z : CategoryTheory.Mod Sp A} (i : X ⟶ Y) (q : Y ⟶ Z)
    (u : G.cone i ⟶ Z) (hu : G.inc i ≫ u = q) (wu : W A u) :
    let Q := (W A).Q
    letI : IsIso (Q.map u) := (W A).Q_inverts _ wu
    triangle S (Q.map i) (Q.map q) (inv (Q.map u) ≫ Q.map (G.bd i) ≫ (e X).inv) := by
  intro Q
  have : IsIso (Q.map u) := (W A).Q_inverts _ wu
  have a : adjacent (Q.map i) (Q.map (G.inc i)) :=
    fun T => ⟨G.firstOut he hc hf hw i T,G.firstIn he hc hf hw S e nat i T⟩
  have b : adjacent (Q.map (G.inc i)) (Q.map (G.bd i)) :=
    fun T => ⟨G.secondOut he hc hf hw i T,G.secondIn he hc hf hw S e nat i T⟩
  have c : adjacent (Q.map (G.bd i)) (Q.map (G.smap i)) :=
    fun T => ⟨G.thirdOut he hc hf hw i T,G.thirdIn he hc hf hw S e nat i T⟩
  let k := asIso (Q.map u)
  have l : Q.map (G.inc i) ≫ k.hom = Q.map q := by rw [← hu,Q.map_comp]; rfl
  have m : Q.map (G.bd i) ≫ (e X).inv =
      k.hom ≫ inv (Q.map u) ≫ Q.map (G.bd i) ≫ (e X).inv :=
    (IsIso.hom_inv_id_assoc _ _).symm
  refine ⟨moveAdjacent (Iso.refl _) (Iso.refl _) k (by simp) (by simp only [Iso.refl_hom,Category.id_comp]; exact l) a,
    moveAdjacent (Iso.refl _) k (e X).symm (by simp only [Iso.refl_hom,Category.id_comp]; exact l) m b,
    moveAdjacent k (e X).symm (e Y).symm m ?_ c⟩
  change Q.map _ ≫ (e Y).inv = (e X).inv ≫ S.map _
  apply (cancel_epi (e X).hom).mp
  rw [Iso.hom_inv_id_assoc,← Category.assoc,← nat,Category.assoc,Iso.hom_inv_id,Category.comp_id]

variable (V : (W A).Localization ⥤ H.{u})
  (v : (W A).Q ⋙ V ≅ U A ⋙ ModuleStabilitySpec.underlying)
  (B : H.{u} ⥤ H.{u}) (sig : suspensionFunctor ⋙ L ≅ L ⋙ B)

include he hc hf hw nat v in
theorem compatible :
    let Q := (W A).Q
    ∃ c : S ⋙ V ≅ V ⋙ B, ∀ {X Y Z : CategoryTheory.Mod Sp A} (i : X ⟶ Y) (q : Y ⟶ Z),
      SmashSpec.cofiber i q →
      ∃ δ, triangle S (Q.map i) (Q.map q) δ ∧
        coneTriangle B sig (V.map (Q.map i)) (V.map (Q.map q)) (V.map δ ≫ c.hom.app _) := by
  intro Q
  have := FreeComparison.moduleLocalization he A hw
  let P := CofibrantObject.ι ⋙ Q
  let t := fun X : CofibrantObject (CategoryTheory.Mod Sp A) => e X.obj
  have ht {X Y : CofibrantObject (CategoryTheory.Mod Sp A)} (f : X ⟶ Y) :
      ∃ m : (G.susp X.obj).obj ⟶ (G.susp Y.obj).obj,
        restriction.map m.hom ≫ (G.susp Y.obj).compare.hom =
          (G.susp X.obj).compare.hom ≫ convenientSuspendedMap (restriction.map f.hom.hom) ∧
        S.map (Q.map f.hom) ≫ (t Y).hom = (t X).hom ≫ Q.map m := by
    obtain ⟨m,hm,h⟩ := Suspension.mapExists G.day G.induced (G.susp X.obj) (G.susp Y.obj) f.hom
    have a : m = G.smap f.hom := Suspension.ext _ (fun r => (hm r).trans (G.track_smap f.hom r).symm)
    exact ⟨m,h,by rw [a]; exact nat _⟩
  obtain ⟨c,hc₁⟩ := extendIso P (weakEquivalences _) (S ⋙ V) (V ⋙ B)
    (shifted V v B sig S G.susp t) (fun f => shifted_naturality V v B sig S G.susp t ht f)
  refine ⟨c,?_⟩
  intro X Y Z i q h
  let T : CofibrantObject (CategoryTheory.Mod Sp A) := ⟨X,h.1⟩
  obtain ⟨u,hu,wu⟩ := moduleQuotient G.day G.induced hc hf hw i q h
    (b := G.inc i) (a := G.path i) (Iso.refl _) (Category.comp_id _) (fun _ => Category.comp_id _)
  have : IsIso (Q.map u) := (W A).Q_inverts _ wu
  let k := asIso (Q.map u)
  let R := coneIso i.hom
  let D := G.susp X
  let a := V.mapIso k.symm ≪≫ v.app (G.cone i) ≪≫ L.mapIso R
  refine ⟨k.inv ≫ Q.map (G.bd i) ≫ (e X).inv,
    G.triangleOfCone he hc hf hw S e nat i q u hu wu,restrict X.X,restrict Y.X,
    restriction.map i.hom,v.app X,v.app Y,a,v.hom.naturality i,?_,?_⟩
  · have eq : V.map (Q.map (G.inc i)) ≫ v.hom.app (G.cone i) =
        v.hom.app Y ≫ L.map (restriction.map (G.inc i).hom) := v.hom.naturality _
    change V.map (Q.map q) ≫ V.map k.inv ≫ v.hom.app (G.cone i) ≫ L.map R.hom = _
    rw [← hu,Q.map_comp,V.map_comp,Category.assoc]
    change _ ≫ V.map k.hom ≫ _ = _
    rw [← V.map_comp_assoc k.hom k.inv,Iso.hom_inv_id,V.map_id,Category.id_comp,
      ← Category.assoc,eq,Category.assoc,← L.map_comp]
    rfl
  · have eq : V.map (Q.map (G.bd i)) ≫ v.hom.app D.obj =
        v.hom.app (G.cone i) ≫ L.map (restriction.map (G.bd i).hom) := v.hom.naturality _
    have w : restriction.map (G.bd i).hom ≫ D.compare.hom =
        R.hom ≫ convenientBoundary (restriction.map i.hom) := by
      change _ ≫ restriction.map (𝟙 _) ≫ boundary (toZero X).hom = _
      rw [restriction.map_id,Category.id_comp]
      exact G.bd_value i
    rw [show c.hom.app (Q.obj X) = (shifted V v B sig S G.susp t T).hom from hc₁ T]
    change (V.map (k.inv ≫ Q.map (G.bd i) ≫ (e X).inv) ≫ V.map (e X).hom ≫ v.hom.app D.obj ≫
      L.map D.compare.hom ≫ sig.hom.app (restrict X.X) ≫ B.map (v.inv.app X)) ≫ B.map (v.hom.app X) =
      (V.map k.inv ≫ v.hom.app (G.cone i) ≫ L.map R.hom) ≫ _
    rw [V.map_comp,V.map_comp]
    simp only [Category.assoc,← V.map_comp_assoc (e X).inv,Iso.inv_hom_id,V.map_id,
      Category.id_comp,← B.map_comp,Iso.inv_hom_id_app]
    erw [B.map_id,Category.comp_id]
    rw [← Category.assoc (V.map (Q.map (G.bd i))),eq,Category.assoc,
      ← L.map_comp_assoc,w,L.map_comp,Category.assoc]
end Geometry

theorem cofibers : ModuleCofiberTrianglesSpec.Expected.cofibers.{u} := by
  intro m t b cl co d s₀ h₀ h₁ hd he hc A ma ca mc hf hw tm bm cm rel
    tl bl br F V adj v ph pl av s hs th bh ch bf unit B S eb es sig c add
  obtain ⟨r⟩ := rel
  obtain ⟨sig⟩ := sig
  let G : Geometry A := ⟨d,hd,fun i => (coneAction d hd i).some⟩
  obtain ⟨tau,ht⟩ := tensorComparison d hd hc he hf hw r adj v s sig G.susp
  obtain ⟨e,nat⟩ := G.extendShift he hw S tau (fun f => ht f _ (G.track_smap f.hom))
  exact ⟨sig,G.compatible he hc hf hw S e nat V v B sig⟩

end IndexGeometry.TOP05.ModuleCofiberTriangles
