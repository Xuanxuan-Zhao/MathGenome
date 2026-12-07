import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.FiniteLocallyFreeDualTensorSpecs

open LineBundleSpecs

noncomputable section

variable {X : Scheme.{u}}

/-- Precomposition and postcomposition of linear morphisms on an open. -/
def mapLocalHom {E E' W W' : X.Modules} (f : E' ⟶ E) (g : W ⟶ W')
    {U : X.Opens} (a : HomOn E W U) : HomOn E' W' U :=
  ⟨Functor.whiskerLeft (Over.forget U).op f.mapPresheaf ≫ a.val ≫
    Functor.whiskerLeft (Over.forget U).op g.mapPresheaf, by
      intro V r m
      change g.app V.left (a.val.apply V (f.app V.left (r • m))) =
        r • g.app V.left (a.val.apply V (f.app V.left m))
      rw [Scheme.Modules.Hom.app_smul, a.map_smul, Scheme.Modules.Hom.app_smul]⟩

theorem localHom_ext {E W : X.Modules} {U : X.Opens} {a b : HomOn E W U}
    (h : ∀ (V : Over U) (s : Section E V.left), a.val.apply V s = b.val.apply V s) :
    a = b :=
  Subtype.ext (NatTrans.ext (funext fun V ↦ AddCommGrpCat.ext (h V.unop)))

set_option backward.isDefEq.respectTransparency false in
/-- The induced map of presheaves of local linear maps. -/
def mapHomPresheaf {E E' W W' : X.Modules} (f : E' ⟶ E) (g : W ⟶ W') :
    homPresheaf E W ⟶ homPresheaf E' W' where
  app U := ModuleCat.ofHom (X := (homPresheaf E W).obj U)
      (Y := (homPresheaf E' W').obj U)
    { toFun := mapLocalHom f g
      map_add' a b := localHom_ext fun V s ↦
        (ConcreteCategory.hom (C := Ab.{u}) (g.app V.left)).map_add
          (a.val.apply V (f.app V.left s)) (b.val.apply V (f.app V.left s))
      map_smul' r a := localHom_ext fun V s ↦
        g.app_smul (X.presheaf.map V.hom.op r) (a.val.apply V (f.app V.left s)) }
  naturality _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ localHom_ext fun _ _ ↦ rfl)

/-- The induced map of internal Homs. -/
def mapInternalHom {E E' W W' : X.Modules} (f : E' ⟶ E) (g : W ⟶ W') :
    internalHom E W ⟶ internalHom E' W' :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map (mapHomPresheaf f g)

set_option backward.isDefEq.respectTransparency false in
/-- Internal Hom with the source fixed. -/
def internalHomFunctor (E : X.Modules) : X.Modules ⥤ X.Modules where
  obj W := internalHom E W
  map g := mapInternalHom (𝟙 E) g
  map_id W := by
    have h : mapHomPresheaf (𝟙 E) (𝟙 W) = 𝟙 (homPresheaf E W) := by
      apply PresheafOfModules.hom_ext
      intro U
      rfl
    unfold mapInternalHom
    rw [h]
    exact CategoryTheory.Functor.map_id _ _
  map_comp g k := by
    unfold mapInternalHom
    rw [← Functor.map_comp]
    congr 1

def InternalHomFunctorType := {X : Scheme.{u}} → X.Modules → X.Modules ⥤ X.Modules

def InternalHomFunctorSections : Prop :=
  ∀ {X : Scheme.{u}} (E : X.Modules) {W W' : X.Modules} (g : W ⟶ W')
    (U : X.Opens) (a : HomOn E W U),
    ((internalHomFunctor E).map g).app U ((homToSheaf E W).app (op U) a) =
      (homToSheaf E W').app (op U) (mapLocalHom (𝟙 E) g a)

local instance : MonoidalCategory X.PresheafOfModules :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)

def mapTensor {A B C D : X.Modules} (a : A ⟶ C) (b : B ⟶ D) :
    tensor A B ⟶ tensor C D :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    (MonoidalCategory.tensorHom (C := X.PresheafOfModules)
      (show (show X.PresheafOfModules from A.val) ⟶ C.val from a.val)
      (show (show X.PresheafOfModules from B.val) ⟶ D.val from b.val))

/-- The dual-tensor comparison evaluates a local functional and scales the target section. -/
def IsDualTensorComparison (E W : X.Modules)
    (η : tensor (dual E) W ⟶ internalHom E W) : Prop :=
  ∀ (U : X.Opens) (a : HomOn E (unit X) U) (w : Section W U),
    ∃ b : HomOn E W U,
      η.app U (tensorSection (dual E) W U ((homToSheaf E (unit X)).app (op U) a) w) =
        (homToSheaf E W).app (op U) b ∧
      ∀ (V : Over U) (s : Section E V.left),
        b.val.apply V s =
          (show Γ(X, V.left) from a.val.apply V s) • restrictSection V.hom w

/-- A single canonical family on all modules, invertible on finite locally free sources. -/
def DualTensorComparison : Prop :=
  ∀ (X : Scheme.{u}),
    ∃ η : ∀ E W : X.Modules, tensor (dual E) W ⟶ internalHom E W,
      (∀ E W, IsDualTensorComparison E W (η E W)) ∧
      (∀ E W, IsFiniteLocallyFree E → IsIso (η E W)) ∧
      (∀ {E E' W W' : X.Modules} (f : E' ⟶ E) (g : W ⟶ W'),
        mapTensor (mapInternalHom f (𝟙 (unit X))) g ≫ η E' W' =
          η E W ≫ mapInternalHom f g)

def RankOneComparison : Prop :=
  ∀ {X : Scheme.{u}} (W : X.Modules),
    ∃ η : tensor (dual (unit X)) W ⟶ internalHom (unit X) W,
      IsDualTensorComparison (unit X) W η ∧ IsIso η

abbrev finitePower (I : Type u) (W : X.Modules) : X.Modules := ∏ᶜ (fun _ : I ↦ W)

/-- The natural comparison on a finite free frame is given by evaluation on
the standard generators of the frame. -/
def FreeFrameComparison : Prop :=
  ∀ (X : Scheme.{u}) (n : ℕ),
    let I := ULift.{u} (Fin n)
    let F : X.Modules := SheafOfModules.free I
    ∃ η : ∀ W : X.Modules, internalHom F W ≅ finitePower I W,
      (∀ {W W' : X.Modules} (g : W ⟶ W') (i : I),
        (internalHomFunctor F).map g ≫ (η W').hom ≫ Pi.π (fun _ : I ↦ W') i =
          (η W).hom ≫ Pi.π (fun _ : I ↦ W) i ≫ g) ∧
      ∀ (W : X.Modules) (i : I) (U : X.Opens) (a : HomOn F W U),
        ((η W).hom ≫ Pi.π (fun _ : I ↦ W) i).app U ((homToSheaf F W).app (op U) a) =
          a.val.apply (Over.mk (𝟙 U)) ((show unit X ⟶ F from SheafOfModules.ιFree i).app U (show Γ(X, U) from 1))

def FiniteLocallyFreeIsQuasicoherent : Prop :=
  ∀ {X : Scheme.{u}} (E : X.Modules), IsFiniteLocallyFree E → E.IsQuasicoherent

def InternalHomIsQuasicoherent : Prop :=
  ∀ {X : Scheme.{u}} (E W : X.Modules),
    IsFiniteLocallyFree E → W.IsQuasicoherent → (internalHom E W).IsQuasicoherent

def InternalHomExact : Prop :=
  ∀ {X : Scheme.{u}} (E : X.Modules), IsFiniteLocallyFree E →
    (internalHomFunctor E).Additive ∧ PreservesFiniteLimits (internalHomFunctor E) ∧
      PreservesFiniteColimits (internalHomFunctor E)

def InternalHomPreservesInjectives : Prop :=
  ∀ {X : Scheme.{u}} (E : X.Modules), IsFiniteLocallyFree E →
    (internalHomFunctor E).PreservesInjectiveObjects

end

end SchemeFoundations.FiniteLocallyFreeDualTensorSpecs
