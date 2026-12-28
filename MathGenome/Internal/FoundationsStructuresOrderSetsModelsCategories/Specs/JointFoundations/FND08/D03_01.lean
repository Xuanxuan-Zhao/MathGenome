import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.ReplacementLocalization
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Model.BifibrantHom

open CategoryTheory HomotopicalAlgebra DerivedFormalization DerivedFormalization.Model

namespace Specs.JointFoundations.FND08.D03_01
universe w v u

def replacements : Prop :=
  ∀ (C : Type u) [Category.{v} C] (W Cof Fib : MorphismProperty C),
    Models.Axioms.{w,v,u} C W Cof Fib →
    ∃ m : ModelCategory C, letI := m
      weakEquivalences C = W ∧ cofibrations C = Cof ∧ fibrations C = Fib ∧
        Nonempty (Model.Replacement C)

def cylindersAndPaths : Prop :=
  ∀ {C : Type u} [Category.{v} C] [ModelCategory C] (X : C),
    (∃ P : Model.Cylinder X, Model.Cylinder.IsGood P) ∧
    (∃ P : Model.PathObject X, Model.PathObject.IsGood P) ∧
    (IsCofibrant X → ∀ P : Model.Cylinder X,
      trivialCofibrations C P.val.i₀ ∧ trivialCofibrations C P.val.i₁) ∧
    (IsFibrant X → ∀ P : Model.PathObject X,
      trivialFibrations C P.val.p₀ ∧ trivialFibrations C P.val.p₁)

def homotopy : Prop :=
  ∀ {C : Type u} [Category.{v} C] [ModelCategory C] (A B : C)
    [IsCofibrant A] [IsFibrant B],
    Equivalence (LeftHomotopic (A := A) (B := B)) ∧
    Equivalence (RightHomotopic (A := A) (B := B)) ∧
    ∀ f g : A ⟶ B, (LeftHomotopic f g ↔ RightHomotopic f g) ∧
      (LeftHomotopyClass.mk f = LeftHomotopyClass.mk g ↔ LeftHomotopic f g) ∧
      (∀ P : Model.Cylinder A, LeftHomotopic f g ↔
        ∃ H : P.val.I ⟶ B, P.val.i₀ ≫ H = f ∧ P.val.i₁ ≫ H = g) ∧
      (∀ P : Model.PathObject B, RightHomotopic f g ↔
        ∃ K : A ⟶ P.val.P, K ≫ P.val.p₀ = f ∧ K ≫ P.val.p₁ = g)

def quotientModel : Prop :=
  ∀ (C : Type u) [Category.{v} C] [ModelCategory C],
    Function.Surjective (BifibrantObject.toHoCat (C := C)).obj ∧
    (BifibrantObject.toHoCat (C := C)).Full ∧
    ∀ {X Y : BifibrantObject C} (f g : X ⟶ Y),
      BifibrantObject.toHoCat.map f = BifibrantObject.toHoCat.map g ↔ LeftHomotopic f.hom g.hom

def localization : Prop :=
  ∀ {C : Type u} [Category.{v} C] [ModelCategory C] (r : Model.Replacement C),
    r.localization.IsLocalization (weakEquivalences C) ∧
    ∀ {X Y : C} (f : X ⟶ Y), IsIso (r.localization.map f) ↔ weakEquivalences C f

def naturalHom : Prop :=
  ∀ {C : Type u} [Category.{v} C] [ModelCategory C] (r : Model.Replacement C),
    ∃ φ : ∀ {A B : C} [IsCofibrant A] [IsFibrant B],
        LeftHomotopyClass A B → (r.localization.obj A ⟶ r.localization.obj B),
      ∀ (A B : C) [IsCofibrant A] [IsFibrant B],
        Function.Bijective (φ (A := A) (B := B)) ∧
        (∀ f : A ⟶ B, φ (LeftHomotopyClass.mk f) = r.localization.map f) ∧
        (∀ {X : C} [IsCofibrant X] (k : X ⟶ A) (h : LeftHomotopyClass A B),
          φ (precompLeftHomotopyClass k h) = r.localization.map k ≫ φ h) ∧
        (∀ {Y : C} [IsFibrant Y] (k : B ⟶ Y) (h : LeftHomotopyClass A B),
          φ (h.postcomp k) = φ h ≫ r.localization.map k)

end Specs.JointFoundations.FND08.D03_01
