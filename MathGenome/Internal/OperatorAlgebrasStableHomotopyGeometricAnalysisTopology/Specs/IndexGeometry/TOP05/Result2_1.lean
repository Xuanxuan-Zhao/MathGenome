import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_8
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory
namespace IndexGeometry.TOP05.SmashSpec
open ConvolutionSpec OrthogonalComparison LevelSpec OrthogonalSpec StableModelSpec
universe u v w t
section
variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- Strict models for homotopy cofiber and fiber sequences. Properness below
compares these squares with the ones resolving the leg to/from zero. -/
def cofiber {A B D : C} (i : A ⟶ B) (q : B ⟶ D) : Prop :=
  IsCofibrant A ∧ Cofibration i ∧ ∃ (O : C) (_ : IsInitial O) (f : A ⟶ O) (g : O ⟶ D),
    IsPushout i f q g

def fiber {D B A : C} (k : D ⟶ B) (p : B ⟶ A) : Prop :=
  IsFibrant A ∧ Fibration p ∧ ∃ (O : C) (_ : IsTerminal O) (f : D ⟶ O) (g : O ⟶ A),
    IsPullback k f p g

variable [MonoidalCategory C] [MonoidalClosed C]

def exactModels : Prop :=
  (∀ (X : C), IsCofibrant X → ∀ {A B D : C} (i : A ⟶ B) (q : B ⟶ D),
    cofiber i q → cofiber (X ◁ i) (X ◁ q) ∧ cofiber (i ▷ X) (q ▷ X)) ∧
  (∀ (Z : C), IsFibrant Z → ∀ {A B D : C} (i : A ⟶ B) (q : B ⟶ D),
    cofiber i q → fiber ((MonoidalClosed.pre q).app Z) ((MonoidalClosed.pre i).app Z)) ∧
  ∀ (X : C), IsCofibrant X → ∀ {D B A : C} (k : D ⟶ B) (p : B ⟶ A),
    fiber k p → fiber ((ihom X).map k) ((ihom X).map p)

variable {H : Type w} [Category.{t} H] (Q : C ⥤ H)
  [SymmetricCategory C] [(cofibrantObjects C).IsMonoidal]

/-- Strong symmetric monoidal descent on cofibrant representatives. The
right adjoints compute the internal hom on fibrant targets, with restriction
in the first argument given by the mate of derived whiskering. -/
def descent : Prop :=
  ∃ (_ : MonoidalCategory H) (_ : SymmetricCategory H)
    (_ : (CofibrantObject.ι ⋙ Q).Braided)
    (R : CofibrantObject C → H ⥤ H)
    (a : ∀ X, tensorLeft (Q.obj X.obj) ⊣ R X)
    (b : ∀ X, ihom X.obj ⋙ Q ⟶ Q ⋙ R X),
    (∀ X Z, IsFibrant Z → IsIso ((b X).app Z)) ∧
    (∀ {X Y : CofibrantObject C} (f : X ⟶ Y) (Z : C),
      Q.map ((MonoidalClosed.pre f.hom).app Z) ≫ (b X).app Z =
      (b Y).app Z ≫ (conjugateEquiv (a Y) (a X)
        ((tensoringLeft H).map (Q.map f.hom))).app (Q.obj Z)) ∧
    (∀ Z : H, ∃ X : CofibrantObject C, Nonempty (Q.obj X.obj ≅ Z)) ∧
    (∀ Z : H, ∃ X : C, IsFibrant X ∧ Nonempty (Q.obj X ≅ Z))
end

open scoped OnePoint
def result : Prop :=
  ∃ (_ : ModelCategory Sp.{u}) (_ : MonoidalCategory Sp.{u})
    (_ : SymmetricCategory Sp.{u}) (_ : MonoidalClosed Sp.{u})
    (_ : (cofibrantObjects Sp.{u}).IsMonoidal)
    (d : ∀ A B : Sp.{u}, Day A B (A ⊗ B))
    (s : ∀ n, homSpace.{u} 0 n ≃ₜ (𝟙_ Sp.{u}).val.level n),
    (∀ n, s n ⟨∞⟩ = ((𝟙_ Sp.{u}).val.level n).point) ∧
    (∀ m n (j : J m n) k, (𝟙_ Sp.{u}).val.act j (s m ⟨k⟩) = s n ⟨compose j k⟩) ∧
    (∀ {A B C D : Sp.{u}} (i : A ⟶ B) (j : C ⟶ D),
      PushoutProductSpec.induced (d A C) (d B D) i j (i ⊗ₘ j)) ∧
    weakEquivalences Sp.{u} = orthWeak ∧ cofibrations Sp.{u} = cof orth ∧
    proper orth restriction (fibrations Sp.{u}) ∧
    exactModels (C := Sp.{u}) ∧ descent orthQ.{u}

end IndexGeometry.TOP05.SmashSpec
