import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result2_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Triangles

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open HomotopicalAlgebra JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
namespace IndexGeometry.TOP05.DualTestSpec
open OrthogonalComparison ConvolutionSpec OrthogonalSpec LevelSpec StableModelSpec
universe u v w

section
variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [MonoidalClosed C]

abbrev dual (X : C) := (ihom X).obj (𝟙_ C)

/-- Evaluation with X on the left, using the left tensor adjunction. -/
def theta (X E : C) : dual X ⊗ E ⟶ (ihom X).obj E :=
  curry ((α_ X (dual X) E).inv ≫ (ihom.ev X).app (𝟙_ C) ▷ E ≫ (λ_ E).hom)

def natural (C : Type v) [Category.{w} C] [MonoidalCategory C] [MonoidalClosed C] : Prop :=
  (∀ {X Y : C} (f : X ⟶ Y) (E : C),
    (pre f).app (𝟙_ C) ▷ E ≫ theta X E = theta Y E ≫ (pre f).app E) ∧
  ∀ (X : C) {E G : C} (g : E ⟶ G),
    dual X ◁ g ≫ theta X G = theta X E ≫ (ihom X).map g
end

abbrev Ho := orthWeak.{u}.Localization

/-- Stable finite constructions transported along the comparison of 1.8.
The cone constructor allows attachment along a map from a finite complex.
Every stable arrow has a strict representative up to isomorphism. -/
inductive Cell (L : ConvenientSpectrum.{u} ⥤ Ho.{u}) : Ho.{u} → Prop
  | empty (X) (h : IsZero X) : Cell L X
  | sphere (S : ConvenientSpectrum) (h : S.obj = sphereSpectrum) (j : ℤ) :
      Cell L (L.obj (convenientShift j S))
  | iso {X Y} (e : X ≅ Y) (h : Cell L X) : Cell L Y
  | attach {A B} (f : A ⟶ B) (a : Cell L (L.obj A)) (b : Cell L (L.obj B)) :
      Cell L (L.obj (convenientMappingCofiber f))

def finite (L : ConvenientSpectrum.{u} ⥤ Ho.{u}) (X : Ho.{u}) : Prop :=
  ∃ Y, Cell L Y ∧ ∃ (i : X ⟶ Y) (r : Y ⟶ X), i ≫ r = 𝟙 X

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
    ∃ (_ : MonoidalCategory Ho.{u}) (_ : SymmetricCategory Ho.{u})
      (_ : (CofibrantObject.ι ⋙ orthQ.{u}).Braided) (_ : MonoidalClosed Ho.{u})
      (e : stableCategory.{u} ≌ Ho.{u}),
      Nonempty (orthQ ⋙ e.inverse ≅ restriction ⋙ stableLocalization) ∧
      natural Ho.{u} ∧ ∀ X, finite (stableLocalization ⋙ e.functor) X →
        ∀ E, IsIso (theta X E)

end IndexGeometry.TOP05.DualTestSpec
