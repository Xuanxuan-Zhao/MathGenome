import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result2_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Triangles

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.DualTest
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open HomotopicalAlgebra JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
namespace IndexGeometry.TOP05.FiniteDualSpec
open DualTestSpec
open OrthogonalComparison ConvolutionSpec OrthogonalSpec LevelSpec StableModelSpec
universe u v w


section
variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [SymmetricCategory C]
  [MonoidalClosed C]

def evaluation (X : C) : dual X ⊗ X ⟶ 𝟙_ C :=
  (β_ _ _).hom ≫ (ihom.ev X).app (𝟙_ C)

def bidual (X : C) : X ⟶ dual (dual X) := curry (evaluation X)

def pairing (X : C) : Prop :=
  (∃ p : ExactPairing X (dual X), p.evaluation' = evaluation X) ∧ IsIso (bidual X)

end

section
variable [MonoidalCategory Ho.{u}] [MonoidalClosed Ho.{u}] [Preadditive Ho.{u}]

def reversed {A B Z : Ho.{u}} (f : A ⟶ B) (g : B ⟶ Z) : Prop :=
  ∀ T : Ho.{u}, Function.Exact
    (fun a : T ⟶ dual Z => a ≫ (pre g).app (𝟙_ Ho.{u}))
    (fun b : T ⟶ dual B => b ≫ (pre f).app (𝟙_ Ho.{u}))

def rotations (L : ConvenientSpectrum.{u} ⥤ Ho.{u}) : Prop :=
  ∀ (s : Ho.{u} ≌ Ho.{u}) {A B} (f : A ⟶ B),
    let G := L ⋙ s.functor
    let g := G.map (convenientCofiberInclusion f)
    let d := G.map (convenientBoundary f)
    reversed (G.map f) g ∧ reversed g d ∧ reversed d (G.map (convenientSuspendedMap f))

/-- Stable groups represented by the integer spheres. The shift by i is
smash with S[i], compared with the sequential shift below. -/
def graded (S : ℤ → Ho.{u}) (X : Ho.{u}) : Prop :=
  ∀ (E : Ho.{u}) (i : ℤ),
    Nonempty ((X ⟶ S i ⊗ E) ≃+ (S (-i) ⟶ E ⊗ dual X)) ∧
    Nonempty ((S i ⟶ E ⊗ X) ≃+ (dual X ⟶ S (-i) ⊗ E))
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
    ∃ (_ : MonoidalCategory Ho.{u}) (_ : SymmetricCategory Ho.{u})
      (_ : (CofibrantObject.ι ⋙ orthQ.{u}).Braided) (_ : MonoidalClosed Ho.{u})
      (e : stableCategory.{u} ≌ Ho.{u}),
      Nonempty (orthQ ⋙ e.inverse ≅ restriction ⋙ stableLocalization) ∧
      SmashSpec.exactModels (C := Sp.{u}) ∧
      (∃ (Z : Sp.{u}), IsFibrant Z ∧ Nonempty (orthQ.obj Z ≅ 𝟙_ Ho.{u}) ∧
        ∃ c : ∀ X : CofibrantObject Sp.{u},
          orthQ.obj ((ihom X.obj).obj Z) ≅ dual (orthQ.obj X.obj),
          ∀ {X Y : CofibrantObject Sp.{u}} (f : X ⟶ Y),
            orthQ.map ((pre f.hom).app Z) ≫ (c X).hom =
              (c Y).hom ≫ (pre (orthQ.map f.hom)).app (𝟙_ Ho.{u})) ∧
      ∃ (_ : Preadditive Ho.{u}) (A : ConvenientSpectrum.{u}), A.obj = sphereSpectrum ∧
        let L := stableLocalization ⋙ e.functor
        let S := fun i => L.obj (convenientShift i A)
        (∀ i E, Nonempty (S i ⊗ L.obj E ≅ L.obj (convenientShift i E))) ∧
        rotations L ∧ ∀ X, finite L X → pairing X ∧ graded S X

end IndexGeometry.TOP05.FiniteDualSpec
