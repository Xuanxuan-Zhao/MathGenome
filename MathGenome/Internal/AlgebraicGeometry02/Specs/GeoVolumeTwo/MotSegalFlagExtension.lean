import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalFlagResolution

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotSegalFlagExtension
open MotSegalFlagResolution MotCategoriesComparison

def Expected.extension : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory] (R : Resolution (gamma.obj C))
    (Y : Diagram.{u}),
    (∀ (A B : Diagram.{u}) (f : A ⟶ B), (∀ j, anodyneExtensions (f.app j)) →
      ∀ q : A ⟶ Y, ∃ h : B ⟶ Y, f ≫ h = q) →
    ∀ (d : ℕ) (a : (tensor (gamma.obj C)).obj (boundary d).toSSet ⟶ Y)
      (b : R.W.obj Δ[d] ⟶ Y),
      R.W.map (boundary d).ι ≫ b = R.project.app _ ≫ a →
      ∃ (g : (tensor (gamma.obj C)).obj Δ[d] ⟶ Y)
        (H : R.W.obj (Δ[d] ⊗ Δ[1]) ⟶ Y),
        (tensor (gamma.obj C)).map (boundary d).ι ≫ g = a ∧
        R.W.map SSet.ι₀ ≫ H = R.project.app _ ≫ g ∧
        R.W.map SSet.ι₁ ≫ H = b ∧
        R.W.map ((boundary d).ι ▷ Δ[1]) ≫ H =
          R.W.map (fst _ _) ≫ R.project.app _ ≫ a

end GeoVolumeTwo.MotSegalFlagExtension
