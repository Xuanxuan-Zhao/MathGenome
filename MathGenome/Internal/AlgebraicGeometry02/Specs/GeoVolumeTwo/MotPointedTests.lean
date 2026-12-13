import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedProducts

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotPointedTests.Expected
open Mot Mot.Motivic Mot.Based Mot.Relations MotSite SSet.HomotopyCategory

def representedProduct : Prop :=
  ∀ {k : Type u} [Field k] (M : Model k) (p : P k ⊗ P k ⟶ P k),
    Adj (lift (𝟙 _) (𝟙 _)) p →
    ∀ X Y : Site k, ∃ Z : Site k,
      Nonempty (obj Z ≅ Over.mk (Limits.pullback.snd (obj X).hom (obj Y).hom ≫ (obj Y).hom)) ∧
      Nonempty (mk (p.app _ (M.j.app _ (nerveEquiv.symm X), M.j.app _ (nerveEquiv.symm Y))) ≅
        mk (M.j.app _ (nerveEquiv.symm Z)))

def productTests : Prop :=
  ∀ {k : Type u} [Field k] (M : Model k) (p : P k ⊗ P k ⟶ P k),
    Adj (lift (𝟙 _) (𝟙 _)) p → Separate p → ∀ b : Vertex (B k),
    let S := (maps M.empty ∪ maps M.squares) ∪ projections M.j
    Inverts S (lift (SSet.const (M.j.app _ b)) (𝟙 _) ≫ p ≫ localization M) ∧
    Inverts S (lift (𝟙 _) (SSet.const (M.j.app _ b)) ≫ p ≫ localization M)

end GeoVolumeTwo.MotPointedTests.Expected
