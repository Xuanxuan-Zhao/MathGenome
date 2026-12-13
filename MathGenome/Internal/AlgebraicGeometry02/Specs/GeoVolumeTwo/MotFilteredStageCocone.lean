import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotFilteredTails

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotFilteredLimits.Expected
open GeoVolumeTwo.Mot SSet

/-- The crossing formula specifies the canonical diagonal prism of Tails. -/
def stageCocone : Prop :=
  ∀ {κ : Cardinal.{u}} [Fact κ.IsRegular] {J : SSet.{u+1}} [Small.{u} J.N]
    (h : FilteredAt κ J),
    let I := Tails.Index κ J
    let C := Mapping J Spaces.{u}
    let D := diagonal J Spaces.{u}
    ∀ H : MappingCore.Prism (𝟙_ SSet) (𝟙 Spaces.{u}) (Tails.power I),
      (∀ (n : SimplexCategory) (z : (Spaces.{u} ⊗ (Δ[1] ⊗ 𝟙_ SSet)).obj (op n))
        (a b : Mot.Index n) (m : SimplexCategory) (s : Flag n m) (w : Admissible a b s),
        (stdSimplex.objEquiv z.2.1).toOrderHom a = 0 →
        (stdSimplex.objEquiv z.2.1).toOrderHom b = 1 →
        HEq (run ((H.val.app _ z).act a b m s w))
          (fun x => Tails.Germ.const (I := I) (run (z.1.act a b m s w) x))) →
      let d := curry ((β_ Δ[1] Spaces).hom ≫ (Spaces ◁ (ρ_ Δ[1]).inv) ≫ H.val)
      ∃ L : C ⟶ Mapping Δ[1] C, L ≫ evalAt C 1 0 = 𝟙 C ∧
        L ≫ evalAt C 1 1 = Tails.evaluate (Tails.tip h) ≫ D ∧
        D ≫ L = d ≫ (ihom Δ[1]).map D
end GeoVolumeTwo.MotFilteredLimits.Expected
