import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedProducts
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMappingPointwise

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
universe u
namespace GeoVolumeTwo.Mot.Based
open Motivic Relations

def Expected.localizedProducts : Prop :=
  ∀ {k : Type u} [Field k] (M : Model k) (p : P k ⊗ P k ⟶ P k),
    Adj (lift (𝟙 _) (𝟙 _)) p → Separate p →
    let l := localization M
    (∀ x : Vertex (P k), ∀ a : Arrow (P k), Inverts {a} l →
      Inverts {a} (lift (SSet.const x) (𝟙 _) ≫ p ≫ l) ∧
      Inverts {a} (lift (𝟙 _) (SSet.const x) ≫ p ≫ l)) →
    (∀ f : (∂Δ[1] : SSet.{u+1}) ⟶ H M, ∃ d, IsLimit f d) ∧
    ∀ (g : (∂Δ[1] : SSet.{u+1}) ⟶ P k) (c : Vertex (cones g)), IsLimit g c →
      ∃ d, MappingPointwise.imageCone l g c d ∧ IsLimit (g ≫ l) d

end GeoVolumeTwo.Mot.Based
