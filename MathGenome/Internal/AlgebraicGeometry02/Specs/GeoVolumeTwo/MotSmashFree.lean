import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedProducts

open CategoryTheory
open scoped Simplicial
universe u
namespace GeoVolumeTwo.Mot.Based
open Motivic
def Expected.freeComparison : Prop :=
  ∀ {k : Type u} [Field k] (M : Model k) (t : Vertex (P k)), Terminal t →
    (∃ z : Vertex (H M), (inclusion M).app _ z = t) →
    let y := (localization M).app _ t
    Terminal y →
    ∀ (L : Under t ⟶ Under y) (R : Under y ⟶ Under t),
      L ≫ sectionMap y = sectionMap t ≫ (ihom Δ[1]).map (localization M) →
      L ≫ forget y = forget t ≫ localization M →
      Adj L R → Yoneda.fullyFaithful R →
      ∀ F : H M ⟶ Under y, Adj F (forget y) →
        ∃ G : P k ⟶ Under t, Adj G (forget t) ∧
          NaturallyEquivalent (G ≫ L) (localization M ≫ F)
end GeoVolumeTwo.Mot.Based
