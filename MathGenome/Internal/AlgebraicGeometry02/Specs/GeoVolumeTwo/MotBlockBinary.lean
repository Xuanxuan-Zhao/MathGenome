import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotBlockRetractions
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedSmash

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based
open Motivic Relations MotSite SSet.HomotopyCategory
namespace Blocks
def Expected.binary : Prop :=
  ∀ {k : Type u} [Field k] (M : Model k) (t : Vertex (P k)), Terminal t →
    (∃ z : Vertex (H M), (inclusion M).app _ z = t) →
    let y := (localization M).app _ t
    Terminal y →
    ∀ (L : Under t ⟶ Under y) (R : Under y ⟶ Under t),
      L ≫ sectionMap y = sectionMap t ≫ (ihom Δ[1]).map (localization M) →
      L ≫ forget y = forget t ≫ localization M →
      Adj L R → Yoneda.fullyFaithful R →
      ∀ F : H M ⟶ Under y, Adj F (forget y) →
        ∀ sm : Under y ⊗ Under y ⟶ Under y, Smash sm → Separate sm →
          ∀ (b : Under y ⊗ Under y ⟶ Mapping (K 2) (H M)),
            b ≫ MappingCore.evaluate (H M) (root 2) = SSet.const y →
            (∀ x : Vertex (Under y ⊗ Under y), Calculated 2 (GeoVolumeTwo.MotYonedaFree.Transport.unname (b.app _ x))) →
            ∀ s : Under y ⊗ Under y ⟶ Under y,
              b ≫ (MonoidalClosed.pre (input 0)).app (H M) = fst _ _ ≫ sectionMap y →
              b ≫ (MonoidalClosed.pre (input 1)).app (H M) = snd _ _ ≫ sectionMap y →
              b ≫ (MonoidalClosed.pre (base (n := (⟨2⟩ : PointedArity.{u+2}))
                (fun _ => some 0))).app (H M) = s ≫ sectionMap y →
              Smash s
end Blocks
end GeoVolumeTwo.Mot.Based
