import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotBlockBinaryProduct

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based.Blocks.Binary
open AlgebraicGeometry Motivic Relations MotSite
def Expected.fold : Prop :=
  ∀ {k : Type u} [Field k] (M : Model k) (t : Vertex (Motivic.P k)), Terminal t →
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
            ∀ h : b ≫ MappingCore.evaluate (H M) (root 2) = SSet.const y,
            (∀ x : Vertex (Under y ⊗ Under y), Calculated 2 (GeoVolumeTwo.MotYonedaFree.Transport.unname (b.app _ x))) →
            Nonempty (Pointed.WedgePushout (Pointed.pointedFamily b h))
end GeoVolumeTwo.Mot.Based.Blocks.Binary
