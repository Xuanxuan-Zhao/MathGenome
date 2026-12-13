import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotBlockProductCriterion
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedSmash

open CategoryTheory MonoidalCategory
open scoped Simplicial
noncomputable section
universe u

namespace GeoVolumeTwo.Mot.Based.Blocks
open Motivic

/-- Reindexing a pointwise left extension along any pointed map preserves
the product cone with its specified inert projections. Inputs can be
omitted, and output blocks can have empty fibers. -/
def Expected.productCalculation : Prop :=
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
          ∀ (n m : ℕ) (a : (⟨n⟩ : PointedArity.{u+2}) ⟶ ⟨m⟩) (p : K n ⟶ H M),
            p.app _ (root n) = y →
            GeoVolumeTwo.MotYonedaFree.Transport.PointwiseExtension (Basic n).ι p →
            ProductTest n p → ProductTest m (shape.map a.op ≫ p)

end GeoVolumeTwo.Mot.Based.Blocks
