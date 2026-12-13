import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiFundamental

open CategoryTheory AlgebraicGeometry Set
open P202Specs P202Specs.RelativeSingularChains
open GeoVolumeTwo.Analytification
namespace GeoVolumeTwo.Betti.ComponentTests
open Fundamental

def onComponents : Prop :=
  ∀ (Y : Variety) (P : Pair.{0}) (M : Model Y P) (d : ℕ),
    good Y → IsReduced Y.left →
    ∀ (I : Type) [Finite I] (Z : I → Variety) (f : ∀ i, Z i ⟶ Y) (η : I → Y.left),
    (∀ i, IntegralDim (Z i) d) → (∀ i, IsClosedImmersion (f i).left) →
    Function.Injective η → (∀ i, range (f i).left.base = closure {η i}) →
    (∀ y : Y.left, ∃ i, y ∈ range (f i).left.base) →
    ∀ (U : ∀ i, (Z i).left.Opens), (∀ i, (U i : Set (Z i).left).Nonempty) →
    ∀ z w, (∀ i (x : Points (Z i)), underlying x ∈ U i →
      (∀ j, j ≠ i → (f i).left (underlying x) ∉ range (f j).left.base) →
      valueAt M d z (Analytification.push (f i) x) =
        valueAt M d w (Analytification.push (f i) x)) → z = w

def nearGenerics : Prop :=
  ∀ (Y : Variety) (P : Pair.{0}) (M : Model Y P) (d : ℕ),
    good Y → IsReduced Y.left →
    ∀ (I : Type) [Finite I] (Z : I → Variety) (f : ∀ i, Z i ⟶ Y) (η : I → Y.left),
    (∀ i, IntegralDim (Z i) d) → (∀ i, IsClosedImmersion (f i).left) →
    Function.Injective η → (∀ i, range (f i).left.base = closure {η i}) →
    (∀ y : Y.left, ∃ i, y ∈ range (f i).left.base) →
    ∀ z w, (∀ i, ∃ V : Y.left.Opens, η i ∈ V ∧ ∀ x : Points Y, underlying x ∈ V →
      (∀ j, j ≠ i → underlying x ∉ range (f j).left.base) →
      valueAt M d z x = valueAt M d w x) → z = w

end GeoVolumeTwo.Betti.ComponentTests
