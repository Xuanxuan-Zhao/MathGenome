import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiPush
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GraphOrders

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set
open GeoVolumeTwo.Analytification GeoVolumeTwo.Betti.Fundamental
open Specs.SchemeFoundations.IntegralSchemeNormalization (normalization fromNormalization)

namespace Specs.GeoVolumeTwo.BettiNormalizationComponents
attribute [local instance] specializationOrder

def decomposition : Prop :=
  ∀ (X Z : Variety) [IsIntegral X.left] [IsIntegral Z.left] (d : ℕ),
    IntegralDim X (d+1) → IntegralDim Z d →
    ∀ (i : Z ⟶ X) [IsClosedImmersion i.left] (η : X.left),
    i.left (genericPoint Z.left) = η → Order.coheight η = 1 →
    ∀ (s : Γ(X.left, ⊤)), s ≠ 0 →
    (∀ y : X.left, ¬ IsUnit (X.left.presheaf.germ ⊤ y trivial s) ↔ y ∈ range i.left.base) →
    let ν := fromNormalization X.left
    let N : Variety := Over.mk (ν ≫ X.hom)
    let B := {x : normalization X.left // ν x = η}
    ∃ (W : B → Variety) (h : ∀ b, IntegralDim (W b) d)
      (j : ∀ b, W b ⟶ N) (f : ∀ b, W b ⟶ Z),
      (∀ b, IsClosedImmersion (j b).left) ∧
      (∀ b, letI := (h b).2.1
            (j b).left (genericPoint (W b).left) = b.val) ∧
      Function.Injective (fun b => letI := (h b).2.1
                                   (j b).left (genericPoint (W b).left)) ∧
      (∀ b, IsFinite (f b).left) ∧ (∀ b, Function.Surjective (f b).left) ∧
      (∀ b, (j b).left ≫ ν = (f b).left ≫ i.left) ∧
      (⋃ b, range (j b).left.base) = ν.base ⁻¹' range i.left.base

end Specs.GeoVolumeTwo.BettiNormalizationComponents
