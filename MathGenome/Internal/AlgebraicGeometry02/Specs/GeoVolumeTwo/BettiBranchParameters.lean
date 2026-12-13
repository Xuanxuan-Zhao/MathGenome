import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalSchemes
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiFundamental

open AlgebraicGeometry CategoryTheory GeoVolumeTwo.Analytification GeoVolumeTwo.Betti.Fundamental
namespace Specs.GeoVolumeTwo.Betti.BranchParameters

def simultaneous : Prop :=
  ∀ (Y Z : Variety) (d : ℕ) (i : Z ⟶ Y) [IsIntegral Z.left],
    IntegralDim Y (d+1) → Y.left.IsNormal → IntegralDim Z d → IsClosedImmersion i.left →
    let ξ := i.left (genericPoint Z.left)
    Order.coheight ξ = 1 →
    ∀ p : Γ(Y.left, ⊤), Irreducible (Y.left.presheaf.germ ⊤ ξ trivial p) →
    ∀ F : Set Y.left, IsClosed F → ξ ∉ F →
    ∃ (U W : Variety) (j : U ⟶ Y) (k : W ⟶ Z) (h : W ⟶ U)
        (f : U ⟶ A (1+d)) (g : W ⟶ A d),
      good U ∧ good W ∧ IsOpenImmersion j.left ∧ IsOpenImmersion k.left ∧
      ξ ∈ Set.range j.left ∧ Disjoint (Set.range j.left) F ∧ Nonempty W.left ∧
      h ≫ j = k ≫ i ∧ Etale f.left ∧ Etale g.left ∧
      f.left.appTop (AffineSpace.coord base (Fin.castAdd d (0 : Fin 1))) = j.left.appTop p ∧
      (h ≫ f).left.appTop (AffineSpace.coord base (Fin.castAdd d (0 : Fin 1))) = 0 ∧
      (∀ a : Fin d, (h ≫ f).left.appTop (AffineSpace.coord base (Fin.natAdd 1 a)) =
        g.left.appTop (AffineSpace.coord base a)) ∧
      (∀ x : Points U, coords (1+d) (push f x) (Fin.castAdd d (0 : Fin 1)) =
        value (X := Y) p (push j x)) ∧
      (∀ y : Points W, coords (1+d) (push f (push h y)) =
        Fin.append (0 : Fin 1 → ℂ) (coords d (push g y)))

end Specs.GeoVolumeTwo.Betti.BranchParameters
