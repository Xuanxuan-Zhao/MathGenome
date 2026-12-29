import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RectifiableData
import Mathlib.Analysis.Calculus.FDeriv.Basic

open scoped NNReal InnerProductSpace
namespace A056.GraphAtlasSpec

def graphAtlas : Prop :=
  ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → ∀ {S : Set (E n)}, CountablyRectifiable m S →
  ∀ ε : ℝ≥0, 0 < ε →
    ∃ C : Set (Set (E n)), C.Countable ∧ H m (S \ ⋃₀ C) = 0 ∧
      ∀ T ∈ C, ∃ (K : Set (E m)) (f : E m → E n) (L B : ℝ≥0),
        IsCompact K ∧ LipschitzWith L f ∧ T = f '' K ∧
        (∀ x ∈ K, DifferentiableAt ℝ f x ∧ Function.Injective (fderiv ℝ f x)) ∧
        (∀ x ∈ K, ∀ y ∈ K, dist x y ≤ B * dist (f x) (f y)) ∧
        ∃ (P : G n m) (g : E n → E n), LipschitzOnWith ε g (P.val '' T) ∧
          ∀ z ∈ T, g (P.val z) ∈ (planeSubspace P)ᗮ ∧ z = P.val z + g (P.val z)

end A056.GraphAtlasSpec
