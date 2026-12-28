import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Slope
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.KummerPrecision

namespace JointFoundations.FND03.Valued
open Polynomial IntermediateField RankOne
universe u

def Laws.kummerPolynomial : Prop :=
  ∀ {K L : Type u} [Field K] [Field L] [Algebra K L] [IsAlgClosed K] [CharZero K]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)), IsRankOne (Gamma A) →
    ∀ (p : ℕ), p.Prime → ∀ [CharP (Residue A) p],
    ∀ x : L, Transcendental K x → ImmediateIntermediate A B K⟮x⟯ →
    GeneratedHensel B K x → ∀ y : L, y ≠ 0 → (∀ z : L, z^p ≠ y) →
    ∃ (c a : K) (g : K[X]) (z : L), a ≠ 0 ∧ z ≠ 0 ∧
      let X₀ := (x - algebraMap K L c) / algebraMap K L a
      value B X₀ = 0 ∧ y = z^p * (1 + aeval X₀ g) ∧
      (∀ i, 0 < value A (g.coeff i)) ∧
      ((g.coeff 1 ≠ 0 ∧ ∀ i, 1 < i → value A (g.coeff 1) < value A (g.coeff i)) ∨
        ∀ i, value A (p : K) < value A (g.coeff i))

end JointFoundations.FND03.Valued
