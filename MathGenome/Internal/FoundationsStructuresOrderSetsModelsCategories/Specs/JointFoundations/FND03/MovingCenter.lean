import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Taylor
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.KummerPrecision

namespace JointFoundations.FND03.Valued
open Polynomial IntermediateField
universe u v

def Laws.movingCenter : Prop :=
  ∀ {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed K] [CharZero L] {A : ValuationSubring K} {B : ValuationSubring L}
    (_ : IsValuedEmbedding A B (algebraMap K L)) (_ : Henselian B)
    (p : ℕ) (_ : p.Prime) [CharP (Residue B) p]
    (x : L) (_ : Transcendental K x) (_ : ImmediateIntermediate A B K⟮x⟯)
    (_ : value B x = 0) (g : K[X]) (_ : ∀ i, value A (p : K) < value A (g.coeff i))
    (_ : ¬ ∃ y : L, y^p = 1 + aeval x g),
    ∃ c a : K, a ≠ 0 ∧
      let z := (x - algebraMap K L c) / algebraMap K L a
      value B z = 0 ∧ ∃ h : K[X], (∀ j, value A (p : K) < value A (h.coeff j)) ∧
        (∃ y : L, y ≠ 0 ∧ 1 + aeval x g = y^p * (1 + aeval z h)) ∧
        ∃ i : ℕ, 0 < i ∧ ¬ p ∣ i ∧ h.coeff i ≠ 0 ∧
          ∀ j : ℕ, 0 < j → j ≠ i → value A (h.coeff i) < value A (h.coeff j)

end JointFoundations.FND03.Valued
