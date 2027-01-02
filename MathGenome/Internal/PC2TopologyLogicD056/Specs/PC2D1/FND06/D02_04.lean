import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PermutationSpace

namespace PC2D1.FND06.D02_04.Expected
open PermutationSpace
universe u v

def isomorphism_orbit : Prop :=
  ∀ {L : Type u} [Countable L] {a : L → ℕ} (M N : Str a),
    (∃ g : SInf, IsIso g M N) ↔ N ∈ MulAction.orbit SInf M

def coding : Prop :=
  ∀ {L : Type u} [Countable L] (a : L → ℕ),
    (∀ n : ℕ, Infinite {r : L // a r = n + 1}) →
    ∀ {X : Type v} [MeasurableSpace SInf] [BorelSpace SInf]
      [MeasurableSpace X] [StandardBorelSpace X] [MulAction SInf X],
      Measurable (fun p : SInf × X => p.1 • p.2) →
      ∃ F : X → Str a, Measurable F ∧ Function.Injective F ∧
        (∀ g : SInf, ∀ x, F (g • x) = g • F x) ∧
        ∀ x r t, ¬Function.Injective t → F x r t = false

end PC2D1.FND06.D02_04.Expected
