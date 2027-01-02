import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.LimitCover
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

namespace PC2D1.FND06.C06_05.Expected
open GameRules Cover LimitCover
open PC2D1.FND05.SequenceTrees (body)
universe u

/-- Borel measurability is relative to the body in the product of discrete spaces. -/
def clopenCover : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] [DiscreteTopology M] (G : Game M),
    @MeasurableSet _ (borel (body G.tree)) (Subtype.val ⁻¹' G.payoff) →
    ∀ k : ℕ, ∃ (N : Type u) (S : Game N) (C : KCover k S G)
      (f : body S.tree → body G.tree), Induces C.toProjection f ∧
      (letI : TopologicalSpace N := ⊥
       Continuous f ∧ IsClopen (f ⁻¹' (Subtype.val ⁻¹' G.payoff)))

def determined : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] [DiscreteTopology M] (G : Game M),
    @MeasurableSet _ (borel (body G.tree)) (Subtype.val ⁻¹' G.payoff) → Determined G

end PC2D1.FND06.C06_05.Expected
