import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CantorType
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.CantorEmbedding
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.CantorSurjection

namespace PC2D1.FND04.Cantor
open Ordinal

/-- The ordinal sum interpretation gives a strict order isomorphism on valid codes. -/
theorem orderType : Spec.orderType := by
  obtain ⟨v, fold, maps, inj, cmp⟩ := embedding
  exact ⟨v, fold, ⟨maps, inj, surjection v fold inj cmp⟩, cmp⟩

/-- Starting the towers at one omits just the initial zero in the fixed-point iteration. -/
theorem towers : Spec.towers := by
  intro ξ
  rw [lt_epsilon_zero]
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact (not_lt_of_ge (zero_le : (0 : Ordinal) ≤ ξ) hn).elim
    | succ n =>
      refine ⟨n, ?_⟩
      simpa only [Function.iterate_succ_apply, opow_zero] using hn
  · rintro ⟨n, hn⟩
    refine ⟨n.succ, ?_⟩
    simpa only [Function.iterate_succ_apply, opow_zero] using hn

end PC2D1.FND04.Cantor
