import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.SplitStages

namespace PC2D1.FND05.SplitInjury
open Enumeration SplitStages

/-- The updated saved-run flag at the diagonal requirement for e on side i. -/
noncomputable def flag (c b : ℕ) (i : Bool) (e s : ℕ) : ℕ :=
  (mark c b s (4*e + 2 + i.toNat)).1

def Expected : Prop := ∀ c b, ¬ DecidableSet (W b) →
  (∀ p, ∃ n ≥ p, ∀ s ≥ n, ¬ reset c b s p ∧
    mark c b s p = old (state c b s) p ∧ mark c b s p = mark c b n p) ∧
  (∀ i, ¬ Oracle.turingLE (W b) (piece c b i)) ∧
  (∀ i, Primrec₂ (flag c b i) ∧ ∀ e, ∃ n, ∀ s ≥ n,
    flag c b i e s = Oracle.characteristic (Oracle.jump (piece c b i)) e)

end PC2D1.FND05.SplitInjury
