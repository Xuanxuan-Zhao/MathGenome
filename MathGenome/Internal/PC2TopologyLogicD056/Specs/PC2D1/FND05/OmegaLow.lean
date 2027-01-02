import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OmegaIdeal
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D01_03
import Mathlib.Data.Nat.Pairing

namespace PC2D1.FND05.OmegaLow
open Oracle BinaryTrees SequenceTrees OmegaIdeal

/-- Stage s handles the two coordinates of Nat.unpair s. -/
def Expected.construction : Prop :=
  ∃ Z : ℕ → Set ℕ,
    Z 0 = ∅ ∧
    (∀ i s, i ≤ s → turingLE (Z i) (Z s)) ∧
    (∀ s, turingEquiv (jump (Z s)) (jump ∅)) ∧
    (∀ s i e, Nat.unpair s = (i,e) →
      i ≤ s ∧
      ((∀ T : BitTree, IsInfinite T →
        computes e (Z i) (Oracle.characteristic (code '' T.val)) →
        ∃ P : Cantor, IsPath T P ∧ Z (s+1) = join (Z s) (asSet P) ∧
          turingEquiv (jump (Z (s+1))) (jump (Z s))) ∧
      ((¬ ∃ T : BitTree, IsInfinite T ∧
        computes e (Z i) (Oracle.characteristic (code '' T.val))) → Z (s+1) = Z s))) ∧
    (let I : Set (Set ℕ) := {X | ∃ i, turingLE X (Z i)}
     Ideal I ∧ Paths I ∧ jump ∅ ∉ I)

def Expected.lowIdeal : Prop :=
  ∃ I : Set (Set ℕ), Ideal I ∧ Paths I ∧ jump ∅ ∉ I ∧ ¬ JumpClosed I

end PC2D1.FND05.OmegaLow
