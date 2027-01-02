import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.SequenceTrees
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BaireAlgebra

namespace PC2D1.FND06.GZero
open PC2D1.FND05.SequenceTrees

def Admissible (s : ℕ → Word Bool) : Prop :=
  (∀ n, (s n).length = n) ∧ ∀ w : Word Bool, ∃ n, w <+: s n

/-- The two paths read s n, take opposite bits, then have identical tails. -/
def Edge (s : ℕ → Word Bool) (x y : Cantor) : Prop :=
  ∃ n, initial x n = s n ∧ initial y n = s n ∧ x n ≠ y n ∧
    ∀ i, n < i → x i = y i

namespace Expected
def AdmissibleType := (ℕ → Word Bool) → Prop
def EdgeType := (ℕ → Word Bool) → Cantor → Cantor → Prop

def exists_admissible : Prop := ∃ s, Admissible s

def independent_meagre : Prop :=
  ∀ {s}, Admissible s → ∀ {A : Set Cantor}, BaireMeasurableSet A →
    (∀ x ∈ A, ∀ y ∈ A, ¬ Edge s x y) → IsMeagre A

def no_countable_borel_coloring : Prop :=
  ∀ {s}, Admissible s → ∀ {ι : Type*} [Countable ι],
    ¬ ∃ c : Cantor → ι, (∀ i, @MeasurableSet Cantor (borel Cantor) {x | c x = i}) ∧
      ∀ x y, Edge s x y → c x ≠ c y

end Expected
end PC2D1.FND06.GZero
