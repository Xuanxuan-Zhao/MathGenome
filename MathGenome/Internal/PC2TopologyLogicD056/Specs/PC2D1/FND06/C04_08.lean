import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C04_03
import Mathlib.GroupTheory.Perm.Basic

namespace PC2D1.FND06.C04_08
open C04_01 C04_03 PC2D1.FND05.SequenceTrees
universe u

def IsHypersmooth {X : Type u} [MeasurableSpace X] (E : Setoid X) : Prop :=
  ∃ R : ℕ → Setoid X, Monotone R ∧
    (∀ n, MeasurableSet {p : X × X | (R n).r p.1 p.2}) ∧
    (∀ n, Smooth (R n)) ∧ ∀ x y, E.r x y ↔ ∃ n, (R n).r x y

def GeneratedByOne {X : Type u} [MeasurableSpace X] (E : Setoid X) : Prop :=
  ∃ T : Equiv.Perm X, Measurable T ∧ Measurable T.symm ∧
    ∀ x y, E.r x y ↔ ∃ k : ℤ, (T ^ k) x = y

def Expected.cuttingOrbits : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (E : Setoid X),
    MeasurableSet {p : X × X | E.r p.1 p.2} →
    (∀ x, {y | E.r x y}.Countable) →
    (Hyperfinite E ↔ IsHypersmooth E) ∧
    (Hyperfinite E ↔ GeneratedByOne E) ∧
    (Hyperfinite E ↔ BorelReducible E E0) ∧
    (Hyperfinite E ↔ ∃ f : X → Cantor, BorelEmbedding E E0 f)

end PC2D1.FND06.C04_08
