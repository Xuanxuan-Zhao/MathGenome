import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C04_01

namespace PC2D1.FND06.C04_03
open PC2D1.FND05.SequenceTrees
universe u

def tailEq (n : ℕ) : Setoid Cantor where
  r x y := ∀ i ≥ n, x i = y i
  iseqv := ⟨fun _ _ _ => rfl, fun h i hi => (h i hi).symm,
    fun h k i hi => (h i hi).trans (k i hi)⟩

def E0 : Setoid Cantor where
  r x y := ∃ n, (tailEq n).r x y
  iseqv := by
    refine ⟨fun x => ⟨0, (tailEq 0).refl x⟩, ?_, ?_⟩
    · rintro x y ⟨n,h⟩
      exact ⟨n, (tailEq n).symm h⟩
    · rintro x y z ⟨n,h⟩ ⟨m,k⟩
      exact ⟨max n m, fun i hi =>
        (h i (le_trans (le_max_left _ _) hi)).trans (k i (le_trans (le_max_right _ _) hi))⟩

def Hyperfinite {X : Type u} [MeasurableSpace X] (E : Setoid X) : Prop :=
  ∃ F : ℕ → Setoid X, (∀ n, MeasurableSet {p : X × X | (F n).r p.1 p.2}) ∧
    (∀ n x, Set.Finite {y | (F n).r x y}) ∧
    (∀ n m, n ≤ m → ∀ x y, (F n).r x y → (F m).r x y) ∧
    ∀ x y, E.r x y ↔ ∃ n, (F n).r x y

namespace Expected
def tailEqType := ℕ → Setoid Cantor
def E0Type := Setoid Cantor
def HyperfiniteType := {X : Type u} → [MeasurableSpace X] → Setoid X → Prop
def E0_iff : Prop := ∀ x y, E0.r x y ↔ Set.Finite {i | x i ≠ y i}
def countable_class : Prop := ∀ x, Set.Countable {y | E0.r x y}
def graph_fsigma : Prop := ∃ F : ℕ → Set (Cantor × Cantor), (∀ n, IsClosed (F n)) ∧
  {p : Cantor × Cantor | E0.r p.1 p.2} = ⋃ n, F n
def hyperfinite_E0 : Prop := Hyperfinite E0
def not_smooth : Prop := ¬ C04_01.Smooth E0
end Expected
end PC2D1.FND06.C04_03
