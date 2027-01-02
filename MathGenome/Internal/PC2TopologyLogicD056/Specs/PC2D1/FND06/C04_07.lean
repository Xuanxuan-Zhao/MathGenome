import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.FreeShift

namespace PC2D1.FND06.C04_07
open ShiftCode FreeShift C04_01
universe u

def fullOrbit (x y : F₂ → Bool) : Prop := ∃ g : F₂, shift g x = y

namespace Expected

def universal : Prop :=
  StandardBorelSpace (F₂ → Bool) ∧
  MeasurableSet {p : (F₂ → Bool) × (F₂ → Bool) | fullOrbit p.1 p.2} ∧
  (∀ x, Set.Countable {y | fullOrbit x y}) ∧
  ∃ he : Equivalence fullOrbit,
    ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (E : Setoid X),
      MeasurableSet {p : X × X | E.r p.1 p.2} →
      (∀ x, Set.Countable {y | E.r x y}) → BorelReducible E ⟨fullOrbit, he⟩

def freeUniversal : Prop :=
  MeasurableSet {v : F₂ → Bool | FreePoint v} ∧ StandardBorelSpace Vertex ∧
  MeasurableSet {p : Vertex × Vertex | orbit p.1 p.2} ∧
  (∀ x, Set.Countable {y | orbit x y}) ∧
  (∃ G : SimpleGraph Vertex, Treeing orbit G) ∧
  ∃ he : Equivalence orbit,
    ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (E : Setoid X),
      MeasurableSet {p : X × X | E.r p.1 p.2} →
      (∀ x, Set.Countable {y | E.r x y}) →
      ∀ G : SimpleGraph X, Treeing E.r G → BorelReducible E ⟨orbit, he⟩

end Expected
end PC2D1.FND06.C04_07
