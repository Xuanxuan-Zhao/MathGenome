import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ShiftCode
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace PC2D1.FND06.FreeShift
open PC2D1.FND05.SequenceTrees ShiftCode
universe u

def Treeing {X : Type u} [MeasurableSpace X] (E : X → X → Prop) (G : SimpleGraph X) : Prop :=
  MeasurableSet {p : X × X | G.Adj p.1 p.2} ∧ G.IsAcyclic ∧
    ∀ x y, E x y ↔ G.Reachable x y

abbrev Vertex := {v : F₂ → Bool // FreePoint v}

def orbit (x y : Vertex) : Prop := ∃ g : F₂, shift g x.val = y.val

def earlier (s t : Cantor) : Prop :=
  ∃ n, (∀ i < n, s i = t i) ∧ s n = false ∧ t n = true

def marked (s : Cantor) : Cantor
  | 0 => true
  | n+1 => s n

namespace Expected

def products : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (E : X → X → Prop),
    Equivalence E → MeasurableSet {p : X × X | E p.1 p.2} →
    (∀ x, Set.Countable {y | E x y}) → ∀ G : SimpleGraph X, Treeing E G →
    ∃ (b : X → Cantor) (i : X → X → ℕ) (e : FreeGroup ℤ ≃* H)
      (c : X → X → H) (v : X → H → Cantor),
      Measurable b ∧ Function.Injective b ∧ Measurable (Function.uncurry i) ∧
      (∀ x y z, G.Adj x y → G.Adj x z → i x y = i x z → y = z) ∧
      (∀ j : ℤ, (e (FreeGroup.of j) : F₂) = ShiftCode.a ^ j * ShiftCode.b * ShiftCode.a ^ (-j)) ∧
      (∀ h, MeasurableSet {p : X × X | c p.1 p.2 = h}) ∧
      (∀ x y, G.Adj x y → earlier (b x) (b y) →
        c x y = e (FreeGroup.of (Nat.pair (i x y) (i y x) : ℤ))) ∧
      (∀ x y z, E x y → E y z → c x z = c x y * c y z) ∧
      (∀ x y z, E x y → E x z → c x y = c x z → y = z) ∧
      Measurable v ∧
      (∀ x y, E x y → v x (c x y) = marked (b y)) ∧
      (∀ x h, (¬ ∃ y, E x y ∧ c x y = h) → v x h = fun _ => false) ∧
      (∀ x y h, shift h (v x) = v y ↔ E x y ∧ h⁻¹ = c x y) ∧
      (∀ x, FreePoint (v x)) ∧
      ∃ f : X → Vertex, Measurable f ∧ (∀ x y, E x y ↔ orbit (f x) (f y)) ∧
        ∀ x (h : H) (n : ℕ), (f x).val (h.val * a ^ (n+1)) = v x h n

def generators : Prop :=
  MeasurableSet {v : F₂ → Bool | FreePoint v} ∧
    ∃ G : SimpleGraph Vertex, Treeing orbit G ∧
      ∀ x y, G.Adj x y ↔ ∃ i : Bool,
        shift (FreeGroup.of i) x.val = y.val ∨ shift (FreeGroup.of i) y.val = x.val

end Expected
end PC2D1.FND06.FreeShift
