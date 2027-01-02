import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.FiniteColors

namespace PC2D1.FND06.D02_09

/-- Every periodic walk has an immediate reversal. In a simple undirected
graph this excludes cycles of every length, since a cycle can be repeated. -/
def Acyclic {X : Type} (G : Set (X × X)) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ f : ℕ → X, (∀ i, f (i+k) = f i) →
    (∀ i, (f i, f (i+1)) ∈ G) → ∃ i, f i = f (i+2)

def Colorable {X : Type} [MeasurableSpace X] (G : Set (X × X)) (m : ℕ) : Prop :=
  ∃ c : X → Fin m, Measurable c ∧ ∀ x y, (x,y) ∈ G → c x ≠ c y

def Expected.realize : Prop :=
  ∀ n m : ℕ, 1 ≤ n → 2 ≤ m → m ≤ n+1 →
    ∃ (X : Type) (inst : MeasurableSpace X) (_ : StandardBorelSpace X)
      (G : Set (X × X)), MeasurableSet G ∧
      (∀ x, (x,x) ∉ G) ∧ (∀ x y, (x,y) ∈ G → (y,x) ∈ G) ∧
      (∀ x, (Spaces.sectionAt G x).Finite ∧ (Spaces.sectionAt G x).ncard = n) ∧
      Acyclic G ∧ Colorable G m ∧ ∀ r < m, ¬ Colorable G r

end PC2D1.FND06.D02_09
