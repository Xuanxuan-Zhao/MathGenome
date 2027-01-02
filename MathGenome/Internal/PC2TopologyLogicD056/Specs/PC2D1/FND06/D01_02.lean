import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Projective

namespace PC2D1.FND06.D01_02.Expected
open PC2D1.FND05.SequenceTrees Projective Spaces
universe u v

def universal_sigma : Prop :=
  ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [Uncountable Y] (n : ℕ+),
    ∃ U : Set (Y × X), sigma n U ∧
      ∀ A : Set X, sigma n A ↔ ∃ y, A = sectionAt U y

def universal_pi : Prop :=
  ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [Uncountable Y] (n : ℕ+),
    ∃ U : Set (Y × X), pi n U ∧
      ∀ A : Set X, pi n A ↔ ∃ y, A = sectionAt U y

def strictness : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] [Uncountable X] (n : ℕ+),
    ({A : Set X | delta n A} ⊂ {A | sigma n A}) ∧
    ({A : Set X | sigma n A} ⊂ {A | delta (n+1) A}) ∧
    ({A : Set X | delta n A} ⊂ {A | pi n A}) ∧
    ({A : Set X | pi n A} ⊂ {A | delta (n+1) A})

def countable_union_example : Prop :=
  ∃ F : ℕ → Set (ℕ × Baire),
    (∀ i, projective (F i) ∧ F i ⊆ {p | p.1 = i}) ∧
    (∀ n : ℕ+, sigma n (sectionAt (⋃ i, F i) (n.val - 1)) ∧
      ¬ pi n (sectionAt (⋃ i, F i) (n.val - 1))) ∧
    ¬ projective (⋃ i, F i)

end PC2D1.FND06.D01_02.Expected
