import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GameRules
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C03_03

namespace PC2D1.FND06.CategoryGame
open FND05.SequenceTrees GameRules Spaces Set TopologicalSpace
open scoped List
universe u
abbrev Move := ℕ × ℕ
abbrev History := Word Move
variable {X : Type u}

def region (B : ℕ → Set X) (s : History) : Set X :=
  match s.getLast? with
  | none => univ
  | some a => B a.1

def digits (r : Stream Move) : Baire := fun n => (r (2*n)).2

def domainOpen [TopologicalSpace X] (A : Set X) : Set X :=
  ⋃₀ {U | IsOpen U ∧ IsMeagre (U \ A)}

def localized [TopologicalSpace X] (F : Set (X × Baire)) :=
  F ∩ ((domainOpen (dom F))ᶜ ×ˢ univ)

variable [MetricSpace X]

def step (B : ℕ → Set X) (s : History) (a : Move) : Prop :=
  (B a.1).Nonempty ∧ closure (B a.1) ⊆ region B s ∧
  (∀ x ∈ B a.1, ∀ y ∈ B a.1, dist x y ≤ (1/2 : ℝ) ^ (s.length / 2)) ∧
  (turn s = .II → a.2 = 0)

def legal (B : ℕ → Set X) (t : History) : Prop :=
  ∀ s a, s ++ [a] <+: t → step B s a

def Rules (B : ℕ → Set X) (F : Set (X × Baire)) (G : Game Move) : Prop :=
  G.tree.val = {s | legal B s} ∧
  G.payoff = {r | r ∈ body G.tree ∧ ∃ x, (∀ n, x ∈ B (r n).1) ∧ (x, digits r) ∈ F}

namespace Expected
def existsBasis : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] [Nonempty X],
    ∃ B : ℕ → Set X, IsTopologicalBasis (range B)

def existsGame : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Nonempty X] {B : ℕ → Set X},
    IsTopologicalBasis (range B) → ∀ F : Set (X × Baire), ∃ G, Rules B F G

def limit : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] {B : ℕ → Set X}
    {F : Set (X × Baire)} {G}, Rules B F G →
    ∃ f : body G.tree → X × Baire, Continuous f ∧ ∀ r,
      (∃! x, ∀ n, x ∈ B (r.val n).1) ∧ (∀ n, (f r).1 ∈ B (r.val n).1) ∧
      (f r).2 = digits r.val ∧ (r.val ∈ G.payoff ↔ f r ∈ F)

def first : Prop :=
  ∀ {X : Type u} [MetricSpace X] {B : ℕ → Set X}, IsTopologicalBasis (range B) →
    ∀ {F : Set (X × Baire)} {G}, Rules B F G → ∀ {S}, Winning G .I S →
      ∀ a, [a] ∈ S.val → IsOpen (B a.1) ∧ (B a.1).Nonempty ∧ IsMeagre (B a.1 \ dom F)

def second : Prop :=
  ∀ {X : Type u} [MetricSpace X] {B : ℕ → Set X}, IsTopologicalBasis (range B) →
    ∀ {F : Set (X × Baire)} {G}, Rules B F G → ∀ {S}, Winning G .II S → IsMeagre (dom F)

def bp : Prop :=
  ∀ {X : Type u} [MetricSpace X] [PolishSpace X] {B : ℕ → Set X},
    IsTopologicalBasis (range B) → ∀ {F : Set (X × Baire)} {G},
    Rules B (localized F) G → Determined G → BaireMeasurableSet (dom F)
end Expected
end PC2D1.FND06.CategoryGame
