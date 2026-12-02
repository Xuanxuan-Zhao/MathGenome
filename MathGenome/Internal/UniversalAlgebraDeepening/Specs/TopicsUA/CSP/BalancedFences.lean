import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.SmoothWalks

namespace TopicsUA.CSP.BalancedFences.Spec

open SmoothWalks.Spec

universe u

/-- A single fence from a vertex of the component has exactly that component as its image. -/
def FenceReach.{v} : Prop :=
  ∀ {α : Type v} [Finite α] {E : α → α → Prop}, smooth E →
    ∀ {a : α} {q : Word}, algebraicLength q = 1 → wordWalk E q a a →
      ∃ c ∈ weakComponent E a, ∃ k r : ℕ,
        ∀ b : α, wordWalk E (fence k r) c b ↔ b ∈ weakComponent E a

/-- One fence works for every ordered pair in the given weak component. -/
def FenceAllPairs.{v} : Prop :=
  ∀ {α : Type v} [Finite α] {E : α → α → Prop}, smooth E →
    ∀ {a : α} {q : Word}, algebraicLength q = 1 → wordWalk E q a a →
      ∃ k r : ℕ, ∀ b ∈ weakComponent E a, ∀ c ∈ weakComponent E a,
        wordWalk E (fence k r) b c

end TopicsUA.CSP.BalancedFences.Spec
