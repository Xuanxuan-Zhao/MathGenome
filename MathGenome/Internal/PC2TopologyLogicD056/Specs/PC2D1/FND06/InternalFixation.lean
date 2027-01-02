import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalStages
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.FixedDelta

open JointFoundations.FND02 JointFoundations.FND02.Core
universe u
namespace PC2D1.FND06.InternalFixation
open InternalIteration
variable {M : Type u} [Nonempty M] (E : M → M → Prop)

/-- Rank is computed in the ambient universe by its definable rank recursion. -/
def AtRank (x a : M) : Prop :=
  ∃ R, Rank.ranks E R ∧ Reflection.Def₂ E R ∧ R x a

def WoodinAt (o t i δ : M) : Prop :=
  ∃ h : Domain E o t i δ,
    Woodin.IsWoodin (fun x y : {z // Domain E o t i z} => E x.val y.val) ⟨δ,h⟩

structure Result (o t h δ θ : M) : Prop where
  woodin : ∀ i, Node E o t i → WoodinAt E o t i δ
  delta : ∀ i j, Ancestor E o t i j → Map E o t i j δ δ
  low : ∀ i j, Ancestor E o t i j → ∀ x, Domain E o t i x →
    ∀ a, AtRank E x a → Le E a θ → Map E o t i j x x
  root : ∀ z, Zero E z → ∀ j, Node E o t j →
    ∀ x a, AtRank E x a → Le E a θ → Map E o t z j x x
  edge : ∀ i j b k r g, E i h → Next E i j → Active E t i b k r g →
    ∀ x, Domain E o t b x → ∀ a, AtRank E x a → E a k → Map E o t b j x x

namespace Expected
def fixed : Prop :=
  ∀ {V : Type u} [Nonempty V] (r : V → V → Prop), SetTheory.models r Core.ZFC →
    ∀ o, Omega.leastInductive r o → ∀ t h, InternalIteration.Finite r o t h →
    ∀ δ θ, Woodin.IsWoodin r δ → isOrdSet r θ → r θ δ →
    (∀ i b k s g, r i h → Active r t i b k s g → r θ k ∧ r s δ) →
    Result r o t h δ θ
end Expected
end PC2D1.FND06.InternalFixation
