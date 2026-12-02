import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.Basic
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.OperationIdentities

/-! The diagonal witness for a linked fork (V205). -/

namespace TopicsUA.CSP.Bridges.DiagonalWitnessFromLinkedForkSpec

universe u

/-- The incidence relation of the first pair and the third entry of a quadruple. -/
def forkIncidence {A : Type u} (R : Set ((A × A) × (A × A))) :
    Set (Spec.leftProjection R × A) :=
  {q | ∃ d : A, (q.1.val, (q.2, d)) ∈ R}

def exists_ne_mem_diagonal_of_linked_fork : Prop :=
  ∀ {A : Type u} [Finite A] [Nontrivial A] {n : Nat} {w : (Fin n → A) → A}
    {R : Set ((A × A) × (A × A))},
    OperationIdentitiesSpec.specialWNU w →
    let M := OperationIdentitiesSpec.algebra w
    AbsorptionSpec.compatible (M.prod M) (M.prod M) R →
    Spec.IsReflexive R →
    (∀ p q, (p, q) ∈ R → (p.1 = p.2 ↔ q.1 = q.2)) →
    (∀ p q, (p, q) ∈ R → (q, p) ∈ R) →
    (∀ p ∈ Spec.leftProjection R, (p, p) ∈ R ∧ (p.swap, p.swap) ∈ R) →
    (∀ b c : A, (AbsorptionSpec.bipartiteGraph (forkIncidence R)).Reachable (.inr b) (.inr c)) →
    ∃ a b : A, a ≠ b ∧ (a, b) ∈ Spec.diagonal R

end TopicsUA.CSP.Bridges.DiagonalWitnessFromLinkedForkSpec
