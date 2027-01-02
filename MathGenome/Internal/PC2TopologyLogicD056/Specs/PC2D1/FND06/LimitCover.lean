import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Cover

namespace PC2D1.FND06.LimitCover
open GameRules Cover
open PC2D1.FND05.SequenceTrees (initial body)
universe u v w

def Induces {M : Type u} {N : Type v} {S : Game M} {T : Game N} {k : ℕ}
    (π : Projection k S T) (f : body S.tree → body T.tree) : Prop :=
  ∀ x n, (π.project ⟨initial x.val n, x.property n⟩).val = initial (f x).val n

namespace Expected
def branch : Prop :=
  ∀ {M : Type u} {N : Type v} [TopologicalSpace M] [DiscreteTopology M]
    [TopologicalSpace N] [DiscreteTopology N] {S : Game M} {T : Game N} {k : ℕ}
    (π : Projection k S T), ∃ f, Induces π f ∧ Continuous f

def win : Prop :=
  ∀ {M : Type u} {N : Type v} {S : Game M} {T : Game N} {k : ℕ}
    (C : KCover k S T) (f : body S.tree → body T.tree), Induces C.toProjection f →
    (∀ x, x.val ∈ S.payoff ↔ (f x).val ∈ T.payoff) →
    ∀ p (A : Strategies S p), Winning S p A.val →
      Winning T p ((C.transfer p).send A).val

def compose : Prop :=
  ∀ {M : Type u} {N : Type v} {O : Type w} {S : Game M} {T : Game N} {U : Game O}
    {k l : ℕ} (C : KCover k S T) (D : KCover l T U),
    ∃ E : KCover (min k l) S U,
      (∀ s, E.project s = D.project (C.project s)) ∧
      ∀ p A, (E.transfer p).send A = (D.transfer p).send ((C.transfer p).send A)

/-- Each leg is itself stable through 2(k+i), including the strategy restrictions.
The commuting equations give all finite composites, and each transfer lifts
every compatible run by the KCover contract. -/
def tower : Prop :=
  ∀ (k : ℕ) (M : ℕ → Type u) (T : ∀ i, Game (M i))
    (C : ∀ i, KCover (k+i) (T (i+1)) (T i)),
    ∃ (L : Type u) (S : Game L) (D : ∀ i, KCover (k+i) S (T i)),
      (∀ i s, (D i).project s = (C i).project ((D (i+1)).project s)) ∧
      ∀ i p A, ((D i).transfer p).send A =
        ((C i).transfer p).send (((D (i+1)).transfer p).send A)
end Expected
end PC2D1.FND06.LimitCover
