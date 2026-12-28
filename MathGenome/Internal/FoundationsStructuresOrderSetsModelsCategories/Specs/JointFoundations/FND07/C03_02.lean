import Mathlib.Order.GaloisConnection.Basic

namespace Specs.JointFoundations.FND07
universe p q

def preserveExistingBounds : Prop :=
  ∀ {P : Type p} {Q : Type q} [PartialOrder P] [PartialOrder Q]
    {l : P → Q} {u : Q → P}, GaloisConnection l u →
    (∀ (S : Set P) (a : P), IsLUB S a → IsLUB (l '' S) (l a)) ∧
    (∀ (T : Set Q) (b : Q), IsGLB T b → IsGLB (u '' T) (u b))

def upperAdjointCriterion : Prop :=
  ∀ {P : Type p} {Q : Type q} [CompleteLattice P] [CompleteLattice Q] (l : P → Q),
    ((∃ u : Q → P, GaloisConnection l u) ↔
      ∀ S : Set P, l (sSup S) = sSup (l '' S)) ∧
    ((∀ S : Set P, l (sSup S) = sSup (l '' S)) →
      GaloisConnection l (fun y => sSup {x | l x ≤ y}))

def lowerAdjointCriterion : Prop :=
  ∀ {P : Type p} {Q : Type q} [CompleteLattice P] [CompleteLattice Q] (u : Q → P),
    ((∃ l : P → Q, GaloisConnection l u) ↔
      ∀ T : Set Q, u (sInf T) = sInf (u '' T)) ∧
    ((∀ T : Set Q, u (sInf T) = sInf (u '' T)) →
      GaloisConnection (fun x => sInf {y | x ≤ u y}) u)

def adjointFormulas : Prop :=
  ∀ {P : Type p} {Q : Type q} [CompleteLattice P] [CompleteLattice Q]
    {l : P → Q} {u : Q → P}, GaloisConnection l u →
    (∀ y, u y = sSup {x | l x ≤ y}) ∧ (∀ x, l x = sInf {y | x ≤ u y})

end Specs.JointFoundations.FND07
