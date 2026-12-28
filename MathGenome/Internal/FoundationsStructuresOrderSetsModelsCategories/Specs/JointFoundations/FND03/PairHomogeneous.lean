import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Pair

open FirstOrder FirstOrder.Language
universe u v w z

namespace JointFoundations.FND03

/-- Equality of complete parameter-free types, also across structures. -/
def SameFiniteType (L : Language.{u,v}) {M : Type w} [L.Structure M]
    {N : Type z} [L.Structure N] {ι : Type} (a : ι → M) (b : ι → N) : Prop :=
  ∀ φ : L.Formula ι, φ.Realize a ↔ φ.Realize b

/-- One may extend a finite elementary correspondence by any finite block.
The empty initial tuple gives transfer of all realized finite types. -/
def ExtendsFiniteMaps (L : Language.{u,v}) (M : Type w) [L.Structure M]
    (N : Type z) [L.Structure N] : Prop :=
  ∀ (n k : ℕ) (a : Fin n → M) (b : Fin n → N), SameFiniteType L a b →
    ∀ c : Fin k → M, ∃ d : Fin k → N,
      SameFiniteType L (Sum.elim a c) (Sum.elim b d)

end JointFoundations.FND03

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def pairHomogeneous_type : Prop :=
  ∀ {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    {N : Type z} [L.Structure N] [Nonempty N] (e : M ↪ₑ[L] N)
    {n m : ℕ} (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M),
    IsVaughtPair_value e δ b →
    ∃ (A : Theory.ModelType.{u,v,w} T) (B : Theory.ModelType.{u,v,z} T)
      (f : A ↪ₑ[L] B) (p : Fin m → A),
      Countable A ∧ Countable B ∧ IsVaughtPair_value f δ p ∧ SameFiniteType L b p ∧
      ExtendsFiniteMaps L A A ∧ ExtendsFiniteMaps L B B ∧
      ∀ (k : ℕ) (c : Fin k → B), ∃ d : Fin k → A, SameFiniteType L c d

end Specs.JointFoundations.FND03
