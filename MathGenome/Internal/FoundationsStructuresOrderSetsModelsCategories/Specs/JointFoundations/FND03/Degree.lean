import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Rank
import Mathlib.Order.Atoms
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.SetTheory.Cardinal.Finite

open FirstOrder Set
universe u v w z
namespace Specs.JointFoundations.FND03

def infiniteBooleanDisjoint_type : Prop :=
  ∀ (B : Type w) [BooleanAlgebra B] [Infinite B],
    ∃ f : ℕ → B, (∀ i, f i ≠ ⊥) ∧ Pairwise (fun i j => Disjoint (f i) (f j))

def disjointRepresentatives_type : Prop :=
  ∀ {A : Type w} {B : Type z} [BooleanAlgebra A] [BooleanAlgebra B]
    {ι : Type} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    (q : BoundedLatticeHom A B) (f : ι → A),
    Pairwise (fun i j => Disjoint (q (f i)) (q (f j))) →
    ∃ g : ι → A, (∀ i, g i ≤ f i ∧ q (g i) = q (f i)) ∧
      Pairwise (fun i j => Disjoint (g i) (g j))

/-- Present the quotient by a Boolean homomorphism surjective even on subsets
of X. Its kernel on all definable sets tests the trace on X. -/
def morleyDegreeQuotient_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ}
    {X : Set (Fin n → M)} {α : Ordinal.{w}},
    (univ : Set M).Definable L X → HasMorleyRank_value L X α →
    ∃ (B : Type w) (_ : BooleanAlgebra B)
      (q : BoundedLatticeHom (L.DefinableSet (univ : Set M) (Fin n)) B),
      (∀ b, ∃ Y : L.DefinableSet (univ : Set M) (Fin n), (Y : Set (Fin n → M)) ⊆ X ∧ q Y = b) ∧
      (∀ Y, q Y = ⊥ ↔ ¬ morleyRankGE_value L ((Y : Set (Fin n → M)) ∩ X) α) ∧
      Finite B ∧ 0 < Nat.card {b : B // IsAtom b} ∧
      HasMorleyDegree_value L X α (Nat.card {b : B // IsAtom b})

end Specs.JointFoundations.FND03
