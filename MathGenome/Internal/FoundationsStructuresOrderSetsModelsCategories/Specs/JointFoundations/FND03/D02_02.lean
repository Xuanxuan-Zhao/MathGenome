import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D02_01

open FirstOrder FirstOrder.Language Set
universe u v w z
namespace JointFoundations.FND03

/-- The same formula names the distinguished strict order in both structures. -/
def NamesLT {L : Language.{u,v}} (R : L.Formula (Fin 2)) (M : Type w)
    [L.Structure M] [LinearOrder M] : Prop :=
  ∀ x y : M, R.Realize ![x,y] ↔ x < y

def PieceBound {M : Type w} [LinearOrder M] (S : Set M) (r : ℕ) : Prop :=
  ∃ D : Finset M, ∃ I : Finset (Set M), D.card ≤ r ∧ I.card ≤ r+1 ∧
    (∀ U ∈ I, ∃ a b : WithBotTop M, a < b ∧ U = openInterval a b) ∧
    S = (D : Set M) ∪ ⋃₀ (I : Set (Set M))

end JointFoundations.FND03

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def uniformPieces_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M],
    OMinimal L M → ∀ {m : ℕ} (φ : L.Formula (Fin (m+1))), ∃ r : ℕ,
    ∀ (N : Type z) [L.Structure N] [N ⊨ L.completeTheory M] [LinearOrder N],
    ∀ R : L.Formula (Fin 2), NamesLT R M → NamesLT R N →
    ∀ p : Fin m → N, PieceBound {x : N | φ.Realize (Fin.snoc p x)} r

def elementaryOMinimal_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M],
    OMinimal L M → ∀ (R : L.Formula (Fin 2)), NamesLT R M →
    ∀ (N : Type z) [L.Structure N] [Nonempty N], M ≅[L] N →
    ∃ _ord : LinearOrder N, NamesLT R N ∧ OMinimal L N

end Specs.JointFoundations.FND03
