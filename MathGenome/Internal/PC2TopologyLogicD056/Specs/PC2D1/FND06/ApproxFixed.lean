import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PermutationSpace
import Mathlib.Topology.Algebra.Group.Subgroup

namespace PC2D1.FND06.ApproxFixed
open PC2D1.FND06.PermutationSpace
universe u v
variable {L : Type u} {a : L → ℕ} (M : Str a)

abbrev Aut := MulAction.stabilizer SInf M

/-- Induced relational substructures, including the ambient structure on univ. -/
structure Emb (A B : Set ℕ) where
  map : A ↪ B
  rel : ∀ r (t : Fin (a r) → A),
    M r (fun i => t i) = M r (fun i => map (t i))

variable {M} {A B C : Set ℕ}

def Emb.comp (b : Emb M B C) (e : Emb M A B) : Emb M A C where
  map := e.map.trans b.map
  rel r t := (e.rel r t).trans (b.rel r (e.map ∘ t))

def Emb.incl (M : Str a) (h : A ⊆ B) : Emb M A B where
  map := Set.embeddingOfSubset A B h
  rel _ _ := rfl

variable (M)

def Homogeneous : Prop :=
  ∀ (D : Finset ℕ) (e : Emb M D Set.univ),
    ∃ g : Aut M, ∀ x : D, g.val x = (e.map x).val

/-- The age is represented by all finite copies in M. -/
def Ramsey : Prop :=
  ∀ (D E : Finset ℕ) (r : ℕ), 0 < r → ∃ H : Finset ℕ,
    ∀ c : Emb M D H → Fin r, ∃ b : Emb M E H, ∃ i : Fin r,
      ∀ e : Emb M D E, c (b.comp e) = i

def Expected.approxFixed : Prop :=
  ∀ {L : Type u} {a : L → ℕ} (M : Str a), Homogeneous M → Ramsey M →
    ∀ {K : Type v} [TopologicalSpace K] [CompactSpace K] [T2Space K]
      [MulAction (Aut M) K] [ContinuousSMul (Aut M) K]
      (z : K) (F : Finset (Aut M)), 1 ∈ F →
      ∀ W : Set (K × K), IsOpen W → (∀ x, (x,x) ∈ W) →
        ∃ y ∈ MulAction.orbit (Aut M) z, ∀ f ∈ F, (y, f • y) ∈ W

end PC2D1.FND06.ApproxFixed

