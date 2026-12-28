import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PoleFiltration
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace JointFoundations.FND03.Valued
open Submodule Set
universe u

/-- Positive layers are indexed by their actual pole bound. The dummy layer
zero is empty, since the constant basis vector is supplied separately. -/
def PoleLayer {k R : Type u} [Field k] [Field R] [Algebra k R]
    (V : ℕ → Submodule k R) (n : ℕ) (s : Set R) : Prop :=
  s ⊆ (V n : Set R) ∧ LinearIndepOn k (V (n-1)).mkQ s ∧
    (V (n-1)).mkQ '' (V n : Set R) ⊆ span k ((V (n-1)).mkQ '' s)

def Laws.frobenius_basis : Prop :=
  ∀ (k R : Type u) [Field k] [Field R] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [Algebra k R] [Algebra (RatFunc k) R] [IsScalarTower k (RatFunc k) R]
    [FiniteDimensional (RatFunc k) R] [Algebra.IsSeparable (RatFunc k) R],
    ∃ (e : ∀ A : FunctionPlace k R, Gamma A.val ≃+o ℤ)
      (V : ℕ → Submodule k R) (S : ℕ → Set R) (B : Set R),
      (∀ n x, x ∈ V n ↔ poleBound k R e n x) ∧ S 0 = ∅ ∧
      (∀ n, PoleLayer V n (S n)) ∧
      (∀ n, (fun x : R => x ^ p) '' S n ⊆ S (p*n)) ∧
      B = insert 1 (⋃ n, S n) ∧ LinearIndepOn k id B ∧ span k B = ⊤ ∧
      (∀ x ∈ B, x ≠ 1 → x ∉ range (algebraMap k R)) ∧
      BijOn (fun z : R × ℕ => z.1 ^ (p ^ z.2))
        ((B \ ((fun x : R => x ^ p) '' B)) ×ˢ univ) (B \ {1}) ∧
      (span k (insert 1 ((fun x : R => x ^ p) '' B)) : Set R) =
        range (fun x : R => x ^ p)
end JointFoundations.FND03.Valued
