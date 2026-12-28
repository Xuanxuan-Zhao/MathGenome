import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace JointFoundations.FND03

/-- The nontrivial inclusion of D ∩ nG = nD. -/
def Pure {G : Type*} [AddCommGroup G] (D : AddSubgroup G) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ g : G, n • g ∈ D → ∃ d : D, n • (d : G) = n • g

def pureEquationsType : Prop :=
  ∀ {G : Type*} [AddCommGroup G] (D : AddSubgroup G), Pure D →
    ∀ {I J : Type*} [Finite I] [Fintype J] (A : I → J → ℤ) (b : I → D),
      (∃ x : J → G, ∀ i, ∑ j, A i j • x j = (b i : G)) →
      ∃ y : J → D, ∀ i, ∑ j, A i j • y j = b i

end JointFoundations.FND03
