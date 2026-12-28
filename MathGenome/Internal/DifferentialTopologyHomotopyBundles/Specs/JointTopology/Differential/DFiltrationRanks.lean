import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Homology
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
open CategoryTheory P202Specs.SingularChains P202Specs.RelativeSingularChains
open Module Finset
namespace JointTopology.FiltrationRanks
universe u w
variable (k : Type u) [Field k]

abbrev H (X : TopCat.{w}) (j : ℕ) := homology k k X (j : ℤ)
abbrev R (P : Pair.{w}) (j : ℕ) := relativeHomology k k P (j : ℤ)
def b (X : TopCat.{w}) (j : ℕ) := finrank k (H k X j)

def countStep (a : Option ℕ) (j : ℕ) : ℕ := if a = some j then 1 else 0

def Step (n : ℕ) (P : Pair.{w}) (a : Option ℕ) : Prop :=
  ∀ j : ℕ, (a = some j → j ≤ n ∧ Nonempty (R k P j ≃ₗ[k] k)) ∧
    (a ≠ some j → Subsingleton (R k P j))

abbrev SES (P : Pair.{w}) := (sequence (ordinaryFunctor k k) P).ShortExact

def rho (P : Pair.{w}) (h : SES k P) (j : ℕ) : ℕ :=
  finrank k (LinearMap.range (h.δ (j : ℤ) ((j : ℤ) - 1) (by
    change (j : ℤ) - 1 + 1 = j
    omega)).hom)

def counts (a : ℕ → Option ℕ) (l j : ℕ) := ∑ i ∈ range l, countStep (a i) j

/-- Polynomial identities are expressed at every coefficient. The two losses
in degree j are the outgoing rank in degree j and the incoming rank from j+1. -/
def ranks_type : Prop :=
  ∀ (k : Type u) [Field k] (n l : ℕ) (X : ℕ → TopCat.{w}) (P : ℕ → Pair.{w})
    (a : ℕ → Option ℕ), IsEmpty (X 0) →
    (∀ i < l, Nonempty ((P i).sub ≅ X i) ∧ Nonempty ((P i).space ≅ X (i+1)) ∧
      Step k n (P i) (a i)) →
    (∀ i ≤ l, ∀ j, FiniteDimensional k (H k (X i) j) ∧
      (n < j → Subsingleton (H k (X i) j))) ∧
    ∃ h : ∀ i, SES k (P i),
      (∀ i < l, rho k (P i) (h i) 0 = 0 ∧
        ∀ j, (a i ≠ some j → rho k (P i) (h i) j = 0) ∧
          b k (X (i+1)) j + rho k (P i) (h i) j + rho k (P i) (h i) (j+1) =
            b k (X i) j + countStep (a i) j) ∧
      ∃ Q : Polynomial ℕ,
        (∀ j, Q.coeff j = ∑ i ∈ range l, rho k (P i) (h i) (j+1)) ∧
        (∀ j ≥ n, Q.coeff j = 0) ∧
        (∀ j, counts a l j = b k (X l) j + Q.coeff j +
          (if j = 0 then 0 else Q.coeff (j-1))) ∧
        ∀ r : ℕ, (∑ j ∈ range (r+1), (-1 : ℤ)^(r-j) *
          ((counts a l j : ℤ) - b k (X l) j)) = Q.coeff r
end JointTopology.FiltrationRanks
