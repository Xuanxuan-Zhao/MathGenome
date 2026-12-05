import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.CohomologyCrossProduct

/-! Example 1.7, with ordinary point evaluation and the specified relative cross product. -/

noncomputable section

open CategoryTheory
open scoped TensorProduct BigOperators
open P202Specs.SingularChains P202Specs.CohomologyPairs
open P202Specs.CupProduct P202Specs.RelativeCupProduct P202Specs.AlexanderWhitney

namespace Top03Specs.InfiniteRankExample

universe u v

/-- The actual singular zero-simplex at a point. -/
def pointSimplex {D : TopCat.{v}} (x : D) : Simplex D 0 :=
  (simplexEquiv D 0).symm (ContinuousMap.const _ x)

/-- On a class represented by a cocycle, the equivalence evaluates that cocycle
on the basis element at the specified point. -/
def IsPointEvaluation (k : Type u) [Field k] (D : TopCat.{v})
    (e : H k D 0 ≃ₗ[k] (D → k)) : Prop :=
  ∀ (a : (ordinaryCochains k k D).cycles 0) (x : D),
    e ((ordinaryCochains k k D).homologyπ 0 a) x =
      cocycleValue k D 0 a (Finsupp.single (pointSimplex x) 1)

def discreteDegreeZero_type : Prop :=
  ∀ (k : Type u) [Field k] (D : TopCat.{v}) [DiscreteTopology D],
    ∃ e : H k D 0 ≃ₗ[k] (D → k), IsPointEvaluation k D e

abbrev natPair : P202Specs.RelativeSingularChains.Pair.{0} :=
  ⟨TopCat.of ℕ, ∅⟩

abbrev natProduct := Top03.Products.Expected.productSubspaces natPair natPair

/-- The actual degree-zero cross product for the two empty pairs. -/
abbrev crossProduct (k : Type u) [Field k] :=
  Top03Specs.CohomologyCrossProduct.product_value k natPair natPair isOpen_empty isOpen_empty 0 0

def diagonal (k : Type u) [Field k] (z : ℕ × ℕ) : k :=
  if z.1 = z.2 then 1 else 0

/-- The point formula on finite sums, the finite span containing their rows,
and the cohomology class of the diagonal outside the image. -/
def infiniteRankExample_type : Prop :=
  ∀ (k : Type u) [Field k],
    ∃ (e : H k natPair.space 0 ≃ₗ[k] (ℕ → k))
      (e₂ : H k natProduct.space 0 ≃ₗ[k] (ℕ × ℕ → k)),
      IsPointEvaluation k natPair.space e ∧ IsPointEvaluation k natProduct.space e₂ ∧
      Function.Bijective (forget k natPair 0) ∧
      Function.Bijective (forget k natProduct.unionPair 0) ∧
      (∀ (m : ℕ) (a b : Fin m → HR k natPair 0),
        let B := fun l => e (forget k natPair 0 (b l))
        let f := e₂ (forget k natProduct.unionPair 0
          (crossProduct k (∑ l, a l ⊗ₜ[k] b l)))
        (∀ i j : ℕ, f (i,j) = ∑ l, e (forget k natPair 0 (a l)) i * B l j) ∧
        (∀ i : ℕ, (fun j => f (i,j)) ∈ Submodule.span k (Set.range B))) ∧
      LinearIndependent k (fun i (j : ℕ) => diagonal k (i,j)) ∧
      (∃ c : HR k natProduct.unionPair 0,
        e₂ (forget k natProduct.unionPair 0 c) = diagonal k ∧
          c ∉ Set.range (crossProduct k)) ∧
      ¬ Function.Surjective (crossProduct k)

end Top03Specs.InfiniteRankExample
