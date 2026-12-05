import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.AbsoluteProductAlgebra
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.RelativeHomologyKunneth
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Cohomological Künneth over a field for two open pairs, TOP-03 Theorem 1.6. -/

noncomputable section

open CategoryTheory
open scoped DirectSum TensorProduct
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.RelativeCupProduct (HR relativePullback)
open P202Specs.GoodPairQuotient (emptyPair)
open P202Specs.AlexanderWhitney (Diagonal productSpace)
open Top03.Products.Expected (productPairMap)
open Top03Specs.HomologyCrossProduct (unionPair)
open Top03Specs.RelativeHomologyKunneth (H OpenPair)

namespace Top03Specs.RelativeCohomologyKunneth

universe u v

variable (k : Type u) [Field k]

/-- A single choice of factor has finite-dimensional homology in all degrees. -/
def FiniteFactor (P Q : Pair.{v}) : Prop :=
  (∀ n : ℕ, FiniteDimensional k (H k P n)) ∨ (∀ n : ℕ, FiniteDimensional k (H k Q n))

abbrev CohomologySummand (P Q : Pair.{v}) (i : ℕ × ℕ) :=
  HR k P i.1 ⊗[k] HR k Q i.2

abbrev CohomologySum (P Q : Pair.{v}) (n : ℕ) :=
  ⨁ i : Diagonal n, CohomologySummand k P Q i.val

/-- The linear map induced by the relative cohomology cross product on every summand. -/
def crossSum (P Q : OpenPair.{v}) (n : ℕ) :
    CohomologySum k P.val Q.val n →ₗ[k] HR k (unionPair P.val Q.val) n :=
  DirectSum.toModule k _ _ fun i =>
    cast (congrArg (fun m => CohomologySummand k P.val Q.val i.val →ₗ[k]
      HR k (unionPair P.val Q.val) m) i.property)
      (CohomologyCrossProduct.product k P.val Q.val P.property Q.property i.val.1 i.val.2)

/-- Pullback in each summand of the diagonal. -/
def pullbackSum {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') (n : ℕ) :
    CohomologySum k P' Q' n →ₗ[k] CohomologySum k P Q n :=
  DirectSum.lmap fun i : Diagonal n =>
    TensorProduct.map (relativePullback k f i.val.1) (relativePullback k g i.val.2)

namespace Absolute

open Top03Specs.AbsoluteProductAlgebra

local instance ordinaryGradedRing (X : TopCat.{v}) : DirectSum.GRing (P202Specs.CupProduct.H k X) :=
  ((cupRing k).ring X).gradedRing

local instance ordinaryGradedAlgebra (X : TopCat.{v}) :
    DirectSum.GAlgebra k (P202Specs.CupProduct.H k X) :=
  ((cupRing k).ring X).algebra

/-- The full direct sum of the canonical maps is a graded algebra equivalence.
ProductAlgebra specifies the Koszul multiplication and the tensor unit. -/
def IsGradedEquivalence (X Y : TopCat.{v}) : Prop :=
  ∃ A : ProductAlgebra k X Y,
    letI := A.gradedRing
    letI := A.algebra
    ∃ e : Total k X Y ≃ₐ[k] P202Specs.CupProduct.HStar k (productSpace X Y),
      e.toLinearMap = crossTotal k X Y ∧
      ∀ (n : ℕ) (x : Grade k X Y n),
        e (DirectSum.of (Grade k X Y) n x) =
          DirectSum.of (P202Specs.CupProduct.H k (productSpace X Y)) n (crossGrade k X Y n x)

end Absolute

def relativeCohomologyKunneth_type : Prop :=
  ∀ (k : Type u) [Field k],
    (∀ (P Q : OpenPair.{v}), FiniteFactor k P.val Q.val → ∀ n : ℕ,
      Function.Bijective (crossSum k P Q n)) ∧
    (∀ {P P' Q Q' : OpenPair.{v}} (f : P.val ⟶ P'.val) (g : Q.val ⟶ Q'.val)
      (n : ℕ),
      (relativePullback k (productPairMap f g).unionMap n).comp (crossSum k P' Q' n) =
        (crossSum k P Q n).comp (pullbackSum k f g n)) ∧
    (∀ (X Y : TopCat.{v}), FiniteFactor k (emptyPair X) (emptyPair Y) →
      Absolute.IsGradedEquivalence k X Y)

end Top03Specs.RelativeCohomologyKunneth
