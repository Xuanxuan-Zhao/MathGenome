import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CohomologyRing
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.WedgeHomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.GoodPairQuotient
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.HomologyCrossProduct

noncomputable section

open CategoryTheory Opposite
open scoped DirectSum TensorProduct

universe u w

namespace JointGeometry.FieldProducts.Specs

open Homology.Specs
open P202Specs.AlexanderWhitney (Diagonal productSpace)
open P202Specs.WedgeHomology (BasedSpace IsVertex)
open P202Specs.GoodPairQuotient (quotientSpace quotientPair quotientPairMap)
open P202.Cellular (CWStructure)
open Top03Specs.HomologyCrossProduct (unionPair)

variable (K : Type u) [Field K]

/-- A finite-dimensional factor in every degree, with no boundedness assumption. -/
def FiniteFactor (X Y : TopCat.{w}) : Prop :=
  (∀ n : ℕ, FiniteDimensional K (H K X n)) ∨
    (∀ n : ℕ, FiniteDimensional K (H K Y n))

abbrev CohomologySum (X Y : TopCat.{w}) (n : ℕ) :=
  ⨁ i : Diagonal n, (HC K X i.val.1 ⊗[K] HC K Y i.val.2)

abbrev pointPair (X : BasedSpace.{w}) : Pair.{w} := ⟨X.space, {X.base}⟩

abbrev wedgePair (X Y : BasedSpace.{w}) : Pair.{w} :=
  unionPair (pointPair X) (pointPair Y)

abbrev smashSpace (X Y : BasedSpace.{w}) : TopCat.{w} :=
  quotientSpace (wedgePair X Y)

/-- Reduced cohomology in the relative-to-basepoint model, also in degree zero. -/
abbrev BasedCohomologySum (X Y : BasedSpace.{w}) (n : ℕ) :=
  ⨁ i : Diagonal n, (HCR K (pointPair X) i.val.1 ⊗[K] HCR K (pointPair Y) i.val.2)

abbrev forget (P : Pair.{w}) (n : ℕ) := P202Specs.RelativeCupProduct.forget K P n

def productKunneth_type : Prop :=
  ∀ (K : Type u) [Field K] (X Y : TopCat.{w}), FiniteFactor K X Y → ∀ n : ℕ,
    ∃ e : CohomologySum K X Y n ≃ₗ[K] HC K (productSpace X Y) n,
      ∀ (i : Diagonal n) (a : HC K X i.val.1) (b : HC K Y i.val.2),
        e (DirectSum.lof K _ _ i (a ⊗ₜ[K] b)) =
          i.property ▸ cohomologyCross K X Y i.val.1 i.val.2 a b

/-- The reduced exterior product pulls back along the collapse to the exterior
cup of the underlying ordinary classes. The quotient pair has one point as
its second term, since the axes are nonempty. -/
def smashKunneth_type : Prop :=
  ∀ (K : Type u) [Field K] (X Y : BasedSpace.{w})
    [CWStructure X.space] [CWStructure Y.space], IsVertex X → IsVertex Y →
    FiniteFactor K X.space Y.space → ∀ n : ℕ,
    ∃ e : BasedCohomologySum K X Y n ≃ₗ[K] HCR K (quotientPair (wedgePair X Y)) n,
      ∀ (i : Diagonal n) (a : HCR K (pointPair X) i.val.1) (b : HCR K (pointPair Y) i.val.2),
        forget K (wedgePair X Y) n
          ((relativeCohomologyFunctor K (n : ℤ)).map (quotientPairMap (wedgePair X Y)).op
            (e (DirectSum.lof K _ _ i (a ⊗ₜ[K] b)))) =
          i.property ▸ cohomologyCross K X.space Y.space i.val.1 i.val.2
            (forget K (pointPair X) i.val.1 a) (forget K (pointPair Y) i.val.2 b)

end JointGeometry.FieldProducts.Specs
