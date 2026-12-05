import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.ProductPairs
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.TensorQuotient
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.EilenbergZilber
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.RelativeCupProduct

/-! Relative Alexander–Whitney and shuffle for arbitrary pairs. -/

noncomputable section

open CategoryTheory HomologicalComplex
open P202Specs.RelativeSingularChains P202Specs.SingularChains
open P202Specs.RelativeCupProduct
open Top03Specs.TensorQuotient (relativeTotal tensorProjection relativeTotalMap)
open Top03.Products.Expected (productSubspaces productPairMap)

namespace Top03Specs.QuotientEZ

universe u v
variable (R : Type u) [CommRing R]

abbrev relativeTensor (P Q : Pair.{v}) :=
  (relativeTotal R P Q).extend (degreeEmbedding 0)

/-- The comparison maps are fixed by the equations with the actual absolute
maps and the two quotient projections. Both homotopies concern these maps. -/
structure Comparison where
  aw (P Q : Pair.{v}) : sumQuotient R (productSubspaces P Q) ⟶ relativeTensor R P Q
  shuffle (P Q : Pair.{v}) : relativeTensor R P Q ⟶ sumQuotient R (productSubspaces P Q)
  aw_projection (P Q : Pair.{v}) :
    sumProjection R (productSubspaces P Q) ≫ aw P Q =
      extendMap (P202.EilenbergZilber.comparison R P.space Q.space).toTensor (degreeEmbedding 0) ≫
        extendMap (tensorProjection R P Q) (degreeEmbedding 0)
  shuffle_projection (P Q : Pair.{v}) :
    extendMap (tensorProjection R P Q) (degreeEmbedding 0) ≫ shuffle P Q =
      extendMap (P202.EilenbergZilber.comparison R P.space Q.space).fromTensor
        (degreeEmbedding 0) ≫ sumProjection R (productSubspaces P Q)
  aw_natural {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :
    P202.RelativeCupProduct.sumChainMap R (productPairMap f g) ≫ aw P' Q' =
      aw P Q ≫ extendMap (relativeTotalMap R f g) (degreeEmbedding 0)
  shuffle_natural {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :
    extendMap (relativeTotalMap R f g) (degreeEmbedding 0) ≫ shuffle P' Q' =
      shuffle P Q ≫ P202.RelativeCupProduct.sumChainMap R (productPairMap f g)
  aw_shuffle (P Q : Pair.{v}) : Homotopy (aw P Q ≫ shuffle P Q) (𝟙 _)
  shuffle_aw (P Q : Pair.{v}) : Homotopy (shuffle P Q ≫ aw P Q) (𝟙 _)

def comparison_type : Prop :=
  ∀ (R : Type u) [CommRing R], Nonempty (Comparison.{u,v} R)

end Top03Specs.QuotientEZ
