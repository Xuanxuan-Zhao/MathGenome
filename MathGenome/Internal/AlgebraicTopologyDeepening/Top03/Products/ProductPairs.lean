import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.ProductPairs
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.RelativeCupProduct

/-!
The relative product uses the ordinary singular complexes, their relative cokernels,
and their full linear duals from P202. On the product side, `sumQuotient`,
`sumProjection` and `sumToUnion` are the native relative cup product constructions
evaluated on `productSubspaces P Q`.
-/

noncomputable section

open CategoryTheory
open P202Specs.RelativeSingularChains P202Specs.RelativeCupProduct
open P202Specs.SingularChains
open P202Specs.AlexanderWhitney (productSpace productMap firstProjection secondProjection)

namespace Top03.Products

universe u w

/-- The ambient product with the two subspaces `A × Y` and `X × B`. -/
def productSubspaces (P Q : Pair.{w}) : TwoSubspaces.{w} where
  space := productSpace P.space Q.space
  left := {z | z.1 ∈ P.subspace}
  right := {z | z.2 ∈ Q.subspace}

/-- The product of pair maps preserves both subspaces in their given order. -/
def productPairMap {P P' Q Q' : Pair.{w}} (f : P ⟶ P') (g : Q ⟶ Q') :
    (productSubspaces P Q).Map (productSubspaces P' Q') where
  map := productMap f.map g.map
  left := fun _ hz => f.mapsTo hz
  right := fun _ hz => g.mapsTo hz

/-- The projection `(X × Y, A × Y) → (X, A)`. -/
def fstPairMap (P Q : Pair.{w}) : (productSubspaces P Q).leftPair ⟶ P :=
  ⟨firstProjection P.space Q.space, fun _ hz => hz⟩

/-- The projection `(X × Y, X × B) → (Y, B)`. -/
def sndPairMap (P Q : Pair.{w}) : (productSubspaces P Q).rightPair ⟶ Q :=
  ⟨secondProjection P.space Q.space, fun _ hz => hz⟩

theorem productSubspaces_isOpen (P Q : Pair.{w}) (hP : IsOpen P.subspace)
    (hQ : IsOpen Q.subspace) : (productSubspaces P Q).IsOpen :=
  ⟨hP.preimage continuous_fst, hQ.preimage continuous_snd⟩

theorem fstPairMap_natural {P P' Q Q' : Pair.{w}} (f : P ⟶ P') (g : Q ⟶ Q') :
    (productPairMap f g).leftMap ≫ fstPairMap P' Q' = fstPairMap P Q ≫ f :=
  PairMap.ext _ _ rfl

theorem sndPairMap_natural {P P' Q Q' : Pair.{w}} (f : P ⟶ P') (g : Q ⟶ Q') :
    (productPairMap f g).rightMap ≫ sndPairMap P' Q' = sndPairMap P Q ≫ g :=
  PairMap.ext _ _ rfl

/-- In degree `n`, the relation submodule is the sum of the two subspace chain images. -/
theorem sumInclusion_range (R : Type u) [CommRing R] (P Q : Pair.{w}) (n : ℕ) :
    ((sumInclusion R (productSubspaces P Q)).f (n : ℤ) ≫
      (ordinaryNonnegativeIso R R (productSubspaces P Q).space n).hom).hom.range =
      ((chainMap R R (productSubspaces P Q).leftPair.inclusion).f n).hom.range ⊔
        ((chainMap R R (productSubspaces P Q).rightPair.inclusion).f n).hom.range :=
  P202.RelativeCupProduct.sumInclusion_post_range R (productSubspaces P Q) n

end Top03.Products
