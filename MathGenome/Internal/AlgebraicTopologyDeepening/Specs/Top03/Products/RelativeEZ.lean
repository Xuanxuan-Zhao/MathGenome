import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.QuotientEZ

/-! Theorem 1.1 of TOP-03, with ordinary chains in integer grading. -/

noncomputable section

open CategoryTheory Opposite HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.RelativeCupProduct P202Specs.CohomologyPairs
open Top03Specs.QuotientEZ (Comparison relativeTensor)
open Top03Specs.TensorQuotient (tensorProjection relativeTotalMap)
open Top03.Products.Expected (productSubspaces productPairMap)

namespace Top03Specs.RelativeEZ

universe u v
variable (R : Type u) [CommRing R]

abbrev Sum (P Q : Pair.{v}) := sumQuotient R (productSubspaces P Q)
abbrev Union (P Q : Pair.{v}) := ordinary R R (productSubspaces P Q).unionPair

abbrev sumMap {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :=
  P202.RelativeCupProduct.sumChainMap R (productPairMap f g)

abbrev unionMap {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :=
  relativeMap (ordinaryFunctor R R) (productPairMap f g).unionMap

abbrev tensorMap {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :=
  extendMap (relativeTotalMap R f g) (degreeEmbedding 0)

abbrev toUnion (P Q : Pair.{v}) : Sum R P Q ⟶ Union R P Q :=
  sumToUnion R (productSubspaces P Q)

def relativeShuffle_type :=
  ∀ (R : Type u) [CommRing R], Comparison.{u,v} R →
    ∀ P Q : Pair.{v}, relativeTensor R P Q ⟶ Union R P Q

/-- The oriented shuffle on the sum quotient followed by the canonical quotient to the union. -/
def relativeShuffle : relativeShuffle_type.{u,v} :=
  fun R _ e P Q => e.shuffle P Q ≫ toUnion R P Q

variable {R}

/-- The map on full R-linear dual complexes, given by precomposition. -/
abbrev dualMap {K L : ChainComplex (ModuleCat.{max u v} R) ℤ} (f : K ⟶ L) :=
  (dualComplexFunctor R R (.down ℤ)).map f.op

/-- The two isomorphisms are induced by the specified chain map and its full dual. -/
def InducesIsomorphisms {K L : ChainComplex (ModuleCat.{max u v} R) ℤ} (f : K ⟶ L) : Prop :=
  ∀ n : ℤ, IsIso (homologyMap f n) ∧ IsIso (homologyMap (dualMap f) n)

/-- A comparison commutes with pair maps on chains, homology and dual cohomology. -/
structure NaturalSquare {K L K' L' : ChainComplex (ModuleCat.{max u v} R) ℤ}
    (α : K ⟶ L) (α' : K' ⟶ L') (k : K ⟶ K') (l : L ⟶ L') : Prop where
  chain : k ≫ α' = α ≫ l
  homology (n : ℤ) : homologyMap k n ≫ homologyMap α' n =
    homologyMap α n ≫ homologyMap l n
  cohomology (n : ℤ) : homologyMap (dualMap l) n ≫ homologyMap (dualMap α) n =
    homologyMap (dualMap α') n ≫ homologyMap (dualMap k) n

variable (R)

/-- The comparison from the sum quotient and the resulting comparison with the ordinary
relative complex of the union, for the actual descended Alexander–Whitney and shuffle. -/
structure Result (e : Comparison.{u,v} R) : Prop where
  quotient_homotopy (P Q : Pair.{v}) (hP : IsOpen P.subspace) (hQ : IsOpen Q.subspace) :
    ∃ h : HomotopyEquiv (Sum R P Q) (Union R P Q), h.hom = toUnion R P Q
  shuffle_homotopy (P Q : Pair.{v}) (hP : IsOpen P.subspace) (hQ : IsOpen Q.subspace) :
    ∃ h : HomotopyEquiv (relativeTensor R P Q) (Union R P Q),
      h.hom = relativeShuffle R e P Q
  shuffle_projection (P Q : Pair.{v}) :
    extendMap (tensorProjection R P Q) (degreeEmbedding 0) ≫ relativeShuffle R e P Q =
      extendMap (P202.EilenbergZilber.comparison R P.space Q.space).fromTensor
        (degreeEmbedding 0) ≫ projection (ordinaryFunctor R R) (productSubspaces P Q).unionPair
  aw_isomorphisms (P Q : Pair.{v}) : InducesIsomorphisms (e.aw P Q)
  quotientShuffle_isomorphisms (P Q : Pair.{v}) : InducesIsomorphisms (e.shuffle P Q)
  quotient_isomorphisms (P Q : Pair.{v}) (hP : IsOpen P.subspace) (hQ : IsOpen Q.subspace) :
    InducesIsomorphisms (toUnion R P Q)
  shuffle_isomorphisms (P Q : Pair.{v}) (hP : IsOpen P.subspace) (hQ : IsOpen Q.subspace) :
    InducesIsomorphisms (relativeShuffle R e P Q)
  aw_natural {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :
    NaturalSquare (e.aw P Q) (e.aw P' Q') (sumMap R f g) (tensorMap R f g)
  quotientShuffle_natural {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :
    NaturalSquare (e.shuffle P Q) (e.shuffle P' Q') (tensorMap R f g) (sumMap R f g)
  quotient_natural {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :
    NaturalSquare (toUnion R P Q) (toUnion R P' Q') (sumMap R f g) (unionMap R f g)
  shuffle_natural {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :
    NaturalSquare (relativeShuffle R e P Q) (relativeShuffle R e P' Q')
      (tensorMap R f g) (unionMap R f g)

/-- The quotient comparison fixes the maps, their naturality and their two homotopies.
The remaining assertions hold for any such comparison. -/
def relativeEZ_type : Prop :=
  ∀ (R : Type u) [CommRing R], Nonempty (Comparison.{u,v} R) ∧
    ∀ e : Comparison.{u,v} R, Result R e

end Top03Specs.RelativeEZ
