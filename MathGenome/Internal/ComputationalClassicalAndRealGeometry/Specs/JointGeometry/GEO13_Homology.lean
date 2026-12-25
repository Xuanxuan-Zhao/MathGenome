import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.UniversalCoefficients
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Products.TopologicalKunneth
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CapProducts
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.RelativeCupProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic

/-! Shared ordinary and augmented singular models and ordinary Euler numbers for GEO-13.
For the geometric Euler characteristic, use the separate cylindrical cell construction. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped BigOperators TensorProduct

universe u w t

namespace JointGeometry.Homology.Specs

abbrev Pair : Type (w + 1) :=
  P202Specs.RelativeSingularChains.Pair

abbrev chains (R : Type u) [CommRing R] : TopCat.{w} ⥤ ChainComplex (ModuleCat.{max u w} R) ℤ :=
  P202Specs.SingularChains.ordinaryFunctor.{u, u, w} R R

abbrev reducedChains (R : Type u) [CommRing R] : TopCat.{w} ⥤ ChainComplex (ModuleCat.{max u w} R) ℤ :=
  P202Specs.SingularChains.reducedFunctor.{u, u, w} R R

abbrev relativeChains (R : Type u) [CommRing R] (P : Pair.{w}) : ChainComplex (ModuleCat.{max u w} R) ℤ :=
  P202Specs.RelativeSingularChains.ordinary.{u, u, w} R R P

abbrev reducedRelativeChains (R : Type u) [CommRing R] (P : Pair.{w}) : ChainComplex (ModuleCat.{max u w} R) ℤ :=
  P202Specs.RelativeSingularChains.reduced.{u, u, w} R R P

abbrev homologyFunctor (R : Type u) [CommRing R] (n : ℤ) : TopCat.{w} ⥤ ModuleCat.{max u w} R :=
  P202Specs.SingularChains.homologyFunctor.{u, u, w} R R n

abbrev reducedHomologyFunctor (R : Type u) [CommRing R] (n : ℤ) : TopCat.{w} ⥤ ModuleCat.{max u w} R :=
  P202Specs.SingularChains.reducedHomologyFunctor.{u, u, w} R R n

abbrev relativeHomologyFunctor (R : Type u) [CommRing R] (n : ℤ) : Pair.{w} ⥤ ModuleCat.{max u w} R :=
  P202Specs.RelativeSingularChains.relativeHomologyFunctor.{u, u, w} R R n

abbrev reducedRelativeHomologyFunctor (R : Type u) [CommRing R] (n : ℤ) : Pair.{w} ⥤ ModuleCat.{max u w} R :=
  P202Specs.RelativeSingularChains.reducedRelativeHomologyFunctor.{u, u, w} R R n

abbrev cochains (R : Type u) [CommRing R] : TopCat.{w}ᵒᵖ ⥤ CochainComplex (ModuleCat.{max u w} R) ℤ :=
  P202Specs.CohomologyPairs.ordinaryCochainFunctor.{u, u, w} R R

abbrev relativeCochains (R : Type u) [CommRing R] : Pair.{w}ᵒᵖ ⥤ CochainComplex (ModuleCat.{max u w} R) ℤ :=
  P202Specs.CohomologyPairs.relativeCochainFunctor.{u, u, w} R R

abbrev cohomologyFunctor (R : Type u) [CommRing R] (n : ℤ) : TopCat.{w}ᵒᵖ ⥤ ModuleCat.{max u w} R :=
  P202Specs.CohomologyPairs.ordinaryCohomologyFunctor R R n

abbrev relativeCohomologyFunctor (R : Type u) [CommRing R] (n : ℤ) : Pair.{w}ᵒᵖ ⥤ ModuleCat.{max u w} R :=
  P202Specs.CohomologyPairs.relativeCohomologyFunctor R R n

abbrev relativeChainFunctor (R : Type u) [CommRing R] : Pair.{w} ⥤ ChainComplex (ModuleCat.{max u w} R) ℤ :=
  P202Specs.RelativeSingularChains.relativeFunctor
    (P202Specs.SingularChains.ordinaryFunctor.{u, u, w} R R)

abbrev reducedRelativeChainFunctor (R : Type u) [CommRing R] : Pair.{w} ⥤ ChainComplex (ModuleCat.{max u w} R) ℤ :=
  P202Specs.RelativeSingularChains.relativeFunctor
    (P202Specs.SingularChains.reducedFunctor.{u, u, w} R R)

abbrev reducedCochains (R : Type u) [CommRing R] : TopCat.{w}ᵒᵖ ⥤ CochainComplex (ModuleCat.{max u w} R) ℤ :=
  (reducedChains R).op ⋙ P202Specs.CohomologyPairs.dualComplexFunctor R R (ComplexShape.down ℤ)

abbrev reducedCohomologyFunctor (R : Type u) [CommRing R] (n : ℤ) : TopCat.{w}ᵒᵖ ⥤ ModuleCat.{max u w} R :=
  reducedCochains R ⋙ HomologicalComplex.homologyFunctor _ _ n

abbrev reducedRelativeCochains (R : Type u) [CommRing R] : Pair.{w}ᵒᵖ ⥤ CochainComplex (ModuleCat.{max u w} R) ℤ :=
  (reducedRelativeChainFunctor R).op ⋙ P202Specs.CohomologyPairs.dualComplexFunctor R R (ComplexShape.down ℤ)

abbrev reducedRelativeCohomologyFunctor (R : Type u) [CommRing R] (n : ℤ) : Pair.{w}ᵒᵖ ⥤ ModuleCat.{max u w} R :=
  reducedRelativeCochains R ⋙ HomologicalComplex.homologyFunctor _ _ n

abbrev H (R : Type u) [CommRing R] (X : TopCat.{w}) (n : ℤ) : ModuleCat.{max u w} R :=
  (homologyFunctor R n).obj X

abbrev HR (R : Type u) [CommRing R] (X : Pair.{w}) (n : ℤ) : ModuleCat.{max u w} R :=
  (relativeHomologyFunctor R n).obj X

abbrev reducedH (R : Type u) [CommRing R] (X : TopCat.{w}) (n : ℤ) : ModuleCat.{max u w} R :=
  (reducedHomologyFunctor R n).obj X

abbrev reducedHR (R : Type u) [CommRing R] (X : Pair.{w}) (n : ℤ) : ModuleCat.{max u w} R :=
  (reducedRelativeHomologyFunctor R n).obj X

abbrev HC (R : Type u) [CommRing R] (X : TopCat.{w}) (n : ℤ) : ModuleCat.{max u w} R :=
  (cohomologyFunctor R n).obj (op X)

abbrev HCR (R : Type u) [CommRing R] (X : Pair.{w}) (n : ℤ) : ModuleCat.{max u w} R :=
  (relativeCohomologyFunctor R n).obj (op X)

abbrev reducedHC (R : Type u) [CommRing R] (X : TopCat.{w}) (n : ℤ) : ModuleCat.{max u w} R :=
  (reducedCohomologyFunctor R n).obj (op X)

abbrev reducedHCR (R : Type u) [CommRing R] (X : Pair.{w}) (n : ℤ) : ModuleCat.{max u w} R :=
  (reducedRelativeCohomologyFunctor R n).obj (op X)

abbrev alexanderWhitney (R : Type u) [CommRing R] (X Y : TopCat.{w}) (n : ℕ) :
    P202Specs.SingularChains.Chains R (P202Specs.AlexanderWhitney.productSpace X Y) n →ₗ[R]
      P202Specs.AlexanderWhitney.Total R X Y n :=
  P202Specs.AlexanderWhitney.aw R X Y n

abbrev shuffle (R : Type u) [CommRing R] (X Y : TopCat.{w}) (p q : ℕ) :
    P202Specs.AlexanderWhitney.Summand R X Y p q →ₗ[R]
      P202Specs.SingularChains.Chains R (P202Specs.AlexanderWhitney.productSpace X Y) (p + q) :=
  P202Specs.ShuffleModel.shuffleComponent R X Y p q

abbrev cochainCup (R : Type u) [CommRing R] (X : TopCat.{w}) (p q : ℕ) :
    P202Specs.CupProduct.Cochain R X p →ₗ[R] P202Specs.CupProduct.Cochain R X q →ₗ[R]
      P202Specs.CupProduct.Cochain R X (p + q) :=
  P202Specs.CupProduct.cup R X p q

abbrev cup (R : Type u) [CommRing R] (X : TopCat.{w}) (p q : ℕ) : HC R X p →ₗ[R] HC R X q →ₗ[R] HC R X ((p + q : ℕ) : ℤ) :=
  P202.CupProduct.hCup R X p q

abbrev relativeCup (R : Type u) [CommRing R] (P : P202Specs.RelativeCupProduct.TwoSubspaces.{w})
    (h : P.IsOpen) (p q : ℕ) : (HCR R P.leftPair p ⊗[R] HCR R P.rightPair q) →ₗ[R]
      HCR R P.unionPair ((p + q : ℕ) : ℤ) :=
  (P202.RelativeCupProduct.cupProductOfComparison R P202.RelativeCupProduct.comparison).product P h p q

abbrev capProducts (R : Type u) [CommRing R] : P202Specs.CapProducts.PairProducts.{u,w} R :=
  P202.CapProducts.pairProductsData.{u,w} R

abbrev homologyCross (R : Type u) [CommRing R] (X Y : TopCat.{w}) (p q : ℕ) : (H R X p ⊗[R] H R Y q) →ₗ[R]
      H R (P202Specs.AlexanderWhitney.productSpace X Y) ((p + q : ℕ) : ℤ) :=
  P202Specs.TopologicalKunneth.ordinaryExternal R
    (P202.EilenbergZilber.externalProductData R) X Y p q

/-- External cup as the cup of the two pullbacks along the product projections. -/
abbrev cohomologyCross (R : Type u) [CommRing R] (X Y : TopCat.{w}) (p q : ℕ)
    (a : HC R X p) (b : HC R Y q) : HC R (P202Specs.AlexanderWhitney.productSpace X Y) ((p + q : ℕ) : ℤ) :=
  cup R (P202Specs.AlexanderWhitney.productSpace X Y) p q
    (P202Specs.CupProduct.hPullback R (P202Specs.AlexanderWhitney.firstProjection X Y) p a)
    (P202Specs.CupProduct.hPullback R (P202Specs.AlexanderWhitney.secondProjection X Y) q b)

abbrev kronecker (R : Type u) [CommRing R] (X : TopCat.{w}) (n : ℤ) : HC R X n →ₗ[R] H R X n →ₗ[R] R :=
  P202Specs.UniversalCoefficients.evaluation R R ((chains R).obj X) n

abbrev relativeKronecker (R : Type u) [CommRing R] (X : Pair.{w}) (n : ℤ) : HCR R X n →ₗ[R] HR R X n →ₗ[R] R :=
  P202Specs.UniversalCoefficients.evaluation R R ((relativeChainFunctor R).obj X) n

/-- Degreewise finite-dimensional homology with zero groups in sufficiently large degrees. -/
abbrev FiniteType (F : Type u) [Field F] (V : ℕ → ModuleCat.{t} F) : Prop :=
  (∀ n, FiniteDimensional F (V n)) ∧ ∃ N : ℕ, ∀ n, N ≤ n → IsZero (V n)

/-- Ordinary alternating Betti sum, defined on the finite-type domain. -/
abbrev eulerNumber (F : Type u) [Field F] (V : ℕ → ModuleCat.{t} F) (_h : FiniteType F V) : ℤ :=
  ∑ᶠ n : ℕ, (-1 : ℤ)^n * (Module.finrank F (V n) : ℤ)

abbrev ordinaryEuler (F : Type u) [Field F] (X : TopCat.{w})
    (h : FiniteType F (fun n : ℕ => H F X (n : ℤ))) : ℤ :=
  eulerNumber F (fun n : ℕ => H F X (n : ℤ)) h

abbrev relativeEuler (F : Type u) [Field F] (X : Pair.{w})
    (h : FiniteType F (fun n : ℕ => HR F X (n : ℤ))) : ℤ :=
  eulerNumber F (fun n : ℕ => HR F X (n : ℤ)) h

namespace Expected

-- The types themselves are universe-polymorphic. Names on unused binders
-- document the arguments accepted by the corresponding definitions.
set_option linter.checkUnivs false
set_option linter.unusedVariables false

def Pair_type :=
  Type (w + 1)

def chains_type :=
  ∀ (R : Type u) [CommRing R], TopCat.{w} ⥤ ChainComplex (ModuleCat.{max u w} R) ℤ

def reducedChains_type :=
  ∀ (R : Type u) [CommRing R], TopCat.{w} ⥤ ChainComplex (ModuleCat.{max u w} R) ℤ

def relativeChains_type :=
  ∀ (R : Type u) [CommRing R] (P : Pair.{w}), ChainComplex (ModuleCat.{max u w} R) ℤ

def reducedRelativeChains_type :=
  ∀ (R : Type u) [CommRing R] (P : Pair.{w}), ChainComplex (ModuleCat.{max u w} R) ℤ

def homologyFunctor_type :=
  ∀ (R : Type u) [CommRing R] (n : ℤ), TopCat.{w} ⥤ ModuleCat.{max u w} R

def reducedHomologyFunctor_type :=
  ∀ (R : Type u) [CommRing R] (n : ℤ), TopCat.{w} ⥤ ModuleCat.{max u w} R

def relativeHomologyFunctor_type :=
  ∀ (R : Type u) [CommRing R] (n : ℤ), Pair.{w} ⥤ ModuleCat.{max u w} R

def reducedRelativeHomologyFunctor_type :=
  ∀ (R : Type u) [CommRing R] (n : ℤ), Pair.{w} ⥤ ModuleCat.{max u w} R

def cochains_type :=
  ∀ (R : Type u) [CommRing R], TopCat.{w}ᵒᵖ ⥤ CochainComplex (ModuleCat.{max u w} R) ℤ

def relativeCochains_type :=
  ∀ (R : Type u) [CommRing R], Pair.{w}ᵒᵖ ⥤ CochainComplex (ModuleCat.{max u w} R) ℤ

def cohomologyFunctor_type :=
  ∀ (R : Type u) [CommRing R] (n : ℤ), TopCat.{w}ᵒᵖ ⥤ ModuleCat.{max u w} R

def relativeCohomologyFunctor_type :=
  ∀ (R : Type u) [CommRing R] (n : ℤ), Pair.{w}ᵒᵖ ⥤ ModuleCat.{max u w} R

def relativeChainFunctor_type :=
  ∀ (R : Type u) [CommRing R], Pair.{w} ⥤ ChainComplex (ModuleCat.{max u w} R) ℤ

def reducedRelativeChainFunctor_type :=
  ∀ (R : Type u) [CommRing R], Pair.{w} ⥤ ChainComplex (ModuleCat.{max u w} R) ℤ

def reducedCochains_type :=
  ∀ (R : Type u) [CommRing R], TopCat.{w}ᵒᵖ ⥤ CochainComplex (ModuleCat.{max u w} R) ℤ

def reducedCohomologyFunctor_type :=
  ∀ (R : Type u) [CommRing R] (n : ℤ), TopCat.{w}ᵒᵖ ⥤ ModuleCat.{max u w} R

def reducedRelativeCochains_type :=
  ∀ (R : Type u) [CommRing R], Pair.{w}ᵒᵖ ⥤ CochainComplex (ModuleCat.{max u w} R) ℤ

def reducedRelativeCohomologyFunctor_type :=
  ∀ (R : Type u) [CommRing R] (n : ℤ), Pair.{w}ᵒᵖ ⥤ ModuleCat.{max u w} R

def H_type :=
  ∀ (R : Type u) [CommRing R] (X : TopCat.{w}) (n : ℤ), ModuleCat.{max u w} R

def HR_type :=
  ∀ (R : Type u) [CommRing R] (X : Pair.{w}) (n : ℤ), ModuleCat.{max u w} R

def reducedH_type :=
  ∀ (R : Type u) [CommRing R] (X : TopCat.{w}) (n : ℤ), ModuleCat.{max u w} R

def reducedHR_type :=
  ∀ (R : Type u) [CommRing R] (X : Pair.{w}) (n : ℤ), ModuleCat.{max u w} R

def HC_type :=
  ∀ (R : Type u) [CommRing R] (X : TopCat.{w}) (n : ℤ), ModuleCat.{max u w} R

def HCR_type :=
  ∀ (R : Type u) [CommRing R] (X : Pair.{w}) (n : ℤ), ModuleCat.{max u w} R

def reducedHC_type :=
  ∀ (R : Type u) [CommRing R] (X : TopCat.{w}) (n : ℤ), ModuleCat.{max u w} R

def reducedHCR_type :=
  ∀ (R : Type u) [CommRing R] (X : Pair.{w}) (n : ℤ), ModuleCat.{max u w} R

def alexanderWhitney_type :=
  ∀ (R : Type u) [CommRing R] (X Y : TopCat.{w}) (n : ℕ), P202Specs.SingularChains.Chains R (P202Specs.AlexanderWhitney.productSpace X Y) n →ₗ[R]
      P202Specs.AlexanderWhitney.Total R X Y n

def shuffle_type :=
  ∀ (R : Type u) [CommRing R] (X Y : TopCat.{w}) (p q : ℕ), P202Specs.AlexanderWhitney.Summand R X Y p q →ₗ[R]
      P202Specs.SingularChains.Chains R (P202Specs.AlexanderWhitney.productSpace X Y) (p + q)

def cochainCup_type :=
  ∀ (R : Type u) [CommRing R] (X : TopCat.{w}) (p q : ℕ), P202Specs.CupProduct.Cochain R X p →ₗ[R] P202Specs.CupProduct.Cochain R X q →ₗ[R]
      P202Specs.CupProduct.Cochain R X (p + q)

def cup_type :=
  ∀ (R : Type u) [CommRing R] (X : TopCat.{w}) (p q : ℕ), HC R X p →ₗ[R] HC R X q →ₗ[R] HC R X ((p + q : ℕ) : ℤ)

def relativeCup_type :=
  ∀ (R : Type u) [CommRing R] (P : P202Specs.RelativeCupProduct.TwoSubspaces.{w})
    (h : P.IsOpen) (p q : ℕ), (HCR R P.leftPair p ⊗[R] HCR R P.rightPair q) →ₗ[R]
      HCR R P.unionPair ((p + q : ℕ) : ℤ)

def capProducts_type :=
  ∀ (R : Type u) [CommRing R], P202Specs.CapProducts.PairProducts.{u,w} R

def homologyCross_type :=
  ∀ (R : Type u) [CommRing R] (X Y : TopCat.{w}) (p q : ℕ), (H R X p ⊗[R] H R Y q) →ₗ[R]
      H R (P202Specs.AlexanderWhitney.productSpace X Y) ((p + q : ℕ) : ℤ)

def cohomologyCross_type :=
  ∀ (R : Type u) [CommRing R] (X Y : TopCat.{w}) (p q : ℕ)
    (a : HC R X p) (b : HC R Y q), HC R (P202Specs.AlexanderWhitney.productSpace X Y) ((p + q : ℕ) : ℤ)

def kronecker_type :=
  ∀ (R : Type u) [CommRing R] (X : TopCat.{w}) (n : ℤ), HC R X n →ₗ[R] H R X n →ₗ[R] R

def relativeKronecker_type :=
  ∀ (R : Type u) [CommRing R] (X : Pair.{w}) (n : ℤ), HCR R X n →ₗ[R] HR R X n →ₗ[R] R

def FiniteType_type :=
  ∀ (F : Type u) [Field F] (V : ℕ → ModuleCat.{t} F), Prop

def eulerNumber_type :=
  ∀ (F : Type u) [Field F] (V : ℕ → ModuleCat.{t} F) (_h : FiniteType F V), ℤ

def ordinaryEuler_type :=
  ∀ (F : Type u) [Field F] (X : TopCat.{w})
    (h : FiniteType F (fun n : ℕ => H F X (n : ℤ))), ℤ

def relativeEuler_type :=
  ∀ (F : Type u) [Field F] (X : Pair.{w})
    (h : FiniteType F (fun n : ℕ => HR F X (n : ℤ))), ℤ

def eulerNumber_eq_sum : Prop :=
  ∀ (F : Type u) [Field F] (V : ℕ → ModuleCat.{t} F)
    (h : FiniteType F V) (N : ℕ), (∀ n, N ≤ n → IsZero (V n)) →
    eulerNumber F V h = ∑ n ∈ Finset.range N, (-1 : ℤ)^n * (Module.finrank F (V n) : ℤ)

end Expected

end JointGeometry.Homology.Specs
