import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.UniversalCoefficientsHomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.UniversalCoefficientsCohomology
import Mathlib.Data.ZMod.Basic

/-! Constant singular coefficients for the four volumes. Use the P202 pair category
and its actual cokernel complexes throughout. The chain and cochain functors
include pushforward and pullback respectively. -/
noncomputable section
set_option linter.checkUnivs false
open CategoryTheory Opposite
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
namespace JointTopology.Chains
universe u v w

abbrev F₂ := ZMod 2

/-- A map on reduced chains also acts on the coefficient in degree −1. -/
def augmentedChange (R : Type u) [CommRing R] (A B : Type v)
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (g : A →ₗ[R] B) (X : TopCat.{w}) :
    augmentedShifted R A X ⟶ augmentedShifted R B X :=
  ChainComplex.ofHom (fun n => match n with
    | 0 => ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
        (g.comp ULift.moduleEquiv.toLinearMap))
    | n+1 => (P202Specs.UniversalCoefficientsHomology.coefficientMap R A g X).f n) (by
    intro n
    cases n with
    | zero =>
      apply ModuleCat.hom_ext
      apply Finsupp.lhom_ext
      intro s a
      change ULift.up (sumCoefficients R B _ (Finsupp.mapRange.linearMap g
        (Finsupp.single s a))) = ULift.up (g (sumCoefficients R A _ (Finsupp.single s a)))
      have hs : (Finsupp.mapRange.linearMap g) (Finsupp.single s a) =
          Finsupp.single s (g a) := by
            change Finsupp.mapRange g g.map_zero (Finsupp.single s a) = _
            simp
      rw [hs]
      simp [sumCoefficients]
    | succ n =>
      simp [augmentedShifted])

abbrev continuousSimplexChains_type := P202Specs.SingularChains.continuousSimplexChains_type.{u,v,w}
abbrev continuousSimplexChains_value := @P202Specs.SingularChains.continuousSimplexChains_value.{u,v,w}

abbrev singularChainFunctor_type := P202Specs.SingularChains.singularChainFunctor_type.{u,v,w}
abbrev singularChainFunctor_value := @P202Specs.SingularChains.singularChainFunctor_value.{u,v,w}

abbrev ordinarySingularChainFunctor_type := P202Specs.SingularChains.ordinarySingularChainFunctor_type.{u,v,w}
abbrev ordinarySingularChainFunctor_value := @P202Specs.SingularChains.ordinarySingularChainFunctor_value.{u,v,w}

abbrev reducedSingularChainFunctor_type := P202Specs.SingularChains.reducedSingularChainFunctor_type.{u,v,w}
abbrev reducedSingularChainFunctor_value := @P202Specs.SingularChains.reducedSingularChainFunctor_value.{u,v,w}

abbrev singularHomologyFunctor_type := P202Specs.SingularChains.singularHomologyFunctor_type.{u,v,w}
abbrev singularHomologyFunctor_value := @P202Specs.SingularChains.singularHomologyFunctor_value.{u,v,w}

abbrev reducedSingularHomologyFunctor_type := P202Specs.SingularChains.reducedSingularHomologyFunctor_type.{u,v,w}
abbrev reducedSingularHomologyFunctor_value := @P202Specs.SingularChains.reducedSingularHomologyFunctor_value.{u,v,w}

abbrev augmentationMap_type := P202Specs.SingularChains.augmentationMap_type.{u,v,w}
abbrev augmentationMap_value := @P202Specs.SingularChains.augmentationMap_value.{u,v,w}

abbrev reducedCoefficient_type := P202Specs.SingularChains.reducedCoefficient_type.{u,v,w}
abbrev reducedCoefficient_value := @P202Specs.SingularChains.reducedCoefficient_value.{u,v,w}

abbrev abelianCoefficients_type := P202Specs.SingularChains.abelianCoefficients_type.{v,w}
abbrev abelianCoefficients_value := @P202Specs.SingularChains.abelianCoefficients_value.{v,w}

abbrev relativeChainFunctor_type := P202Specs.RelativeSingularChains.relativeChainFunctor_type.{u,v,w}
abbrev relativeChainFunctor_value := @P202Specs.RelativeSingularChains.relativeChainFunctor_value.{u,v,w}

abbrev relativeHomologyFunctor_type := P202Specs.RelativeSingularChains.relativeHomologyFunctor_type.{u,v,w}
abbrev relativeHomologyFunctor_value := @P202Specs.RelativeSingularChains.relativeHomologyFunctor_value.{u,v,w}

abbrev chainQuotient_type := P202Specs.RelativeSingularChains.chainQuotient_type.{u,v,w}
abbrev chainQuotient_value := @P202Specs.RelativeSingularChains.chainQuotient_value.{u,v,w}

abbrev ordinaryCochainFunctor_type := P202Specs.CohomologyPairs.ordinaryCochainFunctor_type.{u,v,w}
abbrev ordinaryCochainFunctor_value := @P202Specs.CohomologyPairs.ordinaryCochainFunctor_value.{u,v,w}

abbrev relativeCochainFunctor_type := P202Specs.CohomologyPairs.relativeCochainFunctor_type.{u,v,w}
abbrev relativeCochainFunctor_value := @P202Specs.CohomologyPairs.relativeCochainFunctor_value.{u,v,w}

abbrev ordinaryCohomologyFunctor_type := P202Specs.CohomologyPairs.ordinaryCohomologyFunctor_type.{u,v,w}
abbrev ordinaryCohomologyFunctor_value := @P202Specs.CohomologyPairs.ordinaryCohomologyFunctor_value.{u,v,w}

abbrev relativeCohomologyFunctor_type := P202Specs.CohomologyPairs.relativeCohomologyFunctor_type.{u,v,w}
abbrev relativeCohomologyFunctor_value := @P202Specs.CohomologyPairs.relativeCohomologyFunctor_value.{u,v,w}

abbrev ordinaryCochainsEquiv_type := P202Specs.CohomologyPairs.ordinaryCochainsEquiv_type.{u,v,w}
abbrev ordinaryCochainsEquiv_value := @P202Specs.CohomologyPairs.ordinaryCochainsEquiv_value.{u,v,w}

abbrev quotientCochainsEquiv_type := P202Specs.CohomologyPairs.quotientCochainsEquiv_type.{u,v,w}
abbrev quotientCochainsEquiv_value := @P202Specs.CohomologyPairs.quotientCochainsEquiv_value.{u,v,w}

abbrev abelianOrdinaryCochainFunctor_type := P202Specs.CohomologyPairs.abelianOrdinaryCochainFunctor_type.{v,w}
abbrev abelianOrdinaryCochainFunctor_value := @P202Specs.CohomologyPairs.abelianOrdinaryCochainFunctor_value.{v,w}

abbrev abelianRelativeCochainFunctor_type := P202Specs.CohomologyPairs.abelianRelativeCochainFunctor_type.{v,w}
abbrev abelianRelativeCochainFunctor_value := @P202Specs.CohomologyPairs.abelianRelativeCochainFunctor_value.{v,w}

def vanishing_type :=
  ∀ (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A] (P : Pair.{w}) (n : ℕ),
    Submodule R (Chains R P.space n →ₗ[R] A)

abbrev vanishing_value (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A] (P : Pair.{w}) (n : ℕ) :
    Submodule R (Chains R P.space n →ₗ[R] A) :=
  vanishingCochains R A P n

def reducedChange_type :=
  ∀ (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
    (B : Type v) [AddCommGroup B] [Module R B] (g : A →ₗ[R] B) (X : TopCat.{w}),
    reducedComplex R A X ⟶ reducedComplex R B X

abbrev reducedChange_value (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
    (B : Type v) [AddCommGroup B] [Module R B] (g : A →ₗ[R] B) (X : TopCat.{w}) :
    reducedComplex R A X ⟶ reducedComplex R B X :=
  HomologicalComplex.extendMap (augmentedChange R A B g X) (degreeEmbedding (-1))

def ordinaryChange_type :=
  ∀ (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
    (B : Type v) [AddCommGroup B] [Module R B] (g : A →ₗ[R] B) (X : TopCat.{w}),
    ordinaryComplex R A X ⟶ ordinaryComplex R B X

abbrev ordinaryChange_value (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
    (B : Type v) [AddCommGroup B] [Module R B] (g : A →ₗ[R] B) (X : TopCat.{w}) :
    ordinaryComplex R A X ⟶ ordinaryComplex R B X :=
  P202Specs.UniversalCoefficientsHomology.ordinaryCoefficientMap R A g X

def ordinaryDualChange_type :=
  ∀ (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
    (B : Type v) [AddCommGroup B] [Module R B] (g : A →ₗ[R] B) (X : TopCat.{w}),
    ordinaryCochains R A X ⟶ ordinaryCochains R B X

abbrev ordinaryDualChange_value (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
    (B : Type v) [AddCommGroup B] [Module R B] (g : A →ₗ[R] B) (X : TopCat.{w}) :
    ordinaryCochains R A X ⟶ ordinaryCochains R B X :=
  P202Specs.UniversalCoefficientsCohomology.coefficientMap R A B (ordinaryComplex R R X) g

def ordinaryEval_type :=
  ∀ (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A] (X : TopCat.{w}) (q : ℤ),
    (ordinaryCochains R A X).X q →ₗ[R] ((ordinaryComplex R R X).X q →ₗ[R] A)

abbrev ordinaryEval_value (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A] (X : TopCat.{w}) (q : ℤ) :
    (ordinaryCochains R A X).X q →ₗ[R] ((ordinaryComplex R R X).X q →ₗ[R] A) :=
  LinearMap.id

def ordinaryPairing_type :=
  ∀ (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A] (X : TopCat.{w}) (q : ℤ),
    ordinaryCohomology R A X q →ₗ[R] (homology R R X q →ₗ[R] A)

abbrev ordinaryPairing_value (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A] (X : TopCat.{w}) (q : ℤ) :
    ordinaryCohomology R A X q →ₗ[R] (homology R R X q →ₗ[R] A) :=
  P202Specs.UniversalCoefficientsCohomology.evaluation R A (ordinaryComplex R R X) q

def relativeChange_type :=
  ∀ (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
    (B : Type v) [AddCommGroup B] [Module R B] (g : A →ₗ[R] B) (P : Pair.{w}),
    ordinary R A P ⟶ ordinary R B P

abbrev relativeChange_value (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
    (B : Type v) [AddCommGroup B] [Module R B] (g : A →ₗ[R] B) (P : Pair.{w}) :
    ordinary R A P ⟶ ordinary R B P :=
  P202Specs.UniversalCoefficientsHomology.relativeOrdinaryCoefficientMap R A g P

def relativeDualChange_type :=
  ∀ (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
    (B : Type v) [AddCommGroup B] [Module R B] (g : A →ₗ[R] B) (P : Pair.{w}),
    relativeCochains R A P ⟶ relativeCochains R B P

abbrev relativeDualChange_value (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
    (B : Type v) [AddCommGroup B] [Module R B] (g : A →ₗ[R] B) (P : Pair.{w}) :
    relativeCochains R A P ⟶ relativeCochains R B P :=
  P202Specs.UniversalCoefficientsCohomology.coefficientMap R A B (ordinary R R P) g

def relativeEval_type :=
  ∀ (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A] (P : Pair.{w}) (q : ℤ),
    (relativeCochains R A P).X q →ₗ[R] ((ordinary R R P).X q →ₗ[R] A)

abbrev relativeEval_value (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A] (P : Pair.{w}) (q : ℤ) :
    (relativeCochains R A P).X q →ₗ[R] ((ordinary R R P).X q →ₗ[R] A) :=
  LinearMap.id

def relativePairing_type :=
  ∀ (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A] (P : Pair.{w}) (q : ℤ),
    relativeCohomology R A P q →ₗ[R] (relativeHomology R R P q →ₗ[R] A)

abbrev relativePairing_value (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A] (P : Pair.{w}) (q : ℤ) :
    relativeCohomology R A P q →ₗ[R] (relativeHomology R R P q →ₗ[R] A) :=
  P202Specs.UniversalCoefficientsCohomology.evaluation R A (ordinary R R P) q

def boundary_single_type : Prop := P202Specs.SingularChains.boundary_single_type.{u,v,w}
def ordinary_negative_chains_type : Prop := P202Specs.SingularChains.ordinary_negative_chains_type.{u,v,w}
def reduced_augmentation_type : Prop := P202Specs.SingularChains.reduced_augmentation_type.{u,v,w}
def ordinary_negative_type : Prop := P202Specs.RelativeSingularChains.ordinary_negative_type.{u,v,w}
def coboundary_type : Prop := P202Specs.CohomologyPairs.coboundary_type.{u,v,w}
def relative_coboundary_type : Prop := P202Specs.CohomologyPairs.relative_coboundary_type.{u,v,w}
def pullback_type : Prop := P202Specs.CohomologyPairs.pullback_type.{u,v,w}
def quotient_vanishing_type : Prop := P202Specs.CohomologyPairs.quotient_vanishing_type.{u,v,w}
def vanishing_on_simplices_type : Prop := P202Specs.CohomologyPairs.vanishing_on_simplices_type.{u,v,w}
def negative_type : Prop := P202Specs.CohomologyPairs.negative_type.{u,v,w}

end JointTopology.Chains
