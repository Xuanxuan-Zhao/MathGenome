import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.BisimplicialRealization
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.SimplicialAcyclicModels
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.BisimplicialNormalization
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import MathGenome.Internal.GroupTheorySupplement.Specs.ALG02GroupTheory.Homology.IntegralBar

/-! The normalized chains of simplicial sets and the comparisons for their
actual realizations. Coefficients are constant, with arbitrary module maps. -/

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u r

namespace KTheoryFoundations.SimplicialHomologySpec

open TopologyModelSpec TopologyBisimplicialSpec
open P202Specs.SingularChains (finsuppFunctor chainFunctor)

variable (R : Type r) [CommRing R]

/-- Finite-support chains, functorial also in the coefficient module. -/
abbrev coefficientChains : ModuleCat.{u} R ⥤ Type u ⥤ ModuleCat.{u} R :=
  SimplicialAcyclicModelsSpec.coefficientChains R

/-- First apply finite-support chains, then the normalized Moore complex. -/
abbrev normalizedChains : ModuleCat.{u} R ⥤ SSet.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  (Functor.postcompose₂.obj (AlgebraicTopology.normalizedMooreComplex _)).obj
    (coefficientChains R ⋙ SimplicialObject.whiskering _ _)

/-- Linearize the original bisimplicial diagram degreewise in the coefficient module. -/
abbrev linearizedSets :
    ModuleCat.{u} R ⥤ BisimplicialSet.{u} ⥤
      (SimplicialAcyclicModelsSpec.Bidegree ⥤ ModuleCat.{u} R) :=
  coefficientChains R ⋙ Functor.whiskeringRight _ _ _

/-- The linearized diagram as a simplicial object in simplicial modules. -/
abbrev linearizedBisimplicial :
    ModuleCat.{u} R ⥤ BisimplicialSet.{u} ⥤
      BisimplicialNormalizationSpec.BisimplicialObject (ModuleCat.{u} R) :=
  linearizedSets R ⋙ (Functor.whiskeringRight _ _ _).obj Functor.curry

/-- Normalize first in the row direction and then in the outer direction. -/
abbrev doubleNormalized (A : ModuleCat.{u} R) :
    BisimplicialSet.{u} ⥤ ChainComplex (ChainComplex (ModuleCat.{u} R) ℕ) ℕ :=
  (linearizedBisimplicial R).obj A ⋙ BisimplicialNormalizationSpec.normalizedDouble _

/-- Total chains have bidegrees `(p,q)` with `p+q=n` in degree `n`,
and differential `d₁ + (-1)^p d₂`. -/
abbrev totalNormalized : ModuleCat.{u} R ⥤ BisimplicialSet.{u} ⥤
    ChainComplex (ModuleCat.{u} R) ℕ :=
  linearizedBisimplicial R ⋙
    (Functor.whiskeringRight _ _ _).obj (BisimplicialNormalizationSpec.normalizedTotal _)

abbrev simplicialHomology (n : ℕ) : ModuleCat.{u} R ⥤ SSet.{u} ⥤ ModuleCat.{u} R :=
  (Functor.postcompose₂.obj (HomologicalComplex.homologyFunctor _ _ n)).obj (normalizedChains R)

abbrev singularHomology (n : ℕ) : ModuleCat.{u} R ⥤ TopCat.{u} ⥤ ModuleCat.{u} R :=
  simplicialHomology R n ⋙ (Functor.whiskeringLeft _ _ _).obj TopCat.toSSet

abbrev totalHomology (n : ℕ) : ModuleCat.{u} R ⥤ BisimplicialSet.{u} ⥤ ModuleCat.{u} R :=
  (Functor.postcompose₂.obj (HomologicalComplex.homologyFunctor _ _ n)).obj (totalNormalized R)

/-- The adjunction unit sends a simplex to its actual characteristic
singular simplex. Its normalized chain map induces an isomorphism. -/
def realizationComparison : Prop :=
  ∀ (A : ModuleCat.{u} R) (X : SSet.{u}),
    QuasiIso (((normalizedChains R).obj A).map (sSetTopAdj.unit.app X))

/-- Diagonal Eilenberg–Zilber, natural in maps and coefficients at homology. -/
def diagonalComparison : Prop :=
  ∀ n : ℕ, Nonempty
    (totalHomology R n ≅ simplicialHomology R n ⋙
      (Functor.whiskeringLeft _ _ _).obj bisimplicialDiagonal.{u})

/-- The double complex computes singular homology of the double realization. -/
def totalRealizationComparison : Prop :=
  ∀ n : ℕ, Nonempty
    (totalHomology R n ≅ singularHomology R n ⋙
      (Functor.whiskeringLeft _ _ _).obj iteratedRealization.{u})

open ALG02GroupTheory.IntegralBar

abbrev groupNerve (G : GrpCat.{u}) : SSet.{u} := nerve (SingleObj G)

abbrev groupNerveMap {G H : GrpCat.{u}} (f : G ⟶ H) : groupNerve G ⟶ groupNerve H :=
  nerveMap f.hom.toFunctor

abbrev integralRestriction : ModuleCat.{u} Integers.{u} ⥤ ModuleCat.{u} ℤ :=
  ModuleCat.restrictScalars ULift.ringEquiv.symm.toRingHom

abbrev unnormalizedIntegralChains : SSet.{u} ⥤ ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (SimplicialObject.whiskering _ _).obj (finsuppFunctor ℤ ℤ) ⋙
    AlgebraicTopology.alternatingFaceMapComplex _

abbrev restrictedBarChains (G : GrpCat.{u}) : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (integralRestriction.mapHomologicalComplex (ComplexShape.down ℕ)).obj (chains G)

/-- Label a forward arrow of the nerve by its inverse in the group, so that
composing successive arrows represents the ordered product of their labels. -/
abbrev barLabel (G : GrpCat.{u}) (n : ℕ) (s : (groupNerve G) _⦋n⦌) (i : Fin n) : G :=
  ((show ComposableArrows (SingleObj G) n from s).map'
    i.castSucc i.succ (by simp) (by simp))⁻¹

/-- Compare the degreewise generators and the actual bar differential.
The result is natural for group homomorphisms. -/
def barChainComparison : Prop :=
  ∃ e : ∀ G : GrpCat.{u}, unnormalizedIntegralChains.obj (groupNerve G) ≅ restrictedBarChains G,
    (∀ (G : GrpCat.{u}) (n : ℕ) (s : (groupNerve G) _⦋n⦌),
      ((e G).hom.f n) (Finsupp.single s 1) = bar n (barLabel G n s)) ∧
    ∀ {G H : GrpCat.{u}} (f : G ⟶ H),
      unnormalizedIntegralChains.map (groupNerveMap f) ≫ (e H).hom =
        (e G).hom ≫ (integralRestriction.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (chainsMap f.hom)

/-- The integral group homology bridge uses the actual group-homology maps. -/
def groupRealizationComparison : Prop :=
  ∀ n : ℕ, ∃ e : ∀ G : GrpCat.{u}, (integralHomology (n : ℤ)).obj
    (realization.obj (groupNerve G)) ≅ integralRestriction.obj (homology G n),
    ∀ {G H : GrpCat.{u}} (f : G ⟶ H),
      (integralHomology (n : ℤ)).map (realization.map (groupNerveMap f)) ≫ (e H).hom =
        (e G).hom ≫ integralRestriction.map (homologyMap f.hom n)

section DefinitionTypes

-- The coefficient and simplex universes are independent.
set_option linter.checkUnivs false

def normalizedChainsType := type_of% (@normalizedChains)
def doubleNormalizedType := type_of% (@doubleNormalized)
def totalNormalizedType := type_of% (@totalNormalized)

def realizationComparisonType : Prop :=
  ∀ {R : Type r} [CommRing R], realizationComparison.{u,r} R

def diagonalComparisonType : Prop :=
  ∀ {R : Type r} [CommRing R], diagonalComparison.{u,r} R

def totalRealizationComparisonType : Prop :=
  ∀ {R : Type r} [CommRing R], totalRealizationComparison.{u,r} R

end DefinitionTypes

end KTheoryFoundations.SimplicialHomologySpec
