import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Retract

/-! Acyclic models for diagrams in bisimplicial sets and coefficient modules. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u r w

namespace KTheoryFoundations.SimplicialAcyclicModelsSpec

open TopologyModelSpec (BisimplicialSet)
open P202Specs.SingularChains (finsuppFunctor)

variable (R : Type r) [CommRing R]

abbrev Bidegree := SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ

abbrev Coefficients := ModuleCat.{u} R ⥤ ModuleCat.{u} R

abbrev Diagrams := BisimplicialSet.{u} ⥤ Coefficients.{u} R

/-- The rectangle representing evaluation at a bidegree. -/
abbrev rectangle (j : Bidegree) : BisimplicialSet.{u} :=
  uliftCoyoneda.{u}.obj (op j)

/-- Finite-support chains, functorial also in the coefficient module. -/
def coefficientChains : ModuleCat.{u} R ⥤ Type u ⥤ ModuleCat.{u} R where
  obj A := finsuppFunctor R A
  map {A B} f :=
    { app := fun _ => ModuleCat.ofHom (Finsupp.mapRange.linearMap f.hom)
      naturality := by
        intro I J g
        apply ModuleCat.hom_ext
        apply Finsupp.lhom_ext
        intro i a
        change Finsupp.mapRange.linearMap f.hom (Finsupp.lmapDomain A R g (Finsupp.single i a)) =
          Finsupp.lmapDomain B R g (Finsupp.mapRange.linearMap f.hom (Finsupp.single i a))
        simp [Finsupp.lmapDomain_apply, Finsupp.mapRange.linearMap_apply] }
  map_id A := by
    ext I : 2
    change ModuleCat.ofHom (Finsupp.mapRange.linearMap (LinearMap.id : A →ₗ[R] A)) =
      ModuleCat.ofHom LinearMap.id
    rw [Finsupp.mapRange.linearMap_id]
  map_comp {A B C} f g := by
    ext I : 2
    change ModuleCat.ofHom (Finsupp.mapRange.linearMap (g.hom.comp f.hom)) =
      ModuleCat.ofHom ((Finsupp.mapRange.linearMap g.hom).comp (Finsupp.mapRange.linearMap f.hom))
    rw [Finsupp.mapRange.linearMap_comp]

/-- In bidegree `j`, take a copy of the coefficient module for each simplex. -/
def degreeGenerators (j : Bidegree) : Diagrams.{u} R :=
  (evaluation Bidegree (Type u)).obj j ⋙ (coefficientChains R).flip

variable {R}

/-- Local lifting for maps out of the identity coefficient functor at each rectangle. -/
def LiftsAtRectangles {U V W : Diagrams.{u} R} (d : U ⟶ V) (e : V ⟶ W) : Prop :=
  ∀ (j : Bidegree) (a : 𝟭 (ModuleCat.{u} R) ⟶ V.obj (rectangle j)),
    a ≫ e.app (rectangle j) = 0 →
    ∃ b : 𝟭 (ModuleCat.{u} R) ⟶ U.obj (rectangle j), b ≫ d.app (rectangle j) = a

/-- Local lifts along a diagram morphism give lifts out of this source. -/
def LiftsOnRectangles (P : Diagrams.{u} R) : Prop :=
  ∀ {U V W : Diagrams.{u} R} (d : U ⟶ V) (e : V ⟶ W),
    LiftsAtRectangles d e → ∀ a : P ⟶ V, a ≫ e = 0 → ∃ b : P ⟶ U, b ≫ d = a

/-- The augmented differential sequence admits local lifts out of the identity
coefficient functor at every rectangle, including along the augmentation. -/
def RectangleResolution {C : ChainComplex (Diagrams.{u} R) ℕ} {T : Diagrams.{u} R}
    (ε : C.X 0 ⟶ T) : Prop :=
  LiftsAtRectangles ε (0 : T ⟶ T) ∧
  LiftsAtRectangles (C.d 1 0) ε ∧
  ∀ n : ℕ, LiftsAtRectangles (C.d (n + 2) (n + 1)) (C.d (n + 1) n)

abbrev atRectangle (j : Bidegree) :
    ChainComplex (Diagrams.{u} R) ℕ ⥤ ChainComplex (Coefficients.{u} R) ℕ :=
  ((evaluation BisimplicialSet (Coefficients R)).obj (rectangle j)).mapHomologicalComplex
    (ComplexShape.down ℕ)

/-- The evaluated augmentation is the degree-zero component of a homotopy
equivalence with the evaluated augmentation target concentrated in degree zero. -/
def LocallyHomotopyEquivalentToSingle {C : ChainComplex (Diagrams.{u} R) ℕ}
    {T : Diagrams.{u} R} (ε : C.X 0 ⟶ T) : Prop :=
  ∀ j : Bidegree, ∃ H : HomotopyEquiv ((atRectangle j).obj C)
      ((HomologicalComplex.single (Coefficients R) (ComplexShape.down ℕ) 0).obj
        (T.obj (rectangle j))),
    H.hom.f 0 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (T.obj (rectangle j))).hom =
        ε.app (rectangle j)

/-- An augmentation-preserving chain homotopy equivalence, in both directions. -/
def AugmentedHomotopyEquivalent {P Q : ChainComplex (Diagrams.{u} R) ℕ}
    {T : Diagrams.{u} R} (εP : P.X 0 ⟶ T) (εQ : Q.X 0 ⟶ T) : Prop :=
  ∃ H : HomotopyEquiv P Q, H.hom.f 0 ≫ εQ = εP ∧ H.inv.f 0 ≫ εP = εQ

set_option linter.checkUnivs false

def coefficientChainsType := type_of% (@coefficientChains)
def degreeGeneratorsType := type_of% (@degreeGenerators)

def generators_liftOnRectanglesType : Prop :=
  ∀ {R : Type r} [CommRing R] (j : Bidegree),
    LiftsOnRectangles (degreeGenerators.{u} R j)

def retract_liftsOnRectanglesType : Prop :=
  ∀ {R : Type r} [CommRing R] {P Q : Diagrams.{u} R},
    Retract P Q → LiftsOnRectangles Q → LiftsOnRectangles P

def coproduct_liftsOnRectanglesType : Prop :=
  ∀ {R : Type r} [CommRing R] {ι : Type w} (F : ι → Diagrams.{u} R) [HasCoproduct F],
    (∀ i, LiftsOnRectangles (F i)) → LiftsOnRectangles (∐ F)

def rectangleComparisonType : Prop :=
  ∀ {R : Type r} [CommRing R] {P Q : ChainComplex (Diagrams.{u} R) ℕ}
    {T : Diagrams.{u} R} (εP : P.X 0 ⟶ T) (εQ : Q.X 0 ⟶ T),
    P.d 1 0 ≫ εP = 0 → Q.d 1 0 ≫ εQ = 0 →
    (∀ n, LiftsOnRectangles (P.X n)) → (∀ n, LiftsOnRectangles (Q.X n)) →
    RectangleResolution εP → RectangleResolution εQ →
    AugmentedHomotopyEquivalent εP εQ

def rectangleResolution_of_localHomotopyEquivType : Prop :=
  ∀ {R : Type r} [CommRing R] {C : ChainComplex (Diagrams.{u} R) ℕ}
    {T : Diagrams.{u} R} (ε : C.X 0 ⟶ T),
    LocallyHomotopyEquivalentToSingle ε → RectangleResolution ε

end KTheoryFoundations.SimplicialAcyclicModelsSpec
