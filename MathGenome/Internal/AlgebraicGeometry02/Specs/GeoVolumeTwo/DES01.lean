import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.Descent.EffectiveModuleDescent
import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.Descent.AmitsurExactness
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

open CategoryTheory StrictModuleDataSpec

namespace GeoVolumeTwo.DES01
universe u v w

attribute [local instance] StrictModuleDataSpec.category

/-- The diagonal identity follows already from the three ordered pullbacks. -/
def Normalization : Prop :=
  ∀ (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    (N : ModuleCat.{max u v w} B) (θ : Theta.{u,v,w} A B N),
    (alongTheta (pair 2) θ).hom ≫ (alongTheta (pair 0) θ).hom =
      (alongTheta (pair 1) θ).hom → (diagonalTheta θ).hom = 𝟙 N

def finiteProjective (R : Type u) [CommRing R] : ObjectProperty (ModuleCat.{w} R) :=
  fun M => Module.Finite R M ∧ Module.Projective R M

def finiteData (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] :
    ObjectProperty (Datum.{u,v,w} A B) :=
  fun X => finiteProjective B X.module

/-- The structural map is the one specified by the algebra. The equivalence
includes the tensor unit and multiplication counit. Its forward functor
restricted to the full subcategories is again an equivalence. -/
def Descent : Prop :=
  ∀ (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B],
    ∃ e : EffectiveModuleDescentSpec.EffectiveEquivalence.{u,v,w} A B,
    let F := (finiteProjective.{u,max u v w} A).ι ⋙ (e.toEquivalence A B).functor
    ∃ h : ∀ X, finiteData.{u,v,w} A B (F.obj X),
      ((finiteData A B).lift F h).IsEquivalence

/-- Include coefficients in independent universes as well as the unlifted complex. -/
def Exactness : Prop :=
  AmitsurExactnessSpec.Exact.{u,v,w} ∧ AmitsurExactnessSpec.LiftedExact.{u,v,w}

end GeoVolumeTwo.DES01
