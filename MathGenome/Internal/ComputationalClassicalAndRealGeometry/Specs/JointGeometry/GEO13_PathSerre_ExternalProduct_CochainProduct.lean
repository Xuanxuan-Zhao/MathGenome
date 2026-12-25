import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_ExternalProduct_FilteredInverse

noncomputable section

open CategoryTheory Opposite

universe u

namespace JointGeometry.PathSerre.CochainProductSpecs

open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs
open JointGeometry.PathSerre.Specs (Cochains pathCochains)
open ExternalProductSpecs (total ExteriorPairing InducesExteriorCup RepresentsOn)
open FilteredInverseSpecs (AmbientChains RectangularInverse)
open RectangularStageSpecs (rectangularChains)
open P202Specs.SingularChains (Chains)
open P202Specs.CupProduct (Cochain cup pullback)
open P202Specs.AlexanderWhitney (firstProjection secondProjection)
open P202Specs.CohomologyPairs (ordinaryCochainsEquiv)

/-- The ordinary cup of the two projection pullbacks. -/
def exteriorCupCochain (B : BasedCW.{u}) (a b : ℕ)
    (x : Cochain F₂ (pathSpace B) a) (y : Cochain F₂ (pathSpace B) b) :
    Cochain F₂ (total B) (a+b) :=
  cup F₂ (total B) a b
    (pullback F₂ (firstProjection (pathSpace B) (pathSpace B)) a x)
    (pullback F₂ (secondProjection (pathSpace B) (pathSpace B)) b y)

/-- The nonnegative components of the product in the ordinary singular-chain
coordinates of the integer-graded complexes. -/
def ExteriorCochainFormula {B : BasedCW.{u}}
    (r : AmbientChains B ⟶ AmbientChains B) (P : ExteriorPairing B) : Prop :=
  ∀ (a b : ℕ) (x : (pathCochains B).X (a : ℤ)) (y : (pathCochains B).X (b : ℤ)),
    ordinaryCochainsEquiv F₂ F₂ (total B) (a+b)
      ((by norm_cast : (a : ℤ) + b = ((a+b : ℕ) : ℤ)) ▸ P.mul a b x y) =
    (exteriorCupCochain B a b
      (ordinaryCochainsEquiv F₂ F₂ (pathSpace B) a x)
      (ordinaryCochainsEquiv F₂ F₂ (pathSpace B) b y)).comp (r.f (a+b)).hom

namespace Expected

def exteriorCupCochain_type := type_of% @CochainProductSpecs.exteriorCupCochain.{u}
def ExteriorCochainFormula_type := type_of% @CochainProductSpecs.ExteriorCochainFormula.{u}

def exteriorCupCochain_vanishes_on_rectangularChains : Prop :=
  ∀ (B : BasedCW.{u}) (p s a b : ℕ)
    (x : Cochain F₂ (pathSpace B) a) (y : Cochain F₂ (pathSpace B) b),
    pullback F₂ (stageToTotal (endpoint B) p) a x = 0 →
    pullback F₂ (stageToTotal (endpoint B) s) b y = 0 →
    ∀ {c : Chains F₂ (total B) (a+b)}, c ∈ rectangularChains B (p+s) (a+b) →
      exteriorCupCochain B a b x y c = 0

def representsOn_unique : Prop :=
  ∀ {X : TopCat.{u}} {Q : Pair.{u}} {i : Q.space ⟶ X} {k : ℤ}
    {x : (Cochains X).X k} {a b : HCR F₂ Q k},
    RepresentsOn Q i k x a → RepresentsOn Q i k x b → a = b

def representsOn_exists : Prop :=
  ∀ {X : TopCat.{u}} (Q : Pair.{u}) (i : Q.space ⟶ X)
    (k : ℤ) (x : (Cochains X).X k),
    ((cochains F₂).map (Q.inclusion ≫ i).op).f k x = 0 →
    ((cochains F₂).map i.op).f (k+1) ((Cochains X).d k (k+1) x) = 0 →
    ∃! a, RepresentsOn Q i k x a

def exists_exteriorPairing : Prop :=
  ∀ (B : BasedCW.{u}) (r : AmbientChains B ⟶ AmbientChains B),
    RectangularInverse r →
    ∃ P : ExteriorPairing B, ExteriorCochainFormula r P ∧ InducesExteriorCup P

end Expected
end JointGeometry.PathSerre.CochainProductSpecs
