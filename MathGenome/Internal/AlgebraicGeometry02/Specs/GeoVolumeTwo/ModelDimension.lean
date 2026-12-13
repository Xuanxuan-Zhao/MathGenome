import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Dimension
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.Algebraic.Basic

open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u v
namespace Specs.GeoVolumeTwo.ModelDimension

def powerSeries : Prop :=
  ∀ (k : Type u) [Field k], ringKrullDim (MvPowerSeries (Fin 2) k) ≤ 2

def localization : Prop :=
  ∀ (A : Type u) [CommRing A] (M : Submonoid A)
    (B : Type v) [CommRing B] [Algebra A B] [IsLocalization M B],
    ringKrullDim B ≤ ringKrullDim A

/-- Algebraicity suffices on a chart. In particular the generators may
live in a finite extension of the fraction field of the base. -/
def chart : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (B : Type v) [CommRing B] [IsDomain B] [Algebra A B]
    [FaithfulSMul A B] [Algebra.FiniteType A B] [Algebra.IsAlgebraic A B],
    ringKrullDim A ≤ 2 → ringKrullDim B ≤ 2

/-- Dominance is expressed by the image of the generic point. The map
on generic stalks is the induced map of function fields. -/
def model : Prop :=
  ∀ {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [LocallyOfFiniteType f],
    topologicalKrullDim Y ≤ 2 → f (genericPoint X) = genericPoint Y →
    letI := (f.stalkMap (genericPoint X)).hom.toAlgebra
    Algebra.IsAlgebraic (Y.presheaf.stalk (f (genericPoint X))) X.functionField →
    topologicalKrullDim X ≤ 2

def birational : Prop :=
  ∀ {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [LocallyOfFiniteType f],
    topologicalKrullDim Y ≤ 2 → f (genericPoint X) = genericPoint Y →
    Function.Bijective (f.stalkMap (genericPoint X)) → topologicalKrullDim X ≤ 2

end Specs.GeoVolumeTwo.ModelDimension
