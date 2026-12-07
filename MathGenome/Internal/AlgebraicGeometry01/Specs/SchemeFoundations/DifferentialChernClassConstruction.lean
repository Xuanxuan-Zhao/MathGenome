import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DifferentialChernClasses

open AlgebraicGeometry
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.DifferentialChernClasses

universe u

namespace Specs.SchemeFoundations.DifferentialChernClassConstruction

/-- The Picard class has the logarithmic transition formula on every finite affine
frame cover, is additive under tensor product, and vanishes on the unit. -/
def Construction : Prop :=
  ∃ c : ChernFamily.{u}, IsChernFamily c

/-- All finite affine frame covers for the same sheaf give the same class
in derived cohomology. -/
def CoverIndependence : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [IsSeparated p]
    {J K : Type u} [LinearOrder J] [Fintype J] [LinearOrder K] [Fintype K]
    {M : X.Modules} (T : AffineFrames M J) (T' : AffineFrames M K) {c c' : HOne p},
    Represents p T c → Represents p T' c' → c = c'

end Specs.SchemeFoundations.DifferentialChernClassConstruction
