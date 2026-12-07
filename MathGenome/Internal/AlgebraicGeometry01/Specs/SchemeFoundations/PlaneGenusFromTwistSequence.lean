import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveTwistCohomology
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.PlaneGenusFromTwistSequence

open ProjectiveTwistCohomology (ProjectiveComparison)
open ProjectiveTwistSheaves (Model modelTwist)
open DerivedSchemeSections (baseCohomologyValue)
open _root_.SchemeFoundations.LineBundleSpecs (unit)

/-- The genus calculation for a closed subscheme of the projective plane
whose pushed structure sheaf has the indicated twist presentation. -/
def PlaneGenusStatement : Prop :=
  ∀ (k : Type u) [Field k] (d : ℕ) (M : ProjectiveComparison (CommRingCat.of k) 2)
    {Z : Scheme.{u}} (j : Z ⟶ (Model M.p).left) [IsClosedImmersion j]
    (f : modelTwist M.p (-(d : ℤ)) ⟶ unit (Model M.p).left),
    let g : unit (Model M.p).left ⟶ (Scheme.Modules.pushforward j).obj (unit Z) :=
      SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom
    ∀ (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact →
      Module.finrank k ((baseCohomologyValue (j ≫ (Model M.p).hom) ⊤ 1).obj (unit Z)) =
        (d - 1) * (d - 2) / 2

end Specs.SchemeFoundations.PlaneGenusFromTwistSequence
