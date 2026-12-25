import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EM

open CategoryTheory
open JointGeometry.Spectra.Specs JointGeometry.Homology.Specs
open JointGeometry.EMSpaces.Specs JointGeometry.EM.Specs

universe u

namespace JointGeometry.EM.SuspensionPinch.Specs.Expected

/-- The ordinary comparison identifies addition on a reduced suspension. -/
def preservesAdd : Prop :=
  ∀ (D : Family.{u}) (e : Comparison D), IsOrdinaryComparison D e →
  ∀ (P : Preadditive stableCategory.{u}) (X Y : BasedCW.{u}),
    Y.toBasedSpace = suspension X.toBasedSpace →
  ∀ n : ℕ,
    letI : AddCommGroup
        (representedCohomology (convenientSuspensionSpectrum Y) (spectrum D) n) :=
      P.homGroup (stableLocalization.obj (convenientSuspensionSpectrum Y))
        (stableLocalization.obj (convenientShift (n : ℤ) (spectrum D)))
    ∀ x y : representedCohomology (convenientSuspensionSpectrum Y) (spectrum D) n,
      e Y n (x + y) = e Y n x + e Y n y

end JointGeometry.EM.SuspensionPinch.Specs.Expected
