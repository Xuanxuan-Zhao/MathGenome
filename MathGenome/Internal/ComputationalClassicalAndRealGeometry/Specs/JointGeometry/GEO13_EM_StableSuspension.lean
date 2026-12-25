import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EM

open CategoryTheory
open JointGeometry.Spectra.Specs JointGeometry.EM.Specs

universe u

namespace JointGeometry.EM.StableSuspension.Specs.Expected

/-- Stable suspension is additive and advances a representing map by the actual
structure map of the Eilenberg–Mac Lane spectrum. -/
def existsAddEquiv : Prop :=
  ∀ (P : Preadditive stableCategory.{u}) (D : Family.{u}) (X Y : BasedCW.{u})
    (h : Y.toBasedSpace = suspension X.toBasedSpace) (n : ℕ),
    letI : AddCommGroup
        (representedCohomology (convenientSuspensionSpectrum X) (spectrum D) (n : ℤ)) :=
      P.homGroup (stableLocalization.obj (convenientSuspensionSpectrum X))
        (stableLocalization.obj (convenientShift (n : ℤ) (spectrum D)))
    letI : AddCommGroup
        (representedCohomology (convenientSuspensionSpectrum Y) (spectrum D) ((n : ℤ) + 1)) :=
      P.homGroup (stableLocalization.obj (convenientSuspensionSpectrum Y))
        (stableLocalization.obj (convenientShift ((n : ℤ) + 1) (spectrum D)))
    ∃ s : representedCohomology (convenientSuspensionSpectrum X) (spectrum D) (n : ℤ) ≃+
        representedCohomology (convenientSuspensionSpectrum Y) (spectrum D) ((n : ℤ) + 1),
      IsSuspensionOnClasses D h (n : ℤ) s.toEquiv

end JointGeometry.EM.StableSuspension.Specs.Expected
