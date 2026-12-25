import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EMSpaces

universe u

namespace JointGeometry.EMSpaces.Specs.Expected

open JointGeometry.Spectra.Specs
open JointGeometry.SpaceCofibers.Specs

/-- The reduced suspension of a based CW space admits a based CW model. -/
def suspension_hasBasedCWModel : Prop :=
  ∀ X : BasedCW.{u}, ∃ (C : BasedCW.{u})
    (f : BasedMap C.toBasedSpace (suspension X.toBasedSpace)), HasBasedInverse f

end JointGeometry.EMSpaces.Specs.Expected
