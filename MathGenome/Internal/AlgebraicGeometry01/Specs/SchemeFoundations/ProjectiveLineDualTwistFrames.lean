import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DifferentialChernClasses

universe u

namespace Specs.SchemeFoundations.ProjectiveLineDualTwistFrames

/-- The dual of the P07 twisting line has transition `(X₁/X₀)⁻¹` on the
ordered overlap of the two P06 standard charts over any field. -/
def DualTwistFramesStatement : Prop :=
  DifferentialChernClasses.ProjectiveLineDualFrames.{u}

end Specs.SchemeFoundations.ProjectiveLineDualTwistFrames
