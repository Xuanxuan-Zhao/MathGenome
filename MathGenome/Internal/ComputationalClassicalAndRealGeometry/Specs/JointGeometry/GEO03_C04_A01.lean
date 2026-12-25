import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Configurations

namespace JointGeometry.PappusDesarguesSpec

universe u v

/-- The six-point Pappus property implies the forward Desargues property in an
abstract projective plane. -/
def pappianImpliesDesarguesian : Prop :=
  ∀ P : ProjectivePlane.{u, v},
    ConfigurationSpec.pappianValue P → ConfigurationSpec.desarguesianValue P

end JointGeometry.PappusDesarguesSpec
