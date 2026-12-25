import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_CoordinatePlane
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Configurations

namespace JointGeometry.CoordinateDesarguesSpec

universe u v

/-- Forward Desargues in the point-line model of a three-dimensional space.
A right space over a division ring `D` uses the acting ring `Dᵐᵒᵖ`. -/
def desarguesian : Prop :=
  ∀ {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V],
    Module.finrank K V = 3 →
    ∀ P : ProjectivePlane.{v, v},
      P.toIncidenceStructure = CoordinatePlaneSpec.incidence K V →
      ConfigurationSpec.desarguesianValue P

end JointGeometry.CoordinateDesarguesSpec
