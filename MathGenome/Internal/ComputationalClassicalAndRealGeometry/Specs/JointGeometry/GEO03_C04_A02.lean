import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Configurations
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_CoordinatePlane

namespace JointGeometry.DesarguesianCoordinatizationSpec

universe u v

/-- A projective plane satisfying the forward Desargues condition admits
right homogeneous coordinates over a division ring. -/
def coordinatization : Prop :=
  ∀ (P : ProjectivePlane.{u, v}), ConfigurationSpec.desarguesianValue P →
    ∃ (D : Type u) (_ : DivisionRing D),
      Nonempty (IncidenceIso P.toIncidenceStructure
        (CoordinatePlaneSpec.incidence Dᵐᵒᵖ (Fin 3 → D)))

end JointGeometry.DesarguesianCoordinatizationSpec
