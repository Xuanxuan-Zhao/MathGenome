import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Configurations
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_CoordinatePlane

namespace JointGeometry.CoordinateCommutativitySpec

universe u v w

/-- A division ring coordinatizing a Pappian projective plane is commutative.
The model uses the right regular action on homogeneous coordinate vectors. -/
def scalarsCommute : Prop :=
  ∀ (D : Type u) [DivisionRing D] (P : ProjectivePlane.{v, w}),
    ConfigurationSpec.pappianValue P →
    IncidenceIso P.toIncidenceStructure
      (CoordinatePlaneSpec.incidence Dᵐᵒᵖ (Fin 3 → D)) →
    ∀ l m : D, l * m = m * l

end JointGeometry.CoordinateCommutativitySpec
