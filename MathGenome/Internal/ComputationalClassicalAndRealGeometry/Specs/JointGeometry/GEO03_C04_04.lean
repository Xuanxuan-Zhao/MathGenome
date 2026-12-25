import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Configurations
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_CoordinatePlane

namespace JointGeometry.PappusSpec

universe u v

/-- Pappus's theorem in the projective plane of a three-dimensional
vector space over a commutative field. -/
def coordinatePappus : Prop :=
  ∀ {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V],
    Module.finrank F V = 3 →
    ∀ (P : ProjectivePlane.{v, v}),
      P.toIncidenceStructure = CoordinatePlaneSpec.incidence F V →
      ConfigurationSpec.pappianValue P

end JointGeometry.PappusSpec
