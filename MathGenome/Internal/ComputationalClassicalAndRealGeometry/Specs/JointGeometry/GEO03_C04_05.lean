import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Configurations
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_CoordinatePlane
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Space

namespace JointGeometry.CoordinatizationCriteriaSpec

universe u v u' v' w

/-- The forward Desargues property characterizes planes over division rings,
using right homogeneous coordinates. -/
def desarguesianIffDivisionRing : Prop :=
  ∀ P : ProjectivePlane.{u, v},
    ConfigurationSpec.desarguesianValue P ↔
      ∃ (D : Type u) (_ : DivisionRing D),
        Nonempty (IncidenceIso P.toIncidenceStructure
          (CoordinatePlaneSpec.incidence Dᵐᵒᵖ (Fin 3 → D)))

/-- The six-point Pappus property characterizes planes over commutative fields. -/
def pappianIffField : Prop :=
  ∀ P : ProjectivePlane.{u, v},
    ConfigurationSpec.pappianValue P ↔
      ∃ (F : Type u) (_ : Field F),
        Nonempty (IncidenceIso P.toIncidenceStructure
          (CoordinatePlaneSpec.incidence F (Fin 3 → F)))

/-- The forward Desargues property characterizes the planes that occur as
full incidence planes of projective three-spaces. -/
def desarguesianIffEmbeds : Prop :=
  ∀ P : ProjectivePlane.{u, v},
    ConfigurationSpec.desarguesianValue P ↔
      ∃ S : ProjectiveSpace3.{u, u, u}, Nonempty (PlaneEmbedding P S)

/-- The implication from an embedding also applies when the sorts of the
ambient space live in independent universes. -/
def desarguesianOfEmbedding : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) (S : ProjectiveSpace3.{u', v', w}),
    PlaneEmbedding P S → ConfigurationSpec.desarguesianValue P

end JointGeometry.CoordinatizationCriteriaSpec
