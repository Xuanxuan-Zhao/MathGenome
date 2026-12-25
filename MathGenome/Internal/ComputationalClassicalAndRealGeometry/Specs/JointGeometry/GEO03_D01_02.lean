import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_FieldPlane
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Configurations

namespace JointGeometry.FiniteCoordinatizationSpec

universe u v

/-- Every positive power of a prime occurs as the order of the projective
plane on the one- and two-dimensional subspaces of the corresponding field cube. -/
def primePowerPlane : Prop := FieldPlaneSpec.primePowerPlane

/-- For finite projective planes, the Desargues and Pappus properties coincide. -/
def desarguesianIffPappian : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) [Finite P.Point] [Finite P.Line],
    ConfigurationSpec.desarguesianValue P ↔ ConfigurationSpec.pappianValue P

/-- A finite Desarguesian plane has field coordinates, and its order is the
prime-power cardinality of the coordinate field. -/
def desarguesianFieldCoordinates : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) [h : Finite P.Point] [Finite P.Line],
    ConfigurationSpec.desarguesianValue P →
      ∃ (F : Type u) (_ : Field F), Finite F ∧
        ∃ p n : ℕ, p.Prime ∧ 1 ≤ n ∧ Nat.card F = p ^ n ∧
          Nonempty (IncidenceIso P.toIncidenceStructure
            (CoordinatePlaneSpec.incidence F (Fin 3 → F))) ∧
          @PlaneOrderSpec.hasOrderValue P h (p ^ n)

end JointGeometry.FiniteCoordinatizationSpec
