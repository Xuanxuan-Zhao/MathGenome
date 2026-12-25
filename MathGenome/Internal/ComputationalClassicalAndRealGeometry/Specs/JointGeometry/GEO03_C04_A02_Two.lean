import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_CoordinatePlane
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_02_Delete
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C02_02_RightChart
import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Cardinal.Finite

namespace JointGeometry.BinaryPlaneSpec

universe u v

/-- The affine coordinate plane over the two-element field. -/
def affine : IncidenceStructure where
  Point := ZMod 2 × ZMod 2
  Line := {s : Set (ZMod 2 × ZMod 2) //
    ∃ x d : ZMod 2 × ZMod 2, d ≠ 0 ∧ s = RightChartSpec.affineLine (K := ZMod 2) x d}
  Incident p l := p ∈ l.val

/-- A two-point affine line forces the smallest affine and projective planes. -/
def twoPointDeletion : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) (H : P.Line)
    (l : (P.toIncidenceStructure.deleteLine H).Line),
    Nat.card {p : (P.toIncidenceStructure.deleteLine H).Point // (P.toIncidenceStructure.deleteLine H).Incident p l} = 2 →
    (∀ m : (P.toIncidenceStructure.deleteLine H).Line,
      Nat.card {p : (P.toIncidenceStructure.deleteLine H).Point // (P.toIncidenceStructure.deleteLine H).Incident p m} = 2) ∧
    Nat.card (P.toIncidenceStructure.deleteLine H).Point = 4 ∧
    Nat.card (P.DeletedParallelClasses H) = 3 ∧
    Nonempty (IncidenceIso (P.toIncidenceStructure.deleteLine H) affine) ∧
    Nonempty (IncidenceIso P.toIncidenceStructure
      (CoordinatePlaneSpec.incidence (ZMod 2)ᵐᵒᵖ (Fin 3 → ZMod 2)))

end JointGeometry.BinaryPlaneSpec
