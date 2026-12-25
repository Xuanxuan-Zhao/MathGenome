import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_02_Delete
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_PlaneCount

namespace JointGeometry.FinitePlaneSpec

universe u v

/-- GEO03-D01-01, with a common order for the projective plane and all its deletions. -/
def orderIncidenceAndDeletion : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) [Finite P.Point] [Finite P.Line],
    ∃ q : ℕ, 2 ≤ q ∧
      PlaneOrderSpec.hasOrderValue P q ∧
      (∀ p : P.Point, Nat.card {l : P.Line // P.Incident p l} = q + 1) ∧
      Nat.card P.Point = q ^ 2 + q + 1 ∧
      Nat.card P.Line = q ^ 2 + q + 1 ∧
      (∀ [Fintype P.Point] [DecidableEq P.Line],
        PlaneOrderSpec.incidenceMatrixValue P * (PlaneOrderSpec.incidenceMatrixValue P).transpose =
          (q : ℤ) • (1 : Matrix P.Line P.Line ℤ) + Matrix.of (fun _ _ => 1) ∧
        PlaneOrderSpec.rationalIncidenceMatrixValue P *
            (PlaneOrderSpec.rationalIncidenceMatrixValue P).transpose =
          (q : ℚ) • (1 : Matrix P.Line P.Line ℚ) + Matrix.of (fun _ _ => 1)) ∧
      ∀ H : P.Line,
        let I := P.toIncidenceStructure.deleteLine H
        (∃ A : AffinePlane.{u, v}, A.toIncidenceStructure = I) ∧
        Nat.card I.Point = q ^ 2 ∧
        Nat.card (P.DeletedParallelClasses H) = q + 1 ∧
        (∀ c : P.DeletedParallelClasses H,
          Nat.card {l : I.Line // Quot.mk I.Parallel l = c} = q) ∧
        ∃ e : P.DeletedParallelClasses H ≃ {p : P.Point // P.Incident p H},
          ∀ l : I.Line, e (Quot.mk I.Parallel l) = DeletionSpec.intersectionValue P H l

end JointGeometry.FinitePlaneSpec
