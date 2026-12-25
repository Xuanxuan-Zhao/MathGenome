import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_PlaneOrder
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Cast.Defs

namespace JointGeometry.PlaneCountSpec

universe u v

def orderExists : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) [Finite P.Point] [Finite P.Line],
    ∃ q : ℕ, 2 ≤ q ∧ PlaneOrderSpec.hasOrderValue P q

def pencilCardinality : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) [Finite P.Point] [Finite P.Line]
      (q : ℕ), PlaneOrderSpec.hasOrderValue P q →
    ∀ p : P.Point, Nat.card {l : P.Line // P.Incident p l} = q + 1

def pointLineCardinalities : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) [Finite P.Point] [Finite P.Line]
      (q : ℕ), PlaneOrderSpec.hasOrderValue P q →
    Nat.card P.Point = q ^ 2 + q + 1 ∧ Nat.card P.Line = q ^ 2 + q + 1

def incidenceGram : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) [Fintype P.Point] [DecidableEq P.Line]
      (q : ℕ), PlaneOrderSpec.hasOrderValue P q →
    PlaneOrderSpec.incidenceMatrixValue P * (PlaneOrderSpec.incidenceMatrixValue P).transpose =
      (q : ℤ) • (1 : Matrix P.Line P.Line ℤ) + Matrix.of (fun _ _ => 1)

def rationalIncidenceGram : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) [Fintype P.Point] [DecidableEq P.Line]
      (q : ℕ), PlaneOrderSpec.hasOrderValue P q →
    PlaneOrderSpec.rationalIncidenceMatrixValue P *
        (PlaneOrderSpec.rationalIncidenceMatrixValue P).transpose =
      (q : ℚ) • (1 : Matrix P.Line P.Line ℚ) + Matrix.of (fun _ _ => 1)

end JointGeometry.PlaneCountSpec
