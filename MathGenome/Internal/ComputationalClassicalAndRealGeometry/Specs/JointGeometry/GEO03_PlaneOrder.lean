import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Incidence
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Rat.Defs

namespace JointGeometry.PlaneOrderSpec

universe u v

set_option linter.checkUnivs false

def hasOrderType :=
  (P : ProjectivePlane.{u, v}) → [Finite P.Point] → ℕ → Prop

def hasOrderValue : hasOrderType.{u, v} :=
  fun P _ q => ∀ l : P.Line, Nat.card {p : P.Point // P.Incident p l} = q + 1

def incidenceMatrixType :=
  (P : ProjectivePlane.{u, v}) → Matrix P.Line P.Point ℤ

noncomputable def incidenceMatrixValue : incidenceMatrixType.{u, v} := by
  classical
  exact fun P => Matrix.of fun l p => if P.Incident p l then 1 else 0

def rationalIncidenceMatrixType :=
  (P : ProjectivePlane.{u, v}) → Matrix P.Line P.Point ℚ

noncomputable def rationalIncidenceMatrixValue : rationalIncidenceMatrixType.{u, v} :=
  fun P => (incidenceMatrixValue P).map (fun z : ℤ => (z : ℚ))

end JointGeometry.PlaneOrderSpec
