import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_PlaneOrder

namespace JointGeometry.ProjectivePlane

universe u v

variable (P : ProjectivePlane.{u, v})

/-- A finite projective plane has order `q` when each line contains `q + 1` points. -/
def HasOrder [Finite P.Point] (q : ℕ) : Prop :=
  ∀ l : P.Line, Nat.card {p : P.Point // P.Incident p l} = q + 1

open Classical in
/-- The incidence matrix with line rows and point columns. -/
noncomputable def incidenceMatrix : Matrix P.Line P.Point ℤ :=
  Matrix.of fun l p => if P.Incident p l then 1 else 0

/-- The same incidence matrix with its entries cast to the rationals. -/
noncomputable def rationalIncidenceMatrix : Matrix P.Line P.Point ℚ :=
  P.incidenceMatrix.map (fun z : ℤ => (z : ℚ))

open Classical in
@[simp]
theorem incidenceMatrix_apply (l : P.Line) (p : P.Point) :
    P.incidenceMatrix l p = if P.Incident p l then 1 else 0 :=
  rfl

@[simp]
theorem rationalIncidenceMatrix_apply (l : P.Line) (p : P.Point) :
    P.rationalIncidenceMatrix l p = (P.incidenceMatrix l p : ℚ) :=
  rfl

end JointGeometry.ProjectivePlane
