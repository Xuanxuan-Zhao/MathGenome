import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Incidence

namespace JointGeometry.GraphSpreadSpec

universe u v

set_option linter.checkUnivs false

def lineType :=
  (K : Type u) → [Field K] → (W : Type v) → [AddCommGroup W] → [Module K W] →
    Set (W →ₗ[K] W) → Type v

/-- Vertical labels carry an abscissa, and graph labels carry a permitted slope and
an intercept. -/
def lineValue : lineType.{u, v} := fun _ _ W _ _ M =>
  Sum W ({m // m ∈ M} × W)

def incidenceType :=
  (K : Type u) → [Field K] → (W : Type v) → [AddCommGroup W] → [Module K W] →
    Set (W →ₗ[K] W) → IncidenceStructure.{v, v}

def incidenceValue : incidenceType.{u, v} := fun _ _ W _ _ M =>
  { Point := W × W
    Line := Sum W ({m // m ∈ M} × W)
    Incident := fun p l =>
      match l with
      | .inl a => p.1 = a
      | .inr (m, b) => p.2 = m.val p.1 + b }

end JointGeometry.GraphSpreadSpec
