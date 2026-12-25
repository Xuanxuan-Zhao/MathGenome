import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Incidence

namespace JointGeometry.GraphSpread

universe u v

variable (K : Type u) [Field K] (W : Type v) [AddCommGroup W] [Module K W]

/-- Line labels for the graph spread. The left summand labels vertical lines,
and the right summand labels graphs by slope and intercept. -/
abbrev Line (M : Set (W →ₗ[K] W)) : Type v :=
  Sum W ({m // m ∈ M} × W)

/-- The incidence structure on pairs of vectors, with vertical lines and
graphs of the endomorphisms in `M`. -/
def incidence (M : Set (W →ₗ[K] W)) : IncidenceStructure.{v, v} :=
  IncidenceStructure.ofRelation (W × W) (Line K W M) fun p l =>
    match l with
    | .inl a => p.1 = a
    | .inr (m, b) => p.2 = m.val p.1 + b

end JointGeometry.GraphSpread
