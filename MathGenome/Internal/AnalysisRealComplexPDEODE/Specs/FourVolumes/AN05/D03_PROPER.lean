import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C06_POLYHEDRON
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Branches
import Mathlib.Topology.Maps.Proper.Basic

namespace FourVolumes.AN05.Expected

/-- AN-05, Proposition 9.7. The target is written as ℂⁿ × ℂ. -/
def properTuple : Prop :=
  ∀ {X : TopCat.{0}} (A : ComplexSpace X) {n : ℕ}, IsStein A → 1 ≤ n →
    DimensionLE A n → ∃ (F : Fin n → GlobalHolomorphic A) (h : GlobalHolomorphic A),
      (∀ z : Cn n, IsDiscrete {x : X | tupleValue A F x = z}) ∧
      IsProperMap (fun x : X => (tupleValue A F x, globalValue A h x))

end FourVolumes.AN05.Expected
