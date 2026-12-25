import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_06_Cancel
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_06_Compare
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_06_Euler
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_06

namespace JointGeometry.GEO02

open Specs.JointGeometry.GEO02 (minimalResolutionBettiType)

/-- Minimalization of a supplied resolution, invariance of its graded Betti
numbers, and the Hilbert numerator formula using those numbers. -/
theorem minimalResolutionBetti : minimalResolutionBettiType := by
  intro k _ n r target N R
  obtain ⟨T, steps, minimal⟩ := Cancel.minimize R
  exact ⟨T, steps, minimal, fun U hU => Compare.bettiNumber_eq T U minimal hU,
    Euler.hilbertNumerator_eq_betti T⟩

end JointGeometry.GEO02
