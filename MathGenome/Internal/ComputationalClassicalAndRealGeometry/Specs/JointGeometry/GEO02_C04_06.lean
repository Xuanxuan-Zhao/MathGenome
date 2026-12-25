import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_06_Cancel
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_06_Euler

namespace Specs.JointGeometry.GEO02

open ModuleDefs ResolutionDefs

/-- A supplied graded free resolution reduces to a minimal one by finitely many
unit cancellations. Its graded Betti counts agree with those of every minimal
resolution of the same quotient and give the Hilbert numerator coefficientwise. -/
def minimalResolutionBettiType : Prop :=
  ∀ {k : Type*} [Field k] {n r : ℕ} {target : Fin r → ℤ}
    {N : Submodule (Polynomial k n) (FreeModule k n r)}
    (R : FiniteGradedFreeResolution target N),
    ∃ T : FiniteGradedFreeResolution target N,
      Relation.ReflTransGen Cancel.CancellationStep T R ∧
      isMinimal T ∧
      (∀ U : FiniteGradedFreeResolution target N, isMinimal U →
        ∀ (i : ℕ) (d : ℤ), bettiNumber T i d = bettiNumber U i d) ∧
      ∀ d : ℤ, (Euler.oneSubShift ^ n) (hilbertSeries target N) d =
        ∑ i ∈ Finset.range (T.length + 1), (-1 : ℤ)^i * (bettiNumber T i d : ℤ)

end Specs.JointGeometry.GEO02
