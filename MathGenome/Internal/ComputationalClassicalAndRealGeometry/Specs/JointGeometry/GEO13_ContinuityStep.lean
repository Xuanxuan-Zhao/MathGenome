import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CellGeometry

namespace Specs.JointGeometry.GEO13_ContinuityStep

open GEO13_OMin GEO13_Cells

universe u v w

/-- The piecewise-continuity step of the induction in GEO13-C06-02. -/
def continuityStepStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ n : ℕ, 1 < n → D E n →
      (∀ m < n, D E m) → (∀ m < n, P E m) → P E n

end Specs.JointGeometry.GEO13_ContinuityStep
