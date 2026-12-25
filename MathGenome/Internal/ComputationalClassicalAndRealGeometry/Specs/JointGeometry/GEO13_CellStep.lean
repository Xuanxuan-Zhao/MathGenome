import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cells

namespace Specs.JointGeometry.GEO13_CellStep

open GEO13_OMin GEO13_Cells

universe u v w

/-- The cylindrical decomposition step of GEO13-C06-02 in dimensions at least two. -/
def cellStepStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u, v, w} F), IsOMinimal E →
    ∀ n : ℕ, 1 < n →
      U E n → (∀ m < n, D E m) → (∀ m < n, P E m) → D E n

end Specs.JointGeometry.GEO13_CellStep
