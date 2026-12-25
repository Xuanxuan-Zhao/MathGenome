import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cells

namespace Specs.JointGeometry.GEO13_UniformStep

open GEO13_OMin GEO13_Cells
universe u v w

/-- The uniform finiteness step of the simultaneous induction in GEO13-C06-02. -/
def uniformStepStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {n : ℕ}, 1 < n →
      (∀ m < n, U E m ∧ D E m ∧ P E m) → U E n

end Specs.JointGeometry.GEO13_UniformStep
