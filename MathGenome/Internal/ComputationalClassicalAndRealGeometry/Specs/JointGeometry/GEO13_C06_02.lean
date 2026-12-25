import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cells

namespace Specs.JointGeometry.GEO13_C06_02

open GEO13_OMin GEO13_Cells

universe u v w

/-- Definable families with finite scalar fibers have a uniform cardinality bound. -/
def uniformFinitenessStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E → ∀ n, U E (n + 1)

/-- Every finite family of definable sets admits a compatible definable
cylindrical decomposition. -/
def cellDecompositionStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E → ∀ n, D E n

/-- The decomposition can also respect the domains of finitely many definable
scalar maps and make each map continuous on the cells in its domain. -/
def piecewiseContinuityStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E → ∀ n, P E n

end Specs.JointGeometry.GEO13_C06_02
