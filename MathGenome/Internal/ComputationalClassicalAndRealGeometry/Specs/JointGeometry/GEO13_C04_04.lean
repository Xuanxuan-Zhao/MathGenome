import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_GenericClosure

namespace Specs.JointGeometry.GEO13_C04_04

open GEO13_OMin GEO13_RCF GEO13_Dimension

universe u v w

/-- The exceptional base parameters for fiberwise closure have smaller dimension. -/
def genericClosureDimensionStatement : Prop :=
  GEO13_GenericClosure.genericFiberClosureStatement.{u,v,w}

/-- For a nonempty definable set, adjoining its closure points preserves
dimension, and the set of newly adjoined points has strictly smaller dimension. -/
def closureDimensionStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {n : ℕ} {A : Set (Fin n → F)}, Definable E A → A.Nonempty →
      letI := coordinateTopology F n
      intrinsicDimension E (closure A \ A) < intrinsicDimension E A ∧
      intrinsicDimension E (closure A) = intrinsicDimension E A

end Specs.JointGeometry.GEO13_C04_04
