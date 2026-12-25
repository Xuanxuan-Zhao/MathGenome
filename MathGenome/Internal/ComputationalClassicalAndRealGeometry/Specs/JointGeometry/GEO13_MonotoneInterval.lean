import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_OMin

namespace Specs.JointGeometry.GEO13_MonotoneInterval

open Set GEO13_OMin
universe u v w

/-- A scalar function definable on a nonempty open interval has a nonempty
open subinterval of constancy or continuous strict monotonicity. The graph
condition uses only values in the given interval. -/
def monotoneIntervalStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
  ∀ (E : Expansion.{u,v,w} F), IsOMinimal E →
  ∀ {a : WithBot F} {b : WithTop F} {f : F → F},
    (openInterval a b).Nonempty →
    Definable E {z : Fin 2 → F | z 0 ∈ openInterval a b ∧ f (z 0) = z 1} →
    ∃ c d : F, c < d ∧ Ioo c d ⊆ openInterval a b ∧
      (letI := Preorder.topology F
       ContinuousOn f (Ioo c d)) ∧
      ((∃ y : F, ∀ x ∈ Ioo c d, f x = y) ∨
        StrictMonoOn f (Ioo c d) ∨ StrictAntiOn f (Ioo c d))

end Specs.JointGeometry.GEO13_MonotoneInterval
