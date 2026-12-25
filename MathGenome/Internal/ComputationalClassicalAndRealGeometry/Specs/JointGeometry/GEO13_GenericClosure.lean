import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Definability
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Dimension

namespace Specs.JointGeometry.GEO13_GenericClosure

open GEO13_OMin GEO13_Definability GEO13_Dimension

universe u v w

/-- The exceptional parameters for commuting closure with passage to a fiber
form a definable set of dimension strictly smaller than the base dimension. -/
def genericFiberClosureStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m n : ℕ} {A : Set (Fin m ⊕ Fin n → F)}, Definable E A →
      letI : TopologicalSpace F := Preorder.topology F
      let exceptional := {x : Fin m → F | closure (fiber A x) ≠ fiber (closure A) x}
      Definable E exceptional ∧ intrinsicDimension E exceptional < (m : WithBot ℕ)

end Specs.JointGeometry.GEO13_GenericClosure
