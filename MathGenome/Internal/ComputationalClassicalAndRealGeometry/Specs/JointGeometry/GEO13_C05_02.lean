import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax
import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Constructions

namespace Specs.JointGeometry.GEO13_C05_02

open _root_.JointGeometry.OrderedRing

/-- The semialgebraic power inequality over an arbitrary real closed field.
Closedness and continuity use the product order topology. Boundedness is
expressed by a common bound on the absolute values of the coordinates. -/
def PowerInequality : Prop :=
  ∀ {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    {n : ℕ} {X : Set (Fin n → F)} (f g : X → F),
    letI : TopologicalSpace F := Preorder.topology F
    IsClosed X →
    (∃ B : F, ∀ x ∈ X, ∀ i : Fin n, |x i| ≤ B) →
    IsSemialgebraic X →
    IsSemialgebraicMap (fun x (_ : Fin 1) => f x) →
    IsSemialgebraicMap (fun x (_ : Fin 1) => g x) →
    Continuous f → Continuous g →
    (∀ x : X, f x = 0 → g x = 0) →
    ∃ (N : ℕ) (C : F), 0 < N ∧ 0 < C ∧ ∀ x : X, |g x| ^ N ≤ C * |f x|

end Specs.JointGeometry.GEO13_C05_02
