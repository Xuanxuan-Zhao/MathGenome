import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EulerIntegral
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Homology
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax

namespace Specs.JointGeometry.GEO13_CompactEuler

open GEO13_EulerIntegral
open _root_.JointGeometry.OrderedRing
open _root_.JointGeometry.Homology.Specs

universe u

/-- The geometric Euler characteristic of a compact real semialgebraic set
equals its ordinary singular Euler characteristic. The finite Betti range
and equality hold in particular over `ZMod 2` and over `ℚ`. -/
def statement : Prop :=
  ∀ {n : ℕ} (X : Set (Fin n → ℝ)), IsCompact X → IsSemialgebraic X →
    ∀ (F : Type u) [Field F],
      ∃ h : FiniteType F (fun j : ℕ => H F (TopCat.of X) (j : ℤ)),
        eulerCharacteristic X = ordinaryEuler F (TopCat.of X) h

end Specs.JointGeometry.GEO13_CompactEuler
