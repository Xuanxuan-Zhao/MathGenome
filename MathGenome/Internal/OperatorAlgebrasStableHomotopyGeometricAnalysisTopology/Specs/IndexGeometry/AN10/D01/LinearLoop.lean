import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.RieszCut
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Path

noncomputable section
namespace IndexGeometry.AN10.D01.LinearLoop
open Riesz
universe u
variable {A : Type u} [CStarAlgebra A]

def loop (b : A) (z : Circle) : A := 1 + ((z : ℂ) - 1) • b

def admissible (b : A) : Prop := ∀ z, IsUnit (loop b z)

def projection (b : A) : A := cut b * Ring.inverse (cut b + star (cut b) - 1)

def Expected : Prop :=
  ∀ (A : Type u) [CStarAlgebra A],
    ContinuousOn (projection : A → A) {b | admissible b} ∧
    ∀ b : A, admissible b →
      Gap b ∧ projection b * projection b = projection b ∧
      star (projection b) = projection b ∧
      ∃ H : unitInterval × Circle → A, Continuous H ∧
        (∀ x, IsUnit (H x)) ∧ (∀ t, H (t, 1) = 1) ∧
        (∀ z, H (0, z) = loop b z) ∧ (∀ z, H (1, z) = loop (projection b) z)

end IndexGeometry.AN10.D01.LinearLoop
