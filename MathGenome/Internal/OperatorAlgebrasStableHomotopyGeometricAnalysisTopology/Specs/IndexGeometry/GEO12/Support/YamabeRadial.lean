import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeFlow
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace IndexGeometry.GEO12.Yamabe
abbrev Flat (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Trace of the second derivatives along the standard coordinate lines. -/
def flatLap {n : ℕ} (v : Flat n → ℝ) (x : Flat n) : ℝ :=
  ∑ i : Fin n, deriv (deriv (fun t : ℝ => v (x + t • EuclideanSpace.single i 1))) 0

def radialSolution (n : ℕ) (R : ℝ) (v : Flat n → ℝ) : Prop :=
  ContDiff ℝ 2 v ∧ v 0 = 1 ∧ (∀ x, 0 < v x) ∧
  (∀ x y, ‖x‖ = ‖y‖ → v x = v y) ∧
  ∀ x, -a n * flatLap v x = R * v x ^ p n

def bubble (n : ℕ) (R : ℝ) (x : Flat n) : ℝ :=
  (1 + R * ‖x‖ ^ 2 / (4 * (n : ℝ) * (n - 1))) ^ (-((n : ℝ) - 2) / 2)

end IndexGeometry.GEO12.Yamabe

namespace Specs.IndexGeometry.GEO12.Yamabe
open _root_.IndexGeometry.GEO12.Yamabe
def radialClassificationType : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ R : ℝ, 0 < R →
    radialSolution n R (bubble n R) ∧ (∀ x, bubble n R x ≤ 1) ∧
    ∀ v, radialSolution n R v → v = bubble n R
end Specs.IndexGeometry.GEO12.Yamabe
