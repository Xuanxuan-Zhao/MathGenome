import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Heat
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry
namespace Specs.IndexGeometry.GEO12

def liYau : Prop :=
  ∀ (M : Manifold) (g : RiemannianMetric M), Closed M → 1 ≤ M.dim →
    ConnectedSpace M → (∀ x v, 0 ≤ ricci g x v v) →
    ∀ u : ℝ → M → ℝ, Heat.ScalarSolves g u → (∀ t, 0 < t → ∀ x, 0 < u t x) →
    (∀ t, 0 < t → ∀ x,
      let X := gradient g (fun y => Real.log (u t y)) x
      g.g x X X - deriv (fun r => Real.log (u r x)) t ≤ (M.dim : ℝ) / (2*t)) ∧
    (∀ s t : ℝ, 0 < s → s < t → ∀ x y,
      u s x ≤ u t y * (t/s)^((M.dim : ℝ)/2) *
        Real.exp ((distance g x y).toReal ^ 2 / (4*(t-s))))

end Specs.IndexGeometry.GEO12
