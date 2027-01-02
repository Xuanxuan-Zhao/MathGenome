import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciFlow

noncomputable section
open scoped ENNReal
namespace IndexGeometry.GEO12.VolumeLower
open Geometry RicciFlow
variable {M : Manifold}

def ballVol {g : RiemannianMetric M} (V : Volume g) (x : M) (r : ℝ) : ℝ :=
  (V.measure.μ {y | distance g x y < ENNReal.ofReal r}).toReal

end IndexGeometry.GEO12.VolumeLower

namespace Specs.IndexGeometry.GEO12.VolumeLower
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.RicciFlow
open _root_.IndexGeometry.GEO12.VolumeLower

def estimate : Prop :=
  ∀ (n : ℕ) (K : ℝ), ∃ C : ℝ, ∀ (M : Manifold), M.dim = n → Closed M →
    ConnectedSpace M → ∀ (g : RiemannianMetric M) (V : Volume g) (r : ℝ), 0 < r →
    (∀ y : M, r^2 * rmNorm g y ≤ K) → ∀ x : M,
    0 < ballVol V x r ∧ mu g V (r^2) ≤ C + Real.log (ballVol V x r / r^n)

def lower : Prop :=
  ∀ (n : ℕ) (K L : ℝ), ∃ κ : ℝ, 0 < κ ∧ ∀ (M : Manifold), M.dim = n → Closed M →
    ConnectedSpace M → ∀ (g : RiemannianMetric M) (V : Volume g) (r : ℝ), 0 < r →
    (∀ y : M, r^2 * rmNorm g y ≤ K) → L ≤ mu g V (r^2) →
    ∀ x : M, κ ≤ ballVol V x r / r^n

/-- c denotes the length dilation, so the metric dilation is c². -/
def scaling : Prop :=
  ∀ (M : Manifold), Closed M → ∀ (g h : RiemannianMetric M)
    (V : Volume g) (U : Volume h) (c : ℝ), 0 < c →
    (∀ x v w, h.g x v w = c^2 * g.g x v w) → ∀ (x : M) (r : ℝ), 0 < r →
    ballVol U x (c*r) / (c*r)^M.dim = ballVol V x r / r^M.dim

end Specs.IndexGeometry.GEO12.VolumeLower
