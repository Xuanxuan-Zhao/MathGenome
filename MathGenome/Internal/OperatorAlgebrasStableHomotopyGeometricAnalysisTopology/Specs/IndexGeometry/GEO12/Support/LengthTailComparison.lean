import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ActionChartEquation

noncomputable section
open scoped Manifold ContDiff
open Set MeasureTheory
namespace IndexGeometry.GEO12.LengthTailComparison
open Geometry RicciFlow ActionVariation

def Estimate : Prop :=
  ∀ {M : Manifold} (g : ℝ → RiemannianMetric M) (T : ℝ) (a : M)
    (d f : ℝ) (K : Set (Model M)) (D δ : ℝ),
    Closed M → 0 < T → IsFlow g (Ico 0 T) → 0 < d → d ≤ f → f < T →
    IsCompact K → K ⊆ interior (extChartAt M.model a).target → 0 < D → 0 < δ →
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (b l R : ℝ), b ∈ Ioo 0 T → 0 ≤ l → l < R → R ≤ Real.sqrt T → R-l = δ →
    ∀ Q : ℝ → Model M, ContDiffOn ℝ ∞ Q (Icc l R) → MapsTo Q (Icc l R) K →
    (∀ r ∈ Icc l R, b-r^2 ∈ Icc d f) → (∀ r ∈ Ioo l R, ‖deriv Q r‖ ≤ D) →
    ∀ h : ℝ × Model M, ‖h‖ < ε →
    let L := lagrangian (chartMetric g b a) (chartPotential g b a)
    0 < 1+h.1 ∧ (∀ r ∈ Icc l R, Q r + (r-l) • h.2 ∈ (extChartAt M.model a).target) ∧
    (∫ r in Icc l R, (1+h.1) * L (r+(r-l)*h.1) (Q r+(r-l) • h.2)
      ((1+h.1)⁻¹ • (deriv Q r+h.2))) -
      (∫ r in Icc l R, L r (Q r) (deriv Q r)) ≤ C * ‖h‖

end IndexGeometry.GEO12.LengthTailComparison
