import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SupertraceDensity

noncomputable section
namespace Specs.IndexGeometry.GEO12.SupertraceDensity
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Spin _root_.IndexGeometry.GEO12.Heat
  _root_.IndexGeometry.GEO12.SupertraceDensity
open scoped Topology

def chart_radius : Prop :=
  ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E)
    {C : CliffordModule A.g E} {G : Grading C} {m r : ℕ} (_hd : M.dim = 2*m)
    {p : M} (B : LocalSpin G m r p) {ρ : ℝ} (N : Radial.Normal A.g ρ),
    ∀ᶠ x in 𝓝 0, Radial.radius A.g p ((N.e p).symm (B.chart x)) ^ 2 / 2 =
      ∑ i, x i * x i / 2

end Specs.IndexGeometry.GEO12.SupertraceDensity
