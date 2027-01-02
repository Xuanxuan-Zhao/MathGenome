import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DiskDirichlet

noncomputable section
open Set Metric
open scoped ContDiff
open P201Specs P201Specs.Elliptic P201Specs.Elliptic.NewtonHessian
namespace IndexGeometry.GEO12.DiskUniformization
open DiskDirichlet

/-- F gives isothermal coordinates, P parametrizes the metric disk.
The metric in the given coordinates is the inverse of its dual matrix. -/
def Parametrization (g : MetricData) (F P : Plane → Plane) (r : Plane → ℝ) : Prop :=
  ContDiffOn ℝ ∞ F D ∧ ContDiffOn ℝ ∞ P D ∧
  MapsTo F D D ∧ MapsTo P D D ∧ InvOn F P D D ∧
  MapsTo F (sphere 0 1) (sphere 0 1) ∧ MapsTo P (sphere 0 1) (sphere 0 1) ∧
  ContDiffOn ℝ ∞ r D ∧ ∀ x ∈ D,
    let A := fderivWithin ℝ F D x
    0 < r x ∧ 0 < (Matrix.of fun i j : Fin 2 => A (coordinate 2 j) i).det ∧
    ∀ v w : Plane, (∑ i, ∑ j, (g.a x)⁻¹ i j * v i * w j) =
      r x * ∑ i, A v i * A w i

def uniformizationType : Prop :=
  ∀ g : MetricData, ∃ F P r, Parametrization g F P r

end IndexGeometry.GEO12.DiskUniformization
