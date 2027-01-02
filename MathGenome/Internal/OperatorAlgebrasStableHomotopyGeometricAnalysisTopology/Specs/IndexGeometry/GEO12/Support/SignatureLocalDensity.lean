import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignatureRadial

noncomputable section
namespace IndexGeometry.GEO12.SignatureLocalDensity
open Geometry Forms Characteristic

def densityType : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (g : RiemannianMetric M) (o : Orientation M)
    (k : ℕ) (hd : M.dim = 4*k), 0 < M.dim →
    let L : ScalarForm M ℂ M.dim := (show 2*(2*k) = M.dim by omega) ▸ lForm g (2*k)
    SmoothScalar L ∧ ∀ (p : M) (R : SignatureRadial.Model g o k p),
      L p (R.b p) = SupertraceDensity.density R.Q (fun _ => true)

end IndexGeometry.GEO12.SignatureLocalDensity
