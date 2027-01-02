import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignatureTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LocalSpinForms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ChernForms

noncomputable section
namespace IndexGeometry.GEO12.D01_09
open Geometry Forms DeRhamCompare SignatureTrace Characteristic Roots
set_option maxHeartbeats 1200000

/-- The singular class is represented by the image of the normalized L-form
under the same multiplicative comparison that realizes integral Chern and
Pontryagin classes. The middle pairing is on real singular cohomology. -/
def result : Prop :=
  ∃ F : Family ℂ, Comparison F ∧ ChernForms.Classes F ∧
  ∀ {M : Manifold} (hc : Closed M) (k : ℕ) (hd : M.dim = 4*k)
    (g : RiemannianMetric M) (o : Orientation M) (z : IC M M.dim), Fundamental o z →
    let e : 2*k + 2*k = M.dim := by omega
    let L : ScalarForm M ℂ M.dim := (show 2*(2*k) = M.dim by omega) ▸ lForm g (2*k)
    ∃ (V : Submodule ℝ (ScalarForm M ℝ (2*k))) (B : LinearMap.BilinForm ℝ V),
      FiniteDimensional ℝ V ∧ CupModel e z V B ∧ DeRham L 0 ∧
      (TOP08.signature B : ℂ) = F M hc M.dim L z ∧
      ∀ P : ChartPartition M, (TOP08.signature B : ℂ) = integrateForm o P L

/-- Top homogeneity in the ungraded dual spin character and the
degree-eight invariant polynomial in normalized Pontryagin generators. -/
def polynomials : Prop :=
  (∀ m (a : Fin m → ℝ), LocalSpinForms.product false m a =
    (∏ i, ell m (Roots.z (root (a i)))).coeff m) ∧
  ∀ n (a : Fin (n/2) → ℝ),
    let A := rotation n a
    45 * lPoly 4 A = 7 * ((-1 : ℂ)^2 * chernPoly 4 A) -
      ((-1 : ℂ)^1 * chernPoly 2 A)^2

end IndexGeometry.GEO12.D01_09
