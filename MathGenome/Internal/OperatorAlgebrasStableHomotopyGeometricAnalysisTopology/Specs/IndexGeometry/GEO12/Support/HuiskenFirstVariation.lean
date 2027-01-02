import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanFlow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Integration

noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.MeanFlow
namespace IndexGeometry.GEO12.HuiskenVariation
variable {M : Manifold} {m : ℕ}

def weightedIntegral (P : ChartPartition M) (f : M → Ambient m)
    (x₀ : Ambient m) (t₀ t : ℝ) (u : M → ℝ) :=
  Integration.chartSum P fun a x => u x * huiskenKernel x₀ t₀ t (f x) *
    Real.sqrt (inducedGram f x (chartFrame a x)).det

def metricRate (f V : M → Ambient m) (x : M) (b : Frame M x) :=
  Matrix.of fun i j => ⟪differential f x (b i), differential V x (b j)⟫_ℝ +
    ⟪differential V x (b i), differential f x (b j)⟫_ℝ

def areaRate (f V : M → Ambient m) (x : M) (b : Frame M x) :=
  (∑ i, ∑ j, (inducedGram f x b)⁻¹ i j * metricRate f V x b j i) / 2

def FirstVariation : Prop :=
  ∀ {M : Manifold} {m : ℕ} {f : M → Ambient m},
  Closed M → hypersurface f → ∀ V : M → Ambient m,
  ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ V → ∀ n : M → Ambient m,
  (∀ x, unitNormal f x (n x)) → ∀ (P : ChartPartition M) (x₀ : Ambient m) (t₀ t : ℝ),
  t < t₀ →
  let c := (2 * (t₀ - t))⁻¹
  let W := fun x => V x + c • (f x - x₀)
  weightedIntegral P f x₀ t₀ t
    (fun x => areaRate f V x (basis x) + (m : ℝ) * c - c * ⟪f x - x₀,W x⟫_ℝ) =
  -weightedIntegral P f x₀ t₀ t
    (fun x => (scalarMean f x (n x) + c * ⟪f x - x₀,n x⟫_ℝ) * ⟪W x,n x⟫_ℝ)

end IndexGeometry.GEO12.HuiskenVariation
