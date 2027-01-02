import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeMetricCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.InteriorLp
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EllipticHolder

noncomputable section
open MeasureTheory Set P201Specs P201Specs.Elliptic
open scoped ContDiff
namespace IndexGeometry.GEO12.YamabeChartEquation
open Sobolev EllipticHolder YamabeRegular YamabeMetricCalculus
local instance (M : Manifold) : MeasurableSpace M := borel M
variable {n : ℕ} {Ω : Domain n}

def laplaceSystem (a : Principal n) (b : Space n → Space n)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun y => a y i j) Ω)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun y => b y i) Ω) : InteriorLp.System Ω 1 where
  a i j := ⟨_,ha i j⟩
  b _ _ i := ⟨_, (hb i).neg⟩
  c _ _ := ⟨fun _ => 0,contDiffOn_const⟩

/-- The derivative part expanded because System.derivativePart lives in the implementation. -/
def chartEquationType : Prop :=
  ∀ (M : Manifold), Closed M → ConnectedSpace M → 3 ≤ M.dim →
  ∀ (g : RiemannianMetric M) (d : PositiveDensity M), d.value = Geometry.volumeDensity g →
  ∀ (ν : DensityMeasure d), IsFiniteMeasure ν.μ → ∀ (Y : ℝ) (u : M → ℝ),
    (∀ᵐ x ∂ν.μ, 0 ≤ u x) → ¬ (u =ᵐ[ν.μ] 0) → WeakSolution g ν Y u →
    ∀ x : M, ∃ (Ω : Domain M.dim) (a : Principal M.dim) (b : Space M.dim → Space M.dim)
      (ha : ∀ i j, ContDiffOn ℝ ∞ (fun y => a y i j) Ω)
      (hb : ∀ i, ContDiffOn ℝ ∞ (fun y => b y i) Ω),
      WithLp.toLp 2 (chart x x) ∈ Ω ∧ (∀ y ∈ Ω, y.ofLp ∈ (chart x).target) ∧
      EllipticCoefficients Ω a b 0 ∧ ContDiffOn ℝ ∞ (Geometry.scalar g ∘ ψ x) Ω ∧
      let L := laplaceSystem a b ha hb;
      let T := regularDistribution Ω (u ∘ ψ x);
      -(∑ i, ∑ j, distributionMultiply (L.a i j) (distributionDerivative {i,j} T)) +
        (∑ l : Fin 1, ∑ i, distributionMultiply (L.b 0 l i) (distributionDerivative {i} T)) =
        regularDistribution Ω (fun y => (Y * u (ψ x y) ^ exponent M.dim -
          Geometry.scalar g (ψ x y) * u (ψ x y)) / coefficient M.dim)
end IndexGeometry.GEO12.YamabeChartEquation
