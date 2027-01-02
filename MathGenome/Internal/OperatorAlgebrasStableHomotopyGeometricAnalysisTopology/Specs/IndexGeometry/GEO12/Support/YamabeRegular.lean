import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Sobolev

noncomputable section
open MeasureTheory Set
namespace IndexGeometry.GEO12.YamabeRegular
local instance (M : Manifold) : MeasurableSpace M := borel M
variable {M : Manifold} (g : RiemannianMetric M) {d : PositiveDensity M}
  (ν : Sobolev.DensityMeasure d)

def coefficient (n : ℕ) : ℝ := 4 * (n - 1 : ℝ) / (n - 2 : ℝ)
def exponent (n : ℕ) : ℝ := (n + 2 : ℝ) / (n - 2 : ℝ)

/-- Scalar H¹ in the graph closure of the smooth gradient on a closed manifold.
The tangent coordinates at x use the chart centred at x, so measurability
is imposed on the invariant lengths, not on those moving coordinates. -/
def HasH1Gradient (u : M → ℝ) (G : Geometry.TangentField M) : Prop :=
  MemLp u 2 ν.μ ∧ MemLp (fun x => Real.sqrt (g.g x (G x) (G x))) 2 ν.μ ∧
  ∀ ε : ℝ, 0 < ε → ∃ v : M → ℝ, ScalarOn M univ v ∧
    eLpNorm (u - v) 2 ν.μ < ENNReal.ofReal ε ∧
    AEStronglyMeasurable (fun x => let Z := G x - Geometry.gradient g v x
                                  Real.sqrt (g.g x Z Z)) ν.μ ∧
    eLpNorm (fun x => let Z := G x - Geometry.gradient g v x
                      Real.sqrt (g.g x Z Z)) 2 ν.μ < ENNReal.ofReal ε

def WeakSolution (Y : ℝ) (u : M → ℝ) : Prop :=
  ∃ G, HasH1Gradient g ν u G ∧ ∀ φ : M → ℝ, ScalarOn M univ φ →
    (∫ x, coefficient M.dim * g.g x (G x) (Geometry.gradient g φ x) +
      Geometry.scalar g x * u x * φ x ∂ν.μ) =
    ∫ x, Y * u x ^ exponent M.dim * φ x ∂ν.μ

def regularityType : Prop :=
  ∀ (M : Manifold), Closed M → ConnectedSpace M → 3 ≤ M.dim →
  ∀ (g : RiemannianMetric M) (d : PositiveDensity M), d.value = Geometry.volumeDensity g →
  ∀ (ν : Sobolev.DensityMeasure d) (Y : ℝ) (u : M → ℝ),
    (∀ᵐ x ∂ν.μ, 0 ≤ u x) → ¬ (u =ᵐ[ν.μ] 0) → WeakSolution g ν Y u →
    ∃ v : M → ℝ, u =ᵐ[ν.μ] v ∧ ScalarOn M univ v ∧ ∀ x, 0 < v x
end IndexGeometry.GEO12.YamabeRegular
