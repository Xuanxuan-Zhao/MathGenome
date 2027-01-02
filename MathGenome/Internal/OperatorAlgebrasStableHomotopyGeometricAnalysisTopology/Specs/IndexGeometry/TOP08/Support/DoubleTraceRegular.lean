import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DoubleTrace

noncomputable section
namespace IndexGeometry.TOP08.DoubleTraceRegularSpec
open DoubleTraceSpec IntersectionSpec Set Filter
open scoped Manifold Topology ContDiff Classical
variable (d : Data) (p : d.X × d.X)

abbrev coords (q : d.X × d.X) :=
  (extChartAt d.X.model p.1 q.1, extChartAt d.X.model p.2 q.2)

def domain : Set ℝ := if pair p ∈ terminals d then Ici 0 else univ

/-- An ordered parametrisation, smooth and regular in ambient chart
coordinates even at an endpoint, with a continuous local inverse. -/
def Ordered : Prop :=
  ∃ (a : ℝ → d.X × d.X) (γ : ℝ → E d.X.dim × E d.X.dim) (r : d.X × d.X → ℝ),
    a 0 = p ∧ ContinuousAt r p ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ γ t ∧ deriv γ t ≠ 0) ∧
    (∀ᶠ t in 𝓝[domain d p] (0 : ℝ), ContinuousWithinAt a (domain d p) t ∧
      coords d p (a t) = γ t ∧ a t ∈ doubles d ∧ r (a t) = t) ∧
    ∀ᶠ q in 𝓝 p, q ∈ doubles d → r q ∈ domain d p ∧ a (r q) = q

def ordered : Prop := ∀ d : Data, Generic d → ∀ p ∈ doubles d, Ordered d p
def regular : Prop := ∀ d : Data, Generic d → ∀ p ∈ doubles d, Chart d (pair p)
end IndexGeometry.TOP08.DoubleTraceRegularSpec
