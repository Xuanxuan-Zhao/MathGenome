import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SheetExtraction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD01_08

noncomputable section
namespace IndexGeometry.GEO12.D03_06
open GraphPeak SheetExtraction P202Specs.EulerPoincare

/-- For closed oriented surfaces use the Euler characteristic definition
of total genus, summing χᵢ = 2 - 2gᵢ over the connected components. -/
def totalGenus (S : Manifold) : ℝ :=
  (Nat.card (ConnectedComponents S) : ℝ) - (homologicalEuler ℚ S : ℝ) / 2

def compactness : Prop :=
  ∀ (N : Manifold), N.dim = 3 → Closed N → ∀ (h : RiemannianMetric N)
    (s : ℕ → Sheet h), (∀ n, Nonempty (Orientation (s n).S)) →
    BoundedArea s → (∃ G : ℝ, ∀ n, totalGenus (s n).S ≤ G) →
    ∃ (F : Set N) (σ : ℕ → ℕ), F.Finite ∧ StrictMono σ ∧
      ∀ x ∈ Fᶜ, LocalSheets (s ∘ σ) Fᶜ x

end IndexGeometry.GEO12.D03_06
