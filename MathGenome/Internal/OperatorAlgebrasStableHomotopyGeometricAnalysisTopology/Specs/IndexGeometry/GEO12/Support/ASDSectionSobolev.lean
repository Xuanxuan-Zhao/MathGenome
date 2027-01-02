import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDObstruction

noncomputable section
namespace IndexGeometry.GEO12.ASD.Obstruction.Spec
open Geometry Gauge

-- Sections fixes the entire carrier of ASD.forms B 1 by extensionality.
def sectionRellich : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (A : Loc M r 1), AntiSelfDual B g o dim A →
    ∀ (P : ChartPartition M) (p : ℝ), 2 < p →
    ∀ (V : Submodule ℝ (Loc M r 1)), Sections B V →
    ∀ (E : Completion g P G V (lp g P p G)), ∃ K : Set E.space.E,
      IsCompact K ∧ ∀ b : V, wOne g A P p G b.val ≤ 1 → E.inc b ∈ K

def sectionEmbedding : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (A : Loc M r 1), AntiSelfDual B g o dim A →
    ∀ (P : ChartPartition M) (p : ℝ), 2 < p → p < 4 →
    ∀ (V : Submodule ℝ (Loc M r 1)), Sections B V →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : V, lp g P (2*p) G b.val ≤ C * wOne g A P p G b.val

end IndexGeometry.GEO12.ASD.Obstruction.Spec
