import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDObstruction

noncomputable section
namespace IndexGeometry.GEO12.ASD.Obstruction
open Geometry Gauge

def ResidualBound {M : Manifold} {r : ℕ} (G : StructureGroup r)
    (g : RiemannianMetric M) (A : Loc M r 1)
    {U : Submodule ℝ (Loc M r 0)} {V : Submodule ℝ (Loc M r 1)}
    {W : Submodule ℝ (Loc M r 2)}
    (D : U →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) (S : V →ₗ[ℝ] U) (Q : W →ₗ[ℝ] V) : Prop :=
  ∀ (P : ChartPartition M) (p : ℝ), 2 < p → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (b : V) (u : U) (z : W), D (u - S b) = 0 → Q (z - T b) = 0 →
      wOne g A P p G b.val ≤ C * (lp g P p G b.val + lp g P p G u.val + lp g P p G z.val)

def smoothResidualSpec : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (A : Loc M r 1), AntiSelfDual B g o dim A →
    ∃ (U : Submodule ℝ (Loc M r 0)) (V : Submodule ℝ (Loc M r 1))
      (W : Submodule ℝ (Loc M r 2)) (D : U →ₗ[ℝ] V) (T : V →ₗ[ℝ] W)
      (S : V →ₗ[ℝ] U) (Q : W →ₗ[ℝ] V),
      Operators B g o dim A D T S Q ∧ ResidualBound G g A D T S Q

end IndexGeometry.GEO12.ASD.Obstruction
