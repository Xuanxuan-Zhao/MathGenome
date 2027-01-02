import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FixedFiberCap

open IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.FiberBaseSlopeSpec
open NormalSpec NormalMapSpec FixedCollapseSpec

def baseSlopeType : Prop :=
  ∀ {X : TopCat.{0}} {A : Oriented X} {n : ℕ} (R : Representative n A), bd R.M = ∅ →
    ∀ (x : R.M) (b : IndexGeometry.GEO12.Frame R.M x)
      (P : V R.b.ambient →ₗ[ℝ] V n) (ρ : ℝ)
      (y : unitInterval × Convexity.StdSimplex ℝ (Fin (n+1)) → R.M),
    0 < ρ →
    (∀ j, P (derivative R.M R.b.emb x (b j)) = Pi.single (Fin.cast R.dim j) 1) →
    Continuous y → (∀ u, y (0,u) = x) →
    (∀ (t : unitInterval) u j, P (R.b.emb (y (t,u)) - R.b.emb x) j =
      ρ * (t.val * center n u j)) →
    ∃ D : unitInterval × Convexity.StdSimplex ℝ (Fin (n+1)) → V R.b.ambient,
      Continuous D ∧
      (∀ (t : unitInterval) u, R.b.emb (y (t,u)) = t.val • D (t,u) + R.b.emb x) ∧
      ∀ u, D (0,u) = ρ • derivative R.M R.b.emb x
        (b.equivFun.symm (fun j => center n u (Fin.cast R.dim j)))

end IndexGeometry.TOP08.FiberBaseSlopeSpec
