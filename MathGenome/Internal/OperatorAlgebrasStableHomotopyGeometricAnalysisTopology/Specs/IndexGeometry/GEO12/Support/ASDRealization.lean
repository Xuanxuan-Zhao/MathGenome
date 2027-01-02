import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDBundles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Operators
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Sobolev

namespace IndexGeometry.GEO12.ASD
open Geometry Gauge

def realizeCombinedSpec : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (A : M → Form M r 1), AntiSelfDual B g o dim A →
    ∀ (U : Submodule ℝ (Loc M r 0)) (V : Submodule ℝ (Loc M r 1))
      (W : Submodule ℝ (Loc M r 2)) (D : U →ₗ[ℝ] V) (T : V →ₗ[ℝ] W)
      (S : V →ₗ[ℝ] U) (Q : W →ₗ[ℝ] V),
      Sections B U → Sections B V → PlusSections B g o dim W →
      (∀ u a x, x ∈ B.patch a → ∀ v, (D u).val a x v = dA (A a) (u.val a) x v) →
      (∀ b a x, x ∈ B.patch a → ∃ z m, Split g o dim x z ((T b).val a x) m ∧
        ∀ v, z v = dA (A a) (b.val a) x v) →
      (∀ P : ChartPartition M, (∀ (u : U) (b : V), pair g G P (D u).val b.val = pair g G P u.val (S b).val) ∧
        ∀ (b : V) (z : W), pair g G P (T b).val z.val = pair g G P b.val (Q z).val) →
      (∀ u, T (D u) = 0) → Symbols B g o dim D T S →
      (∀ z a x, x ∈ B.patch a → ∀ w,
        part ((Q z).val a) x w = adjointTwo g (A a) (z.val a) x w) →
      ∃ (E F : SmoothBundle M ℂ) (h : E.Metric) (k : F.Metric)
        (ρ : PositiveDensity M) (_ν : Sobolev.DensityMeasure ρ)
        (J : DifferentialOperator E F 1) (K : DifferentialOperator F E 1)
        (e : Doubling V E.sections) (j : Doubling (U × W) F.sections),
        J.Elliptic ∧ FormalAdjoint ρ h k J K ∧
        (∀ a b, J.act (e.equiv (a,b)) = j.equiv ((S.prod T) a,(S.prod T) b)) ∧
        (∀ a b, K.act (j.equiv (a,b)) = e.equiv ((D.coprod Q) a,(D.coprod Q) b))

end IndexGeometry.GEO12.ASD
