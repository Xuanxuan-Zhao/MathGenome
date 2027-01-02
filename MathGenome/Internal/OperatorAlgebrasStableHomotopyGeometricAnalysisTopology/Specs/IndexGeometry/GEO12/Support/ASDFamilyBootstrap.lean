import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDObstruction
noncomputable section
open scoped Manifold ContDiff Matrix Topology
namespace IndexGeometry.GEO12.ASD.Obstruction
open Geometry Gauge
set_option maxHeartbeats 1000000

namespace Spec

/-- The smooth section spaces and the four maps are characterized by Operators. -/
def familyBootstrap : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (A : Loc M r 1), AntiSelfDual B g o dim A →
    ∀ (U : Submodule ℝ (Loc M r 0)) (V : Submodule ℝ (Loc M r 1))
      (W : Submodule ℝ (Loc M r 2)) (D : U →ₗ[ℝ] V) (T : V →ₗ[ℝ] W)
      (S : V →ₗ[ℝ] U) (Q : W →ₗ[ℝ] V), Operators B g o dim A D T S Q →
    ∀ (P : ChartPartition M), (∀ q : ℝ, 2 < q → Regular g A P q (G := G) D Q) →
    ∀ (p : ℝ), 2 < p → p < 4 →
    ∀ (X : Completion g P G V (wOne g A P p G)) (Y : Completion g P G W (lp g P p G))
    (F : Completion g P G U (lp g P p G))
    (s : X.space.E →L[ℝ] F.space.E) (t : X.space.E →L[ℝ] Y.space.E)
    (N : X.space.E →L[ℝ] X.space.E →L[ℝ] Y.space.E),
    (∀ b, s (X.inc b) = F.inc (S b) ∧ t (X.inc b) = Y.inc (T b)) →
    (∀ b, ∃ z, N (X.inc b) (X.inc b) = Y.inc z ∧
      ∀ i x, x ∈ B.patch i → ∃ f m, Split g o dim x f (z.val i x) m ∧
        ∀ v, f v = wedge (b.val i) (b.val i) x v) →
    let H := LinearMap.ker T ⊓ LinearMap.ker S
    let K := LinearMap.ker Q
    let J := H.map X.inc
    let I := K.map Y.inc
    ∀ (O : Set J) (b : J → X.space.E) (k : J → I), IsOpen O →
      ContDiffOn ℝ ∞ b O → ContDiffOn ℝ ∞ k O →
      (∀ h ∈ O, s (b h) = 0 ∧ t (b h) + N (b h) (b h) = (k h).val) →
      ∃ a : J → V, (∀ h ∈ O, X.inc (a h) = b h) ∧
        ∀ i (c : M) (j : Fin M.dim) (l m : Fin r),
          let e := extChartAt M.model c
          ContDiffOn ℝ ∞ (fun y : J × Model M =>
            part ((a y.1).val i) (e.symm y.2) (chartFrame c (e.symm y.2) j) l m)
            (O ×ˢ (e.target ∩ e.symm ⁻¹' B.patch i))

end Spec
end IndexGeometry.GEO12.ASD.Obstruction
