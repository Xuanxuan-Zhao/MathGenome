import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDObstruction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDSemilinearInterior

noncomputable section
open scoped Manifold ContDiff
open P201Specs P201Specs.Elliptic.LocalW2p
namespace IndexGeometry.GEO12.ASD.Obstruction.Bootstrap.Interior
open Geometry Gauge
set_option maxHeartbeats 1500000

/-- Unpack the section spaces, operators and localization patch so that this
statement is independent of the implementation modules. -/
def Spec.coordinateResidual : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (A : Loc M r 1), AntiSelfDual B g o dim A →
    ∀ (U : Submodule ℝ (Loc M r 0)) (V : Submodule ℝ (Loc M r 1))
      (W : Submodule ℝ (Loc M r 2)) (D : U →ₗ[ℝ] V) (T : V →ₗ[ℝ] W)
      (S : V →ₗ[ℝ] U) (Q : W →ₗ[ℝ] V),
    Sections B U → Sections B V → PlusSections B g o dim W →
    (∀ u a x, x ∈ B.patch a → ∀ v, (D u).val a x v = dA (A a) (u.val a) x v) →
    (∀ b a x, x ∈ B.patch a → ∃ z m, Split g o dim x z ((T b).val a x) m ∧
      ∀ v, z v = dA (A a) (b.val a) x v) →
    (∀ P : ChartPartition M, (∀ u b, pair g G P (D u).val b.val = pair g G P u.val (S b).val) ∧
      ∀ b z, pair g G P (T b).val z.val = pair g G P b.val (Q z).val) →
    ∀ (P : ChartPartition M) (a : M) (H : Set M), IsOpen H → H ⊆ B.patch a →
    ∀ e : (∀ x : M, Frame M x), FrameOn M H e → (∀ x ∈ H, orthonormal g x (e x)) →
    ∀ (J : Space 4 ≃L[ℝ] (Fin M.dim → ℝ)) (R : ℝ), 0 < R →
    let c := extChartAt M.model a
    let y := J.symm (c a)
    Metric.closedBall y R ⊆ J ⁻¹' (interior c.target ∩ c.symm ⁻¹' H) →
    ∀ Ω : Domain 4, (Ω : Set (Space 4)) = Metric.ball y R →
    ∀ Z : V → W, (∀ b i x, x ∈ B.patch i → ∃ f m, Split g o dim x f ((Z b).val i x) m ∧
      ∀ v, f v = wedge (b.val i) (b.val i) x v) →
    let E := Fin M.dim × Fin r × Fin r
    let C := fun (b : V) (z : Space 4) (j : E) =>
      let x := c.symm (J z)
      part (b.val a) x (e x j.1) j.2.1 j.2.2
    ∃ (s : ℕ) (enc : (E → ℂ) →L[ℝ] (Fin s → ℝ)) (dec : (Fin s → ℝ) →L[ℝ] (E → ℂ))
      (L : InteriorLp.System Ω s) (F : QuadraticSource Ω s),
      (∀ N : Domain 4, RelativelyCompactIn N Ω → ∃ lam, 0 < lam ∧ L.EllipticOn N lam) ∧
      (∀ b z, z ∈ Ω → dec (enc (C b z)) = C b z) ∧
      ∀ k (φ : P201Specs.Test ℝ Ω), ∃ v : V, ∀ b : V,
        residual L F (fun l z => enc (C b z) l) k φ =
          pair g G P b.val (D (S v) + (2 : ℝ) • Q (T v)).val +
            2 * pair g G P (Z b).val (T v).val

end IndexGeometry.GEO12.ASD.Obstruction.Bootstrap.Interior
