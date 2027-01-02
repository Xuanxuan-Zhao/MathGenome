import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDObstruction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDSemilinearInterior

noncomputable section
open scoped NNReal ENNReal Manifold ContDiff
open P201Specs P201Specs.Elliptic.LocalW2p
namespace IndexGeometry.GEO12.ASD.Obstruction.Bootstrap.Interior
open Geometry Gauge
set_option maxHeartbeats 1500000

/-- Unpack the section spaces, operators and localization patch so that this
statement is independent of the implementation modules. -/
def Spec.weakPatch : Prop :=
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
    ∀ (P : ChartPartition M) (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))], 4 < q →
    ∀ (R₁ : Completion g P G V (wOne g A P q G)) (a : M) (H : Set M), IsOpen H → H ⊆ B.patch a →
    ∀ e : (∀ x : M, Frame M x), FrameOn M H e → (∀ x ∈ H, orthonormal g x (e x)) →
    ∀ (J : Space 4 ≃L[ℝ] (Fin M.dim → ℝ)) (R : ℝ), 0 < R →
    let c := extChartAt M.model a
    let y := J.symm (c a)
    Metric.closedBall y R ⊆ J ⁻¹' (interior c.target ∩ c.symm ⁻¹' H) →
    ∀ Ω : Domain 4, (Ω : Set (Space 4)) = Metric.ball y R →
    ∀ Z : V → W, (∀ b i x, x ∈ B.patch i → ∃ f m, Split g o dim x f ((Z b).val i x) m ∧
      ∀ v, f v = wedge (b.val i) (b.val i) x v) →

    ∀ (n : V → R₁.space.E → ℝ), (∀ v, Continuous (n v)) →
    (∀ u v, n v (R₁.inc u) = pair g G P (Z u).val (T v).val) →
    ∀ (I : Type) [NormedAddCommGroup I] [NormedSpace ℝ I] [FiniteDimensional ℝ I]
      (O : Set I) (b : I → R₁.space.E), IsOpen O → ContDiffOn ℝ ∞ b O →
    (∀ h ∈ O, ∀ v, R₁.test (D (S v) + (2:ℝ) • Q (T v)) (b h) + 2 * n v (b h) = 0) →
    let E := Fin M.dim × Fin r × Fin r
    ∀ (L : E → R₁.space.E →L[ℝ] P102.U4.Sobolev ℂ Ω 1 q)
      (u : E → Space 4 → R₁.space.E →L[ℝ] ℂ),
      (∀ j v, ∀ z ∈ Ω, u j z (R₁.inc v) =
        part (v.val a) (c.symm (J z)) (e (c.symm (J z)) j.1) j.2.1 j.2.2) →
      (∀ j v, (P102.U4.sobolevUnderlying (L j v) : Space 4 → ℂ) =ᵐ[domainMeasure Ω]
        fun z => u j z v) →
      (∀ j, ContinuousOn (u j) Ω) →
      ∀ j, ContDiffOn ℝ ∞ (fun w : I × Space 4 => u j w.2 (b w.1)) (O ×ˢ (Ω : Set (Space 4)))

end IndexGeometry.GEO12.ASD.Obstruction.Bootstrap.Interior
