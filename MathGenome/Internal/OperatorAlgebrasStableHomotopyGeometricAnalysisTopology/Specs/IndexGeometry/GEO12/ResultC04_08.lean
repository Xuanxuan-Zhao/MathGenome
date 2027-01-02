import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MapHeatBounds

noncomputable section
open scoped Manifold ContDiff
open Set Filter
namespace IndexGeometry.GEO12.C0408
open Geometry MapEnergy Extrinsic

/-- Local uniform convergence of every spatial derivative in an embedding.
The chart neighborhoods may be chosen separately at each source point. -/
def SmoothLimit {M N : Manifold} (u : ℕ → M → N) (v : M → N) : Prop :=
  ∃ (n : ℕ) (e : N → Ambient n), ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e ∧
    Topology.IsEmbedding e ∧ (∀ y, Function.Injective (mfderiv N.model 𝓘(ℝ, Ambient n) e y)) ∧
    ∀ x : M, ∃ (a : M) (B : Set (Model M)), x ∈ (extChartAt M.model a).source ∧
      B ∈ nhds (extChartAt M.model a x) ∧ B ⊆ (extChartAt M.model a).target ∧
      ∀ k : ℕ, TendstoUniformlyOn
        (fun j => iteratedFDeriv ℝ k (e ∘ u j ∘ (extChartAt M.model a).symm))
        (iteratedFDeriv ℝ k (e ∘ v ∘ (extChartAt M.model a).symm)) atTop B

def statement : Prop :=
  ∀ (M N : Manifold), Closed M → Closed N →
  ∀ (g : RiemannianMetric M) (h : RiemannianMetric N),
    (∀ y v w, rm h y v w w v ≤ 0) →
  ∀ u : M → N, Smooth M N u →
    ∃ F : ℝ → M → N, F 0 = u ∧ heatFlow g h (Ici 0) F ∧
      (∀ G : ℝ → M → N, G 0 = u → heatFlow g h (Ici 0) G → EqOn F G (Ici 0)) ∧
      ∃ (t : ℕ → ℝ) (v : M → N), (∀ j, 0 ≤ t j) ∧ Tendsto t atTop atTop ∧
        SmoothLimit (F ∘ t) v ∧ harmonic g h v ∧
        ∃ H : ℝ × M → N, ContinuousOn H (Icc 0 1 ×ˢ univ) ∧
          (∀ x, H (0,x) = u x) ∧ ∀ x, H (1,x) = v x
end IndexGeometry.GEO12.C0408
