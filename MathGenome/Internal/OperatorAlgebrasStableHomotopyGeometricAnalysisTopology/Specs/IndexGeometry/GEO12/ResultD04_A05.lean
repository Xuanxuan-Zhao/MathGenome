import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DefectSign
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PointedKernel

open Set IndexGeometry.GEO12 IndexGeometry.GEO12.RicciFlow IndexGeometry.GEO12.Pointed
namespace Specs.IndexGeometry.GEO12

def kernelDefectSign : Prop := TerminalEntropy.ForKernels fun {M g} _ a b _ u =>
  ∀ t ∈ Ico a b, let f := potential (b-t) (u t)
    density (b-t) f = u t ∧ ∀ x : M, defect (g t) (b-t) f x ≤ 0

/-- The same marked embeddings test both the metrics and the kernels.
The spacetime tests include the initial slice and omit the pole time. -/
def pointedKernelConvergence : Prop :=
  ∀ {M : Manifold} {A : ℕ → Manifold} {q : M} {p : ∀ n, A n}
    (C : Comparison q p) (a b : ℝ), a < b → M.model.boundary M = ∅ →
    ∀ (g : ℝ → RiemannianMetric M) (G : ∀ n, ℝ → RiemannianMetric (A n)),
    IsFlow g (Icc a b) → (∀ t ∈ Icc a b, completeMetric (g t)) →
    (∃ B : ℝ, ∀ t ∈ Icc a b, ∀ x, rmNorm (g t) x ≤ B) →
    (∀ n, Closed (A n) ∧ ConnectedSpace (A n) ∧ IsFlow (G n) (Icc a b)) →
    flowAlong C (fun _ => Icc a b) G (Icc a b) g →
    ∀ (V : ∀ t, Volume (g t)) (W : ∀ n t, Volume (G n t))
      (v : ∀ n, ℝ → A n → ℝ), (∀ n, KernelCompact.Kernel (W n) a b (p n) (v n)) →
    ∃ k, PointedKernel.MinimalKernel V a b q k ∧
      ∀ x : M, let e := extChartAt M.model x
        smoothLimitOn (e.target ×ˢ Ico a b)
          (fun n z => v n z.2 (C.map n (e.symm z.1))) (fun z => k z.2 (e.symm z.1))

end Specs.IndexGeometry.GEO12
