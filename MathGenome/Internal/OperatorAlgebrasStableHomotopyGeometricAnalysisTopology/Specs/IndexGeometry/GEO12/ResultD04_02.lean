import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciBounds

open Set
namespace IndexGeometry.GEO12.D04_02
open RicciFlow RicciBounds

def ExtendsPast {M : Manifold} (g : ℝ → RiemannianMetric M) (T : ℝ) : Prop :=
  ∃ S : ℝ, T < S ∧ ∃ k : ℝ → RiemannianMetric M, IsFlow k (Ico 0 S) ∧ EqOn k g (Ico 0 T)

def Spec.continuation : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (g : ℝ → RiemannianMetric M) (T : ℝ), 0 < T →
    IsFlow g (Ico 0 T) → (∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, rmNorm (g t) x ≤ B) →
    ExtendsPast g T

def Spec.lowerBound : Prop :=
  ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ {M : Manifold}, M.dim = n → Closed M →
    ∀ (g : ℝ → RiemannianMetric M) (T : ℝ), 0 < T → IsFlow g (Ico 0 T) →
    ¬ ExtendsPast g T → ∀ t ∈ Ico 0 T, 1 / (c * (T - t)) ≤ peak (g t)

end IndexGeometry.GEO12.D04_02
