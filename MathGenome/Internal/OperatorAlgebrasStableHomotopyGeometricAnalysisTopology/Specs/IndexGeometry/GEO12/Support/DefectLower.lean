import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SingularChoice
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_A05

noncomputable section
open Set Filter Topology MeasureTheory
namespace IndexGeometry.GEO12.DefectLower
open Geometry RicciFlow SingularChoice Pointed
local instance (M : Manifold) : MeasurableSpace M := borel M

def mass {M : Manifold} {G : ℝ → RiemannianMetric M}
    (V : ∀ t, Volume (G t)) (u : ℝ → M → ℝ) (x : M) (b Q : ℝ) :=
  let a := b - 1 / (2 * Q)
  ∫ y in {y | distance (G a) x y < ENNReal.ofReal (Real.sqrt Q)⁻¹},
    -defect (G a) (b-a) (potential (b-a) (u a)) y ∂(V a).measure.μ

/-- The sample inequalities are all that is needed from point selection.
A is the first metric dilation. No distance assumption at time b is needed. -/
def Statement : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T C c : ℝ),
    Closed M → ConnectedSpace M → 0 < T → IsFlow g (Ico 0 T) →
    TypeIBound g T C → 0 < c →
    (∃ L δ : ℝ, 0 < δ ∧ ∀ t ∈ Ico (T/2) T, ∀ (W : Volume (g t)),
      ∀ r ∈ Ioo 0 δ, L ≤ mu (g t) W (r^2)) →
    ∀ (G : ℕ → ℝ → RiemannianMetric M) (A H b : ℕ → ℝ) (x : ℕ → M),
    let Q := fun i => rmNorm (G i (b i)) (x i)
    Tendsto A atTop atTop → Tendsto H atTop (𝓝 0) →
    (∀ i, 0 < A i ∧ 0 < H i ∧ H i < A i * T ∧
      (∀ r ∈ Ico 0 (H i), Scaled (g (T + (r - H i) / A i)) (G i r) (A i)) ∧
      IsFlow (G i) (Ico 0 (H i)) ∧ TypeIBound (G i) (H i) C ∧
      H i / 2 < b i ∧ b i < H i ∧ c ≤ Q i * (H i - b i) ∧ (Q i)⁻¹ ≤ H i ^ 2) →
    ∀ (V : ∀ i t, Volume (G i t)) (u : ℕ → ℝ → M → ℝ),
    (∀ i, KernelCompact.Kernel (V i) 0 (b i) (x i) (u i)) →
    ∃ (φ : ℕ → ℕ) (F : ℕ → ℝ → RiemannianMetric M)
      (N : Manifold) (q : N) (h : ℝ → RiemannianMetric N)
      (D : Comparison (A := fun _ => M) q (fun j => x (φ j)))
      (W : ∀ t, Volume (h t)) (k : ℝ → N → ℝ) (β : ℝ),
      StrictMono φ ∧
      (∀ j, ∀ s ∈ Icc (-2 : ℝ) 0,
        Scaled (G (φ j) (b (φ j) + s / Q (φ j))) (F j s) (Q (φ j)) ∧
        ∀ y, rmNorm (F j s) y ≤ C / c) ∧
      ConnectedSpace N ∧ N.model.boundary N = ∅ ∧ IsFlow h (Icc (-1) 0) ∧
      (∀ t ∈ Icc (-1 : ℝ) 0, completeMetric (h t) ∧ ∀ y, rmNorm (h t) y ≤ C / c) ∧
      rmNorm (h 0) q = 1 ∧
      flowAlong D (fun _ => Icc (-1) 0) F (Icc (-1) 0) h ∧
      PointedKernel.MinimalKernel W (-1) 0 q k ∧
      (∀ y : N, let e := extChartAt N.model y
        smoothLimitOn (e.target ×ˢ Ico (-1 : ℝ) 0)
          (fun j z => let i := φ j
                      u i (b i + z.2 / Q i) (D.map j (e.symm z.1)) / (Real.sqrt (Q i))^M.dim)
          (fun z => k z.2 (e.symm z.1))) ∧
      0 < β ∧ ∀ j, β ≤ mass (V (φ j)) (u (φ j)) (x (φ j)) (b (φ j)) (Q (φ j))

end IndexGeometry.GEO12.DefectLower
