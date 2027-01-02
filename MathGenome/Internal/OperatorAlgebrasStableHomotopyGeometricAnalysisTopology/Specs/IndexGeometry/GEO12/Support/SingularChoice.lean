import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciFlow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Pointed

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open Filter Set
namespace IndexGeometry.GEO12.SingularChoice
open Geometry RicciFlow Pointed

variable {M N : Manifold}

def Scaled (g h : RiemannianMetric M) (a : ℝ) : Prop :=
  ∀ x v w, h.g x v w = a * g.g x v w

/-- Coordinates z = chart(o) + d y, with Euclidean inner product h(o)
in the preferred basis. The metric is enlarged by d⁻², cancelling the
two Jacobian factors. The m-th coefficient derivative in y is thus
d^m times the derivative in z. -/
def ChartEstimate (o : N) (h : RiemannianMetric N) (p : M)
    (F : N → M) (U : Set N) (G : RiemannianMetric M) (d ε : ℝ) : Prop :=
  let e := extChartAt N.model o
  IsOpen U ∧ IsOpen (F '' U) ∧ o ∈ U ∧ F o = p ∧ N.dim = M.dim ∧
  ContMDiffOn N.model M.model ∞ F U ∧
  (∀ x ∈ U, Function.Injective (mfderiv N.model M.model F x)) ∧
  Topology.IsEmbedding (fun x : U => F x.val) ∧
  ∀ y : Model N, h.g o ((basis o).equivFun.symm y) ((basis o).equivFun.symm y) ≤ 1 →
    let z := e o + d • y
    z ∈ interior e.target ∧ e.symm z ∈ U ∧
    ∀ i j, let f := pulledCoefficient F G o i j
           ContDiffWithinAt ℝ ∞ f e.target z ∧
           |f z - coefficient h o i j (e o)| < ε ∧
           ∀ m : ℕ, 1 ≤ m → m ≤ 2 →
             d^m * ‖iteratedFDerivWithin ℝ m f e.target z‖ < ε

def Sample (p : M) (q : ℕ → M) (t : ℕ → ℝ) (T c a H ε : ℝ)
    (G : ℝ → RiemannianMetric M) (i : ℕ) : Prop :=
  let b := H - a * (T - t i)
  let Q := rmNorm (G b) (q i)
  distance (G 0) p (q i) < ENNReal.ofReal ε ∧ H / 2 < b ∧ b < H ∧
  c ≤ Q * (H - b) ∧ Q⁻¹ ≤ H^2

/-- The choice works for any prescribed positive decreasing null sequence.
All sufficiently late singular samples work after the scale has been fixed.
Only slice convergence is used. -/
def Statement : Prop :=
  ∀ (M N : Manifold) (g : ℝ → RiemannianMetric M) (T C c : ℝ)
    (p : M) (q : ℕ → M) (t : ℕ → ℝ),
    Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
    0 < c → Tendsto q atTop (𝓝 p) → Tendsto t atTop (𝓝 T) →
    (∀ i, t i ∈ Ico 0 T ∧ c / (T - t i) ≤ rmNorm (g (t i)) (q i)) →
    ∀ (o : N) (h : ℝ → RiemannianMetric N),
    N.model.IsInteriorPoint o → IsFlow h (Iio 0) →
    (∀ s < 0, ∀ x u v w z, rm (h s) x u v w z = 0) →
    ∀ (L : ℕ → ℝ) (A : ℕ → ℝ → RiemannianMetric M),
    Tendsto L atTop atTop → (∀ n, 0 < L n) →
    (∀ n s, s ∈ Ico (-(L n) * T) 0 → Scaled (g (T + s / L n)) (A n s) (L n)) →
    (∀ s < 0, pointedConvergence (A := fun _ => M) (fun _ => p) (fun n => A n s) o (h s)) →
    ∀ H : ℕ → ℝ, (∀ k, 0 < H k) → StrictAnti H → Tendsto H atTop (𝓝 0) →
    ∀ k : ℕ, ∃ (n : ℕ) (d : ℝ) (F : N → M) (U : Set N) (G : ℝ → RiemannianMetric M),
      let a := L n / d^2
      n ≥ k ∧ 0 < d ∧ d ≤ 1 ∧ H k < a * T ∧
      ChartEstimate o (h (-1)) p F U (A n (-(H k) * d^2)) d (H k) ∧
      Scaled (A n (-(H k) * d^2)) (G 0) (d^2)⁻¹ ∧
      (∀ r ∈ Ico 0 (H k), Scaled (g (T + (r - H k) / a)) (G r) a) ∧
      IsFlow G (Ico 0 (H k)) ∧ TypeIBound G (H k) C ∧
      ∀ᶠ i in atTop, Sample p q t T c a (H k) (H k) G i

end IndexGeometry.GEO12.SingularChoice
