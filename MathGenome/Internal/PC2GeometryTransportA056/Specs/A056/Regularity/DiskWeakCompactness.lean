import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.DiskSobolevData
import Mathlib.MeasureTheory.Integral.Average

open MeasureTheory Filter Topology
namespace A056.DiskWeakCompactnessSpec

def conclusion {m q : ℕ} (D : Disk m) (u : ℕ → D.Pair q) : Prop :=
  ∃ (v : D.Pair q) (σ : ℕ → ℕ), v ∈ D.W12 q ∧ StrictMono σ ∧
    Tendsto (fun n => (u (σ n)).fst) atTop (𝓝 v.fst) ∧
    (∀ f : Lp (Disk.Jacobian m q) 2 D.measure →L[ℝ] ℝ,
      Tendsto (fun n => f (u (σ n)).snd) atTop (𝓝 (f v.snd))) ∧
    ‖v.snd‖ ^ 2 ≤ liminf (fun n => ‖(u n).snd‖ ^ 2) atTop

def bounded : Prop :=
  ∀ {m q : ℕ} (D : Disk m) (u : ℕ → D.Pair q) (R : ℝ),
    (∀ n, u n ∈ D.W12 q) → (∀ n, ‖u n‖ ≤ R) → conclusion D u

def meanZero : Prop :=
  ∀ {m q : ℕ} (D : Disk m) (u : ℕ → D.Pair q) (C : ℝ),
    (∀ n, u n ∈ D.W12 q) → (∀ n, (⨍ x, (u n).fst x ∂D.measure) = 0) →
    (∀ n, ‖(u n).snd‖ ^ 2 ≤ C) → conclusion D u

end A056.DiskWeakCompactnessSpec
