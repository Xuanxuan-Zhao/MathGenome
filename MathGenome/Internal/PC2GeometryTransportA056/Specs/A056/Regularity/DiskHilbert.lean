import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.DiskSobolevData

open MeasureTheory Filter Topology
namespace A056.DiskHilbertSpec

def closedGraph : Prop :=
  ∀ {m : ℕ} (D : Disk m) (q : ℕ) (S : Set (D.Pair q)),
    S = D.W12 q ∨ S = D.W012 q →
    ∃ V : Submodule ℝ (D.Pair q), ↑V = S ∧ IsClosed S

def compactness : Prop :=
  ∀ {m q : ℕ} (D : Disk m) (S : Set (D.Pair q)),
    S = D.W12 q ∨ S = D.W012 q →
    ∀ (u : ℕ → D.Pair q) (R : ℝ), (∀ n, u n ∈ S) → (∀ n, ‖u n‖ ≤ R) →
    ∃ (v : D.Pair q) (σ : ℕ → ℕ), v ∈ S ∧ ‖v‖ ≤ R ∧ StrictMono σ ∧
      (∀ f : Lp (E q) 2 D.measure →L[ℝ] ℝ,
        Tendsto (fun n => f (u (σ n)).fst) atTop (𝓝 (f v.fst))) ∧
      (∀ f : Lp (Disk.Jacobian m q) 2 D.measure →L[ℝ] ℝ,
        Tendsto (fun n => f (u (σ n)).snd) atTop (𝓝 (f v.snd))) ∧
      ‖v.snd‖ ^ 2 ≤ liminf (fun n => ‖(u (σ n)).snd‖ ^ 2) atTop

def energy_lsc : Prop :=
  ∀ {m q : ℕ} (D : Disk m) (u : ℕ → D.Pair q) (v : D.Pair q),
    (∀ f : Lp (Disk.Jacobian m q) 2 D.measure →L[ℝ] ℝ,
      Tendsto (fun n => f (u n).snd) atTop (𝓝 (f v.snd))) →
    ∀ a : ℝ, a < ‖v.snd‖ ^ 2 → ∀ᶠ n in atTop, a < ‖(u n).snd‖ ^ 2

end A056.DiskHilbertSpec
