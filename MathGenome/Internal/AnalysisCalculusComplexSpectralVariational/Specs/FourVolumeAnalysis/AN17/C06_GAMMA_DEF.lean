import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.LiminfLimsup

open Filter
open scoped Topology ENNReal

namespace Specs.FourVolumeAnalysis.AN17
universe u

def RecoveryType := ∀ {X : Type u} [MetricSpace X],
    (ℕ → X → ℝ≥0∞) → (X → ℝ≥0∞) → X → (ℕ → X) → Prop

def GammaType := ∀ {X : Type u} [MetricSpace X],
    (ℕ → X → ℝ≥0∞) → (X → ℝ≥0∞) → Prop

def IsRecovery {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞)
    (G : X → ℝ≥0∞) (x : X) (s : ℕ → X) : Prop :=
  Tendsto s atTop (𝓝 x) ∧ limsup (fun j => F j (s j)) atTop ≤ G x

def GammaConverges {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞)
    (G : X → ℝ≥0∞) : Prop :=
  ∀ x : X, (∀ s : ℕ → X, Tendsto s atTop (𝓝 x) →
    G x ≤ liminf (fun j => F j (s j)) atTop) ∧ ∃ s, IsRecovery F G x s

def recoveryEnergyTendsto : Prop :=
  ∀ {X : Type u} [MetricSpace X] {F : ℕ → X → ℝ≥0∞} {G : X → ℝ≥0∞}
    {x : X} {s : ℕ → X}, GammaConverges F G → IsRecovery F G x s →
      Tendsto (fun j => F j (s j)) atTop (𝓝 (G x))

def shiftInequalities : Prop :=
  ∀ (b : ℝ) (a : EReal) (v : ℕ → EReal), ↑b ≤ a → (∀ j, ↑b ≤ v j) →
    ((a ≤ liminf v atTop) ↔
      (a - ↑b).toENNReal ≤ liminf (fun j => (v j - ↑b).toENNReal) atTop) ∧
    ((limsup v atTop ≤ a) ↔
      limsup (fun j => (v j - ↑b).toENNReal) atTop ≤ (a - ↑b).toENNReal)

end Specs.FourVolumeAnalysis.AN17
