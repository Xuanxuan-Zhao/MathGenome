import Mathlib.Basic.ENNReal.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Defs

open Filter Topology

namespace Specs.FourVolumeAnalysis.AN17

universe u

def SeqLowerSemicontinuousType : Type (u + 1) :=
  ∀ {X : Type u} [MetricSpace X], (X → ENNReal) → Prop

def IsRelaxationType : Type (u + 1) :=
  ∀ {X : Type u} [MetricSpace X], (X → ENNReal) → (X → ENNReal) → Prop

variable {X : Type u} [MetricSpace X]

/-- The liminf inequality at every limit of a sequence in the metric space. -/
def SeqLowerSemicontinuous (G : X → ENNReal) : Prop :=
  ∀ (x : X) (s : ℕ → X), Tendsto s atTop (𝓝 x) →
    G x ≤ liminf (fun j => G (s j)) atTop

/-- Definition 5.1. The second energy is the greatest sequentially lsc minorant of the first. -/
def IsRelaxation (F H : X → ENNReal) : Prop :=
  SeqLowerSemicontinuous H ∧ (∀ x, H x ≤ F x) ∧
    ∀ G : X → ENNReal, SeqLowerSemicontinuous G → (∀ x, G x ≤ F x) → ∀ x, G x ≤ H x

end Specs.FourVolumeAnalysis.AN17
