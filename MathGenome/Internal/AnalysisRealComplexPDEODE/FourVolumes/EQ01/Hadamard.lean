import Mathlib.Topology.MetricSpace.Basic

open Topology

namespace FourVolumes.EQ01

universe u v

/-- At fixed time T, X is the specified space of solutions on [0,T].
The solution relation must be exactly the graph of a continuous map. -/
def WellPosed {D : Type u} {X : Type v} [MetricSpace D] [MetricSpace X]
    (R : D → X → Prop) : Prop :=
  ∃ S : D → X, Continuous S ∧ ∀ d x, R d x ↔ x = S d

/-- One positive horizon works for all admissible data in a neighborhood.
The subtype carries the metric induced from D. -/
def LocallyWellPosedAt {D : Type u} {X : ℝ → Type v} [MetricSpace D]
    [∀ T, MetricSpace (X T)] (R : (T : ℝ) → D → X T → Prop) (d₀ : D) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∃ U ∈ 𝓝 d₀, WellPosed (fun (d : U) x => R T d.val x)

end FourVolumes.EQ01
