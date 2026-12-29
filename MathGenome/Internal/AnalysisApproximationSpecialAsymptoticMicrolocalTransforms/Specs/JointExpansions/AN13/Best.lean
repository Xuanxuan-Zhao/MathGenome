import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace Specs.JointExpansions.AN13

universe u

def IsBestType := ∀ {X : Type u} [NormedAddCommGroup X], X → Set X → X → Prop

def IsBest {X : Type u} [NormedAddCommGroup X] (f : X) (S : Set X) (v : X) : Prop :=
  v ∈ S ∧ ‖f - v‖ = Metric.infDist f S

def isBest_iff : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] (f : X) (S : Set X) (v : X),
    IsBest f S v ↔ v ∈ S ∧ ∀ w ∈ S, ‖f - v‖ ≤ ‖f - w‖

end Specs.JointExpansions.AN13
