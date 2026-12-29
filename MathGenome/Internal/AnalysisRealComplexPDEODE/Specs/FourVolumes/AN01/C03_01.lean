import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.ContinuousOn

open Filter Topology

namespace Specs.FourVolumes.AN01

def continuousWithinAt_iff_sequences : Prop :=
  ∀ {X : Type*} [MetricSpace X] {𝕂 : Type*} [RCLike 𝕂]
    (E : Set X) (f : X → 𝕂) (a : X),
    a ∈ E →
    (ContinuousWithinAt f E a ↔
      ∀ x : ℕ → X, (∀ n, x n ∈ E) → Tendsto x atTop (𝓝 a) →
        Tendsto (f ∘ x) atTop (𝓝 (f a)))

def puncturedLimit_iff_sequences : Prop :=
  ∀ {X : Type*} [MetricSpace X] {𝕂 : Type*} [RCLike 𝕂]
    (E : Set X) (f : X → 𝕂) (a : X),
    AccPt a (𝓟 E) → ∀ L : 𝕂,
      (Tendsto f (𝓝[E \ {a}] a) (𝓝 L) ↔
        ∀ x : ℕ → X, (∀ n, x n ∈ E \ {a}) → Tendsto x atTop (𝓝 a) →
          Tendsto (f ∘ x) atTop (𝓝 L))

def isolatedPointLimits : Prop :=
  ∀ {X : Type*} [MetricSpace X] {𝕂 : Type*} [RCLike 𝕂]
    (E : Set X) (f : X → 𝕂) (a : X),
    a ∈ E → ¬ AccPt a (𝓟 E) →
      ContinuousWithinAt f E a ∧ ∀ L : 𝕂, Tendsto f (𝓝[E \ {a}] a) (𝓝 L)

end Specs.FourVolumes.AN01
