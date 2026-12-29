import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.ContinuousOn

open Filter Topology

namespace FourVolumes.AN01

private theorem withinSequentialCriterion {X : Type*} [MetricSpace X]
    {Y : Type*} [TopologicalSpace Y] (S : Set X) (f : X → Y) (a : X) (b : Y) :
    Tendsto f (𝓝[S] a) (𝓝 b) ↔
      ∀ x : ℕ → X, (∀ n, x n ∈ S) → Tendsto x atTop (𝓝 a) →
        Tendsto (f ∘ x) atTop (𝓝 b) := by
  rw [tendsto_iff_seq_tendsto]
  constructor
  · exact fun h x hx ht => h x (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hx⟩)
  · intro h x hx
    obtain ⟨ht, hm⟩ := tendsto_nhdsWithin_iff.mp hx
    obtain ⟨k, hk⟩ := eventually_atTop.1 hm
    apply (tendsto_add_atTop_iff_nat k).mp
    exact h (fun n => x (n + k)) (fun n => hk _ (Nat.le_add_left k n))
      ((tendsto_add_atTop_iff_nat k).mpr ht)

theorem continuousWithinAt_iff_sequences {X : Type*} [MetricSpace X] {𝕂 : Type*} [RCLike 𝕂]
    (E : Set X) (f : X → 𝕂) (a : X) :
    a ∈ E →
    (ContinuousWithinAt f E a ↔
      ∀ x : ℕ → X, (∀ n, x n ∈ E) → Tendsto x atTop (𝓝 a) →
        Tendsto (f ∘ x) atTop (𝓝 (f a))) :=
  fun _ => withinSequentialCriterion E f a (f a)

theorem puncturedLimit_iff_sequences {X : Type*} [MetricSpace X] {𝕂 : Type*} [RCLike 𝕂]
    (E : Set X) (f : X → 𝕂) (a : X) :
    AccPt a (𝓟 E) → ∀ L : 𝕂,
      (Tendsto f (𝓝[E \ {a}] a) (𝓝 L) ↔
        ∀ x : ℕ → X, (∀ n, x n ∈ E \ {a}) → Tendsto x atTop (𝓝 a) →
          Tendsto (f ∘ x) atTop (𝓝 L)) :=
  fun _ L => withinSequentialCriterion (E \ {a}) f a L

theorem isolatedPointLimits {X : Type*} [MetricSpace X] {𝕂 : Type*} [RCLike 𝕂]
    (E : Set X) (f : X → 𝕂) (a : X) :
    a ∈ E → ¬ AccPt a (𝓟 E) →
      ContinuousWithinAt f E a ∧ ∀ L : 𝕂, Tendsto f (𝓝[E \ {a}] a) (𝓝 L) :=
  by
  intro _ ha
  refine ⟨continuousWithinAt_of_not_accPt ha, fun L => ?_⟩
  rw [accPt_principal_iff_nhdsWithin, not_neBot] at ha
  rw [ha]
  exact tendsto_bot

end FourVolumes.AN01
