import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.MetricNames
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RationalCodes

namespace PC2D1.FND05.MetricNames
open RationalCodes FND04.PairData
noncomputable section
universe u v
namespace Impl
abbrev Name : Type := @MetricNames.Name
abbrev error : ℕ → ℝ := @MetricNames.error
abbrev Presentation : {X : Type u} → [MetricSpace X] → (ℕ → X) → Prop := @MetricNames.Presentation
abbrev Valid : {X : Type u} → [MetricSpace X] → (ℕ → X) → Name → X → Prop := @MetricNames.Valid
abbrev Weak : {X : Type u} → [MetricSpace X] → (ℕ → X) → Name → X → Prop := @MetricNames.Weak
abbrev ComputablePoint : {X : Type u} → [MetricSpace X] → (ℕ → X) → X → Prop := @MetricNames.ComputablePoint
abbrev PointRelative : {X : Type u} → [MetricSpace X] → (ℕ → X) → Set ℕ → X → Prop := @MetricNames.PointRelative
abbrev graph : Name → Set ℕ := @MetricNames.graph
abbrev Realizes : {X : Type u} → {Y : Type v} → [MetricSpace X] → [MetricSpace Y] → (ℕ → X) → (ℕ → Y) → Set ℕ → ℕ → (X → Y) → Prop := @MetricNames.Realizes
abbrev ComputableMap : {X : Type u} → {Y : Type v} → [MetricSpace X] → [MetricSpace Y] → (ℕ → X) → (ℕ → Y) → Set ℕ → (X → Y) → Prop := @MetricNames.ComputableMap
abbrev radius : ℕ → ℚ := @MetricNames.radius
abbrev basic : {X : Type u} → [MetricSpace X] → (ℕ → X) → ℕ → Set X := @MetricNames.basic
abbrev OpenName : {X : Type u} → [MetricSpace X] → (ℕ → X) → Name → Set X → Prop := @MetricNames.OpenName
abbrev NegativeName : {X : Type u} → [MetricSpace X] → (ℕ → X) → Name → Set X → Prop := @MetricNames.NegativeName
abbrev FunctionName : {X : Type u} → {Y : Type v} → [MetricSpace X] → [MetricSpace Y] → (ℕ → X) → (ℕ → Y) → Name → (X → Y) → Prop := @MetricNames.FunctionName
end Impl

theorem shiftTheorem : shiftSpec.{u} := by
  intro X inst a p x
  refine ⟨fun h n => (h n).le, fun h n => lt_of_le_of_lt (h (n+1)) ?_⟩
  unfold error
  exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self n))

theorem pauseTheorem : pauseSpec.{u} := by
  intro X inst a x
  simp

theorem radiusTheorem : radiusSpec := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    unfold radius
    split
    · exact zero_lt_one
    · exact lt_of_not_ge ‹_›
  · intro q h
    simp [radius, rat_code, not_le.mpr h]
  · have h := Q.read (Primrec.id : Primrec (@id ℕ))
    exact (Q.branch (h.le (Q.const 0)) (Q.const 1) h).encode

theorem realTheorem : realSpec := by
  obtain ⟨hd, _, hc, _, he, _⟩ := centersTheorem
  refine ⟨hd, fun z => code |rat z.1 - rat z.2.1|, ?_, ?_⟩
  · exact (hc.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).to_comp
  · intro i j n
    rw [rat_code, he, sub_self, abs_zero]
    unfold error
    positivity

end
end PC2D1.FND05.MetricNames
