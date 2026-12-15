import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! Curves on compact real intervals, their extended lengths, and the arclength parameter. -/

open scoped ENNReal
open Set

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

/-- A function represents a curve on the nonempty interval `[a,b]` if its restriction
to that interval is continuous. -/
def IsCurve (γ : ℝ → X) (a b : ℝ) : Prop :=
  a ≤ b ∧ ContinuousOn γ (Icc a b)

/-- The extended length of the restriction of `γ` to `[a,b]`. -/
noncomputable def curveLength (γ : ℝ → X) (a b : ℝ) : ℝ≥0∞ :=
  eVariationOn γ (Icc a b)

/-- The finiteness condition for the length of a curve on `[a,b]`. -/
def Rectifiable (γ : ℝ → X) (a b : ℝ) : Prop :=
  curveLength γ a b < ⊤

/-- On a rectifiable curve on `[a,b]`, the arclength parameter at `t ∈ [a,b]` is
the real length of the restriction to `[a,t]`. -/
noncomputable def arcLengthParam (γ : ℝ → X) (a t : ℝ) : ℝ :=
  (curveLength γ a t).toReal

theorem IsCurve.restrict {γ : ℝ → X} {a b u v : ℝ}
    (hγ : IsCurve γ a b) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    IsCurve γ u v :=
  ⟨huv, hγ.2.mono (Icc_subset_Icc hau hvb)⟩

theorem curveLength_congr {γ η : ℝ → X} {a b : ℝ} (h : EqOn γ η (Icc a b)) :
    curveLength γ a b = curveLength η a b :=
  eVariationOn.congr h

@[simp] theorem curveLength_self (γ : ℝ → X) (a : ℝ) : curveLength γ a a = 0 := by
  rw [curveLength, Icc_self]
  exact eVariationOn.subsingleton γ subsingleton_singleton

theorem ofReal_arcLengthParam {γ : ℝ → X} {a b t : ℝ}
    (hγ : Rectifiable γ a b) (ht : t ∈ Icc a b) :
    ENNReal.ofReal (arcLengthParam γ a t) = curveLength γ a t := by
  have hle : curveLength γ a t ≤ curveLength γ a b :=
    eVariationOn.mono γ (Icc_subset_Icc le_rfl ht.2)
  exact ENNReal.ofReal_toReal (hle.trans_lt hγ).ne

end Geo05
