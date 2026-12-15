import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Curves
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Path

/-! The extended distance obtained by measuring paths in a cover by their projected lengths. -/

open scoped ENNReal
open Set

namespace Geo05

variable {E Y : Type*} [TopologicalSpace E] [MetricSpace Y]

/-- For a covering projection p : E → Y, the lifted distance is the infimum
of the lengths of projected paths. Continuity of each competitor is measured
in the original topology on E. The same formula is defined for any function p. -/
noncomputable def liftedDistance (p : E → Y) (x y : E) : ℝ≥0∞ :=
  sInf {l | ∃ (a b : ℝ) (c : ℝ → E),
    (a ≤ b ∧ ContinuousOn c (Icc a b)) ∧ c a = x ∧ c b = y ∧
      l = curveLength (p ∘ c) a b}

/-- Taking the infimum over unit-interval paths gives the same lifted distance. -/
theorem liftedDistance_eq_iInf_path (p : E → Y) (x y : E) :
    liftedDistance p x y = ⨅ c : Path x y, curveLength (p ∘ c.extend) 0 1 := by
  apply le_antisymm
  · refine le_iInf fun c => sInf_le ?_
    exact ⟨0, 1, c.extend, ⟨zero_le_one, c.continuous_extend.continuousOn⟩,
      c.extend_zero, c.extend_one, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨a, b, c, ⟨hab, hc⟩, hcx, hcy, rfl⟩
    let φ : ℝ → ℝ := fun t => a + t * (b - a)
    have hφ₀ : φ 0 = a := by simp [φ]
    have hφ₁ : φ 1 = b := by simp [φ]
    have hφcont : Continuous φ := continuous_const.add (continuous_id.mul continuous_const)
    have hφmono : Monotone φ :=
      fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hab)) a
    have hφimage : φ '' Icc 0 1 = Icc a b := by
      rw [← hφ₀, ← hφ₁]
      exact (hφmono.image_Icc_subset).antisymm
        (intermediate_value_Icc zero_le_one hφcont.continuousOn)
    have hφmem : ∀ t : unitInterval, φ t ∈ Icc a b := fun t =>
      hφimage ▸ mem_image_of_mem φ t.property
    let d : Path x y :=
      { toContinuousMap :=
          ⟨fun t => c (φ t), hc.comp_continuous (hφcont.comp continuous_subtype_val) hφmem⟩
        source' := by change c (φ 0) = x; rw [hφ₀, hcx]
        target' := by change c (φ 1) = y; rw [hφ₁, hcy] }
    refine iInf_le_of_le d ?_
    have hlength : curveLength (p ∘ d.extend) 0 1 = curveLength (p ∘ c) a b := by
      calc
        curveLength (p ∘ d.extend) 0 1 = curveLength ((p ∘ c) ∘ φ) 0 1 := by
          apply curveLength_congr
          intro t ht
          simp only [Function.comp_apply, d.extend_apply ht]
          rfl
        _ = curveLength (p ∘ c) a b := by
          simpa only [curveLength, hφimage] using
            eVariationOn.comp_eq_of_monotoneOn (p ∘ c) φ (hφmono.monotoneOn (Icc 0 1))
    exact hlength.le

/-- When no continuous path joins the endpoints, the lifted distance is infinite. -/
theorem liftedDistance_eq_top_of_isEmpty_path (p : E → Y) (x y : E)
    (h : IsEmpty (Path x y)) : liftedDistance p x y = ⊤ := by
  rw [liftedDistance_eq_iInf_path]
  exact top_unique (le_iInf fun c => (h.false c).elim)

end Geo05
