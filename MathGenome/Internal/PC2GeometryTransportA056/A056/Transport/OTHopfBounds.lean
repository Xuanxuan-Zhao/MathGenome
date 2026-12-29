import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTHopfLax
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTHopfBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

open scoped NNReal
namespace A056
variable {n : ℕ} {f : E n → ℝ} {r s : ℝ} {L : ℝ≥0}

theorem hopfLax_le_cost (hf : BddBelow (Set.range f)) (hr : 0 < r) (x z : E n) :
    hopfLax r f x ≤ f z + ‖x - z‖ ^ 2 / (2 * r) :=
  (isGLB_hopfLax hr hf x).1 ⟨z, rfl⟩

theorem le_hopfLax (hf : BddBelow (Set.range f)) (hr : 0 < r) {x : E n} {a : ℝ}
    (h : ∀ z, a ≤ f z + ‖x - z‖ ^ 2 / (2 * r)) : a ≤ hopfLax r f x := by
  apply (isGLB_hopfLax hr hf x).2
  rintro _ ⟨z, rfl⟩
  exact h z

theorem hopfLax_attained (hf : BddBelow (Set.range f)) (hc : Continuous f)
    {r : ℝ} (hr : 0 < r) (x : E n) :
    ∃ z : E n, hopfLax r f x = f z + ‖x - z‖ ^ 2 / (2 * r) := by
  obtain ⟨b, hb⟩ := hf
  let R := Real.sqrt ((f x - b) * (2 * r))
  let g := fun z : E n => f z + ‖x - z‖ ^ 2 / (2 * r)
  have hx : x ∈ Metric.closedBall x R := Metric.mem_closedBall_self (Real.sqrt_nonneg _)
  have hg : Continuous g :=
    hc.add ((((continuous_const.sub continuous_id).norm).pow 2).div_const _)
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall x R).exists_isMinOn ⟨x, hx⟩ hg.continuousOn
  refine ⟨z, le_antisymm (hopfLax_le_cost ⟨b, hb⟩ hr x z)
    (le_hopfLax ⟨b, hb⟩ hr fun y => ?_)⟩
  change g z ≤ g y
  by_cases hy : y ∈ Metric.closedBall x R
  · exact hz hy
  apply (hz hx).trans
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hy
  have hsq := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr
    (show b ≤ f x from hb (Set.mem_range_self x))) (mul_pos two_pos hr).le)
  have hd : f x - b ≤ ‖x - y‖ ^ 2 / (2 * r) := by
    apply (le_div_iff₀ (mul_pos two_pos hr)).2
    rw [← hsq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_not_ge hy) _
  simp only [g, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero]
  linarith [show b ≤ f y from hb (Set.mem_range_self y)]

theorem hopfLax_bounds (hf : BddBelow (Set.range f)) {r : ℝ} (hr : 0 ≤ r) (x : E n) :
    (⨅ z, f z) ≤ hopfLax r f x ∧ hopfLax r f x ≤ f x := by
  rcases hr.eq_or_lt with h | h
  · rw [← h, hopfLax_zero]
    exact ⟨ciInf_le hf x, le_rfl⟩
  constructor
  · exact le_hopfLax hf h fun z => (ciInf_le hf z).trans
      (le_add_of_nonneg_right (by positivity))
  · simpa using hopfLax_le_cost hf h x x

theorem bddBelow_hopfLax (hf : BddBelow (Set.range f)) (hr : 0 ≤ r) :
    BddBelow (Set.range (hopfLax r f)) := by
  refine ⟨⨅ z, f z, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (hopfLax_bounds hf hr x).1

private lemma split_cost_le (hr : 0 < r) (hs : 0 < s) (x y z : E n) :
    ‖x - z‖ ^ 2 / (2 * (r + s)) ≤
      ‖y - z‖ ^ 2 / (2 * s) + ‖x - y‖ ^ 2 / (2 * r) := by
  have ht := dist_triangle x y z
  simp only [dist_eq_norm] at ht
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ht 2)
    (show 0 ≤ 2 * (r + s) by positivity)).trans
  field_simp
  nlinarith only [sq_nonneg (s * ‖x - y‖ - r * ‖y - z‖)]

private lemma split_cost_eq (hr : 0 < r) (hs : 0 < s) (x z : E n) :
    ∃ y : E n, ‖y - z‖ ^ 2 / (2 * s) + ‖x - y‖ ^ 2 / (2 * r) =
      ‖x - z‖ ^ 2 / (2 * (r + s)) := by
  let y := z + (s / (r + s)) • (x - z)
  have hy : y - z = (s / (r + s)) • (x - z) := add_sub_cancel_left _ _
  have hx : x - y = (r / (r + s)) • (x - z) := by
    rw [show r / (r + s) = 1 - s / (r + s) by field_simp; ring]
    unfold y
    module
  refine ⟨y, ?_⟩
  rw [hy, hx, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ s / (r + s)),
    Real.norm_of_nonneg (by positivity : 0 ≤ r / (r + s))]
  field_simp
  <;> ring

theorem hopfLax_add (hf : BddBelow (Set.range f)) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    hopfLax r (hopfLax s f) = hopfLax (r + s) f := by
  rcases hr.eq_or_lt with h | h
  · simp [← h]
  rcases hs.eq_or_lt with k | k
  · simp [← k]
  have hb := bddBelow_hopfLax hf hs
  funext x
  apply le_antisymm
  · apply le_hopfLax hf (add_pos h k)
    intro z
    obtain ⟨y, hy⟩ := split_cost_eq h k x z
    apply (hopfLax_le_cost hb h x y).trans
    rw [← hy, ← add_assoc]
    exact add_le_add (hopfLax_le_cost hf k y z) le_rfl
  · apply le_hopfLax hb h
    intro y
    apply sub_le_iff_le_add.mp
    apply le_hopfLax hf k
    intro z
    apply sub_le_iff_le_add.mpr
    rw [add_assoc]
    exact (hopfLax_le_cost hf (add_pos h k) x z).trans
      (add_le_add le_rfl (split_cost_le h k x y z))

theorem hopfLax_spatial (hf : BddBelow (Set.range f)) {L : ℝ≥0} (hl : LipschitzWith L f)
    {r : ℝ} (hr : 0 ≤ r) : LipschitzWith L (hopfLax r f) := by
  rcases hr.eq_or_lt with h | h
  · rwa [← h, hopfLax_zero]
  apply LipschitzWith.of_le_add_mul
  intro x y
  obtain ⟨z, hz⟩ := hopfLax_attained hf hl.continuous h y
  apply (hopfLax_le_cost hf h x (x - y + z)).trans
  have ht := hl.le_add_mul (x - y + z) z
  rw [dist_eq_norm, add_sub_cancel_right] at ht
  rw [hz, show x - (x - y + z) = y - z by abel, dist_eq_norm]
  linarith

theorem hopfLax_lower (hf : BddBelow (Set.range f)) (hl : LipschitzWith L f)
    (hr : 0 ≤ r) (x : E n) :
    f x - r * (L : ℝ) ^ 2 / 2 ≤ hopfLax r f x := by
  rcases hr.eq_or_lt with h | h
  · simp [← h]
  apply le_hopfLax hf h
  intro z
  have ht := hl.le_add_mul x z
  rw [dist_eq_norm] at ht
  have hq : (L : ℝ) * ‖x - z‖ - r * (L : ℝ) ^ 2 / 2 ≤ ‖x - z‖ ^ 2 / (2 * r) := by
    apply (le_div_iff₀ (mul_pos two_pos h)).2
    nlinarith only [sq_nonneg (‖x - z‖ - r * (L : ℝ))]
  linarith

theorem hopfLax_temporal (hf : BddBelow (Set.range f)) {L : ℝ≥0} (hl : LipschitzWith L f)
    (x : E n) : LipschitzOnWith (L ^ 2 / 2) (fun r => hopfLax r f x) (Set.Ici 0) := by
  apply LipschitzOnWith.of_le_add_mul
  intro r hr s hs
  change 0 ≤ r at hr
  change 0 ≤ s at hs
  rcases le_total r s with h | h
  · have ht := hopfLax_lower (bddBelow_hopfLax hf hr) (hopfLax_spatial hf hl hr)
      (sub_nonneg.mpr h) x
    rw [hopfLax_add hf (sub_nonneg.mpr h) hr, sub_add_cancel] at ht
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h)]
    push_cast
    linarith
  · have ht := (hopfLax_bounds (bddBelow_hopfLax hf hs) (sub_nonneg.mpr h) x).2
    rw [hopfLax_add hf (sub_nonneg.mpr h) hs, sub_add_cancel] at ht
    exact ht.trans (le_add_of_nonneg_right (by positivity))

end A056
