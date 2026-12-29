import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Improve
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

namespace JointExpansions.AN13

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]

/-- Either the gap to the upper bound or the decrease rate is uniformly
positive. In the gap case the step size accounts for both the possible
increase and the desired decrease. -/
private theorem upperImprovement (e h : C(K, ℝ)) (E : ℝ)
    (hub : ∀ x, e x ≤ E) (hp : ∀ x, e x = E → 0 < h x) :
    ∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ ∀ t : ℝ, 0 < t → t < τ →
      ∀ x, e x - t * h x ≤ E - c * t := by
  let g := fun x => max (E - e x) (h x)
  have hg : Continuous g := (continuous_const.sub e.continuous).max h.continuous
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg.continuousOn
  have hc : 0 < g y := by
    rcases (hub y).lt_or_eq with hl | he
    · exact lt_max_of_lt_left (sub_pos.mpr hl)
    · exact lt_max_of_lt_right (hp y he)
  have hd : 0 < ‖h‖ + g y := add_pos_of_nonneg_of_pos (norm_nonneg _) hc
  refine ⟨g y, g y / (‖h‖ + g y), hc, div_pos hc hd, ?_⟩
  intro t ht ht' x
  have hx : g y ≤ max (E - e x) (h x) := hy (Set.mem_univ x)
  rcases le_max_iff.mp hx with gap | rate
  · linarith [(lt_div_iff₀ hd).mp ht', mul_le_mul_of_nonneg_left (h.neg_norm_le_apply x) ht.le]
  · linarith [hub x, mul_le_mul_of_nonneg_left rate ht.le]

theorem uniformImprovement {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Nonempty X] (e h : C(X, ℝ)) (he : 0 < ‖e‖)
    (hp : ∀ x ∈ activeSet e, 0 < e x * h x) :
    ∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ ∀ t : ℝ, 0 < t → t < τ →
      ‖e - t • h‖ ≤ ‖e‖ - c * t := by
  have pos : ∀ x, e x = ‖e‖ → 0 < h x := by
    intro x hx
    have hh := hp x (show |e x| = ‖e‖ by rw [hx, abs_of_pos he])
    rw [hx] at hh
    exact pos_of_mul_pos_right hh he.le
  have neg : ∀ x, (-e) x = ‖e‖ → 0 < (-h) x := by
    intro x hx
    change -e x = ‖e‖ at hx
    have hh := hp x (show |e x| = ‖e‖ by rw [← abs_neg, hx, abs_of_pos he])
    change 0 < -h x
    apply pos_of_mul_pos_right (a := ‖e‖) _ he.le
    rw [← hx, neg_mul_neg]
    exact hh
  obtain ⟨a, s, ha, hs, up⟩ := upperImprovement e h ‖e‖ e.apply_le_norm pos
  obtain ⟨b, r, hb, hr, low⟩ := upperImprovement (-e) (-h) ‖e‖
    (fun x => by simpa using (-e).apply_le_norm x) neg
  refine ⟨min a b, min s r, lt_min ha hb, lt_min hs hr, ?_⟩
  intro t ht htr
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro x
  rw [Real.norm_eq_abs]
  change |e x - t * h x| ≤ _
  obtain ⟨hts, htr'⟩ := lt_min_iff.mp htr
  have hl := low t ht htr' x
  change -e x - t * -h x ≤ ‖e‖ - b * t at hl
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_right (min_le_right a b) ht.le]
  · linarith [up t ht hts x, mul_le_mul_of_nonneg_right (min_le_left a b) ht.le]
end JointExpansions.AN13
