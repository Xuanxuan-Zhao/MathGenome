import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_FIVE_BALLS
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_HAUSDORFF
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.FineMassContent

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace A056

variable {n d : ℕ} {μ : Measure (E n)} {A O : Set (E n)} {b : ℝ}

private theorem dilated_diameter (x : E n) (r : ℝ) :
    ediam (ball x (5 * r)) ≤ ENNReal.ofReal (10 * r) := by
  apply ediam_le_of_forall_dist_le
  intro y hy z hz
  have h := dist_triangle_right y z x
  rw [mem_ball] at hy hz
  linarith

private theorem fineCover (hb : 0 < b) (hAO : A ⊆ O) (ho : IsOpen O)
    (hf : ∀ x ∈ A, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧
      ENNReal.ofReal b * ENNReal.ofReal r ^ d ≤ μ (ball x r))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (u : Set (E n)) (r : E n → ℝ), u.Countable ∧
      (∀ x : u, ediam (ball (x : E n) (5 * r x)) ≤ ENNReal.ofReal (10 * δ)) ∧
      A ⊆ (⋃ x : u, ball (x : E n) (5 * r x)) ∧
      (∑' x : u, ediam (ball (x : E n) (5 * r x)) ^ (d : ℝ)) ≤
        10 ^ d * μ O / ENNReal.ofReal b := by
  classical
  have small : ∀ x ∈ A, ∃ r : ℝ, 0 < r ∧ r < δ ∧ ball x r ⊆ O ∧
      ENNReal.ofReal b * ENNReal.ofReal r ^ d ≤ μ (ball x r) := by
    intro x hx
    obtain ⟨ε, he, hs⟩ := Metric.isOpen_iff.mp ho x (hAO hx)
    obtain ⟨r, hr, hr', hm⟩ := hf x hx (min δ ε) (lt_min hδ he)
    exact ⟨r, hr, (lt_min_iff.mp hr').1,
      (ball_subset_ball (lt_min_iff.mp hr').2.le).trans hs, hm⟩
  choose! r hr using small
  obtain ⟨u, hu, hc, hd, hcov⟩ := fiveBalls A id r δ
    (fun x hx => (hr x hx).1) (fun x hx => (hr x hx).2.1.le)
  refine ⟨u, r, hc, ?_, ?_, ?_⟩
  · intro x
    exact (dilated_diameter _ _).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hr x (hu x.property)).2.1.le (by norm_num)))
  · rw [iUnion_subtype]
    exact fun x hx => hcov (mem_iUnion₂.mpr ⟨x, hx, mem_ball_self (hr x hx).1⟩)
  · have hs : (∑' x : u, μ (ball (x : E n) (r x))) ≤ μ O := by
      have he := measure_biUnion (μ := μ) hc hd (fun _ _ => measurableSet_ball)
      refine he.ge.trans (measure_mono ?_)
      exact iUnion₂_subset fun x hx => (hr x (hu hx)).2.2.1
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hb).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.tsum_mul_right]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (show (0 : ℝ≥0∞) ≤ 10 ^ d from zero_le))
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro x
    rw [ENNReal.rpow_natCast]
    refine le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ zero_le (dilated_diameter _ _) d) zero_le) ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 10), mul_pow,
      mul_assoc, mul_comm _ (ENNReal.ofReal b)]
    norm_num only [ENNReal.ofReal_ofNat]
    exact mul_le_mul_of_nonneg_left (hr x (hu x.property)).2.2.2 zero_le

/-- The fine lower mass bound controls normalized Hausdorff outer measure.
No measurability of the centers or global finiteness is needed. -/
theorem fineMassContent (hb : 0 < b) (hAO : A ⊆ O) (ho : IsOpen O)
    (hf : ∀ x ∈ A, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧
      ENNReal.ofReal b * ENNReal.ofReal r ^ d ≤ μ (ball x r)) :
    H d A ≤ c d * 10 ^ d * μ O / ENNReal.ofReal b := by
  classical
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun k => ENNReal.ofReal (10 * δ k)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hδ.const_mul 10)
  choose u r hc hdiam hcov hcost using fun k : ℕ =>
    fineCover hb hAO ho hf (δ k) (by unfold δ; positivity)
  let _ : ∀ k, Countable ↥(u k) := fun k => countable_coe_iff.mpr (hc k)
  have h := Measure.hausdorffMeasure_le_liminf_tsum (ι := fun k => ↥(u k))
    d A _ ht (fun k x => ball (x : E n) (5 * r k x))
    (Eventually.of_forall hdiam) (Eventually.of_forall hcov)
  rw [H, Measure.smul_apply, smul_eq_mul, mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (h.trans (liminf_le_of_frequently_le' (Eventually.of_forall hcost).frequently)) zero_le

end A056
