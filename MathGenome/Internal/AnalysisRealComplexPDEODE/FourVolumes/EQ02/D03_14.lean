import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D03_14
import Mathlib.Algebra.Order.Round
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.Deriv.Add

open Set Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace FourVolumes.EQ02.D03_14

private def wave (d t : ℝ) := infDist t (range fun k : ℤ => (k : ℝ) * d)

private lemma wave_formula {d : ℝ} (hd : 0 < d) (t : ℝ) :
    wave d t = |t - (round (t / d) : ℝ) * d| := by
  have scale (k : ℤ) : |t - (k : ℝ) * d| = |t / d - k| * d := by
    conv_rhs => rhs; rw [← abs_of_pos hd]
    rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hd.ne']
  unfold wave
  apply le_antisymm
  · rw [← Real.dist_eq]
    exact infDist_le_dist_of_mem (mem_range_self (round (t / d)))
  · apply (le_infDist (range_nonempty _)).2
    rintro _ ⟨k, rfl⟩
    rw [Real.dist_eq, scale, scale k]
    exact mul_le_mul_of_nonneg_right (round_le _ _) hd.le

private lemma slopes {d : ℝ} (hd : 0 < d) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ t ∈ Icc (0 : ℝ) 1, t ∉ B →
      ∃ v ∈ ({-1, 1} : Set ℝ), HasDerivAt (wave d) v t := by
  obtain ⟨N, hN⟩ := exists_int_gt (1 / d + 1)
  let J := Icc (-1 : ℤ) N
  have hJ : J.Finite := finite_Icc _ _
  refine ⟨((fun k : ℤ => (k : ℝ) * d) '' J) ∪
    ((fun k : ℤ => ((k : ℝ) - 1/2) * d) '' J), (hJ.image _).union (hJ.image _), ?_⟩
  intro t ht hB
  let k := round (t / d)
  obtain ⟨hl, hu⟩ := round_eq_iff.mp (show round (t / d) = k from rfl)
  have hk : k ∈ J := by
    have hb := div_le_div_of_nonneg_right ht.2 hd.le
    have ha := div_nonneg ht.1 hd.le
    constructor
    · exact_mod_cast (show (-1 : ℝ) ≤ k by linarith)
    · exact_mod_cast (show (k : ℝ) ≤ N by linarith)
  have h₁ : t ≠ (k : ℝ) * d := fun h => hB (.inl ⟨k, hk, h.symm⟩)
  have h₂ : (k : ℝ) - 1/2 < t / d := hl.lt_of_ne fun h =>
    hB (.inr ⟨k, hk, by dsimp only; rw [h, div_mul_cancel₀ _ hd.ne']⟩)
  have hc : ContinuousAt (fun s : ℝ => s / d) t := by fun_prop
  have he : ∀ᶠ s in 𝓝 t, wave d s = |s - (k : ℝ) * d| := by
    filter_upwards [hc (Ioo_mem_nhds h₂ hu)] with s hs
    rw [wave_formula hd, round_eq_iff.mpr (show s / d ∈ Ico ((k : ℝ) - 1/2)
      ((k : ℝ) + 1/2) from ⟨hs.1.le, hs.2⟩)]
  rcases h₁.lt_or_gt with h | h
  · refine ⟨-1, by simp, ((hasDerivAt_id' t).const_sub ((k : ℝ) * d)).congr_of_eventuallyEq ?_⟩
    filter_upwards [he, gt_mem_nhds h] with s hs hlt
    exact hs.trans ((abs_of_neg (sub_neg.mpr hlt)).trans (neg_sub _ _))
  · refine ⟨1, by simp, ((hasDerivAt_id' t).sub_const ((k : ℝ) * d)).congr_of_eventuallyEq ?_⟩
    filter_upwards [he, lt_mem_nhds h] with s hs hgt
    exact hs.trans (abs_of_pos (sub_pos.mpr hgt))

private abbrev F : ℝ → Set ℝ := fun _ => {-1, 1}
private abbrev S := InclusionPathsFrom univ F 1 0

private lemma zero_closure : (0 : C(Icc (0 : ℝ) 1, ℝ)) ∈ closure S := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let d : ℝ := 2 / (n + 1 : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have lip : LipschitzWith 1 (wave d) := lipschitz_infDist_pt _
  let p : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t => wave d t, lip.continuous.comp continuous_subtype_val⟩
  refine ⟨p, ⟨wave d, ?_, ⟨left_mem_Icc.mpr zero_le_one, ?_⟩, fun _ => rfl⟩, ?_⟩
  · refine ⟨inferInstance, nonempty_Icc.mpr zero_le_one, fun _ _ => trivial,
      fun _ _ _ => lip.lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
    obtain ⟨B, hB, h⟩ := slopes hd
    have hb : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ B := by
      rw [ae_iff]
      simpa using hB.measure_zero volume
    rw [ae_restrict_iff' measurableSet_Icc]
    exact hb.mono fun t ht ht' => h t ht' ht
  · simp [wave_formula hd]
  · apply lt_of_le_of_lt _ hn
    apply (ContinuousMap.dist_le (by positivity)).2
    intro t
    change dist (0 : ℝ) (wave d t) ≤ _
    rw [Real.dist_eq, zero_sub, abs_neg, wave_formula hd, abs_abs]
    have H := mul_le_mul_of_nonneg_right (abs_sub_round ((t : ℝ) / d)) hd.le
    conv_lhs => arg 1; lhs; rw [← div_mul_cancel₀ (t : ℝ) hd.ne']
    rw [← sub_mul, abs_mul, abs_of_pos hd]
    exact H.trans (by unfold d; apply le_of_eq; ring)

private lemma zero_out : (0 : C(Icc (0 : ℝ) 1, ℝ)) ∉ S := by
  rintro ⟨x, hx, _, he⟩
  have ha := (ae_restrict_iff' measurableSet_Icc).mp hx.2.2.2.2
  have hz : volume (Ioo (0 : ℝ) 1) = 0 := by
    apply measure_mono_null _ (ae_iff.mp ha)
    intro t ht h
    obtain ⟨v, hv, hv'⟩ := h (Ioo_subset_Icc_self ht)
    have hc : HasDerivAt x 0 t := by
      apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      exact (he ⟨u, Ioo_subset_Icc_self hu⟩).symm
    have := hv'.unique hc
    subst v
    norm_num [F] at hv
  norm_num [Real.volume_Ioo] at hz

theorem motionLost : MotionLost := by
  refine ⟨?_, ?_, zero_closure, zero_out, fun h => zero_out (closure_minimal (Subset.refl S) h zero_closure)⟩
  · intro x _
    exact ⟨⟨1, by simp⟩, (Set.finite_singleton (1 : ℝ)).insert (-1) |>.isCompact⟩
  · intro h
    have H := h 0 trivial (show (-1 : ℝ) ∈ F 0 by simp [F])
      (show (1 : ℝ) ∈ F 0 by simp [F]) (a := 1/2) (b := 1/2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [F] at H

end FourVolumes.EQ02.D03_14
