import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D03_04
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

open Filter Topology MeasureTheory
namespace FourVolumeAnalysis.AN09

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem inner_limit {a z : ℕ → H} {v u : H}
    (ha : ∀ y, Tendsto (fun n => inner ℝ (a n) y) atTop (𝓝 (inner ℝ v y)))
    (hz : Tendsto z atTop (𝓝 u)) :
    Tendsto (fun n => inner ℝ (a n) (z n)) atTop (𝓝 (inner ℝ v u)) := by
  obtain ⟨C,hC⟩ := banach_steinhaus (g := fun n => innerSL ℝ (a n)) (by
    intro y
    obtain ⟨M,hM⟩ := (ha y).norm.bddAbove_range
    exact ⟨M, fun n => hM (Set.mem_range_self n)⟩)
  simp only [innerSL_apply_norm] at hC
  have he : Tendsto (fun n => inner ℝ (a n) (z n - u)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))) ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hz).const_mul C
  simpa only [inner_sub_right, sub_add_cancel, zero_add] using he.add (ha u)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {B : Set (H × H)}

omit [CompleteSpace H] in
private theorem testPair (hb : MAccretive B) (s : Lp H 2 μ) :
    ∃ w : Lp H 2 μ, ∀ᵐ t ∂μ, (w t, (s - w) t) ∈ B := by
  let J := resolvent B 1
  have hl : LipschitzWith 1 J := resolvent_contraction hb zero_lt_one
  have hw : MemLp (fun t => J (s t)) 2 μ := by
    apply ((Lp.memLp s).norm.add (memLp_const ‖J 0‖)).mono'
      (hl.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable s))
    apply ae_of_all
    intro t
    have hle : ‖J (s t) - J 0‖ ≤ ‖s t‖ := by simpa using hl.norm_sub_le (s t) 0
    exact (norm_le_norm_sub_add (J (s t)) (J 0)).trans (add_le_add_left hle _)
  let w := hw.toLp _
  refine ⟨w, ?_⟩
  filter_upwards [Lp.coeFn_sub s w, hw.coeFn_toLp] with t ht he
  change w t = J (s t) at he
  obtain ⟨a,ha,eq⟩ := (resolvent_iff hb zero_lt_one (s t) (w t)).mp he.symm
  rw [one_smul] at eq
  rw [ht, Pi.sub_apply, eq, add_sub_cancel_left]
  exact ha

/-- Strong-weak sequential closure of the pointwise graph in Bochner L². -/
theorem eulerGraph (hm : MaximalMonotone B)
    (z a : ℕ → Lp H 2 μ) (u v : Lp H 2 μ)
    (hg : ∀ n, ∀ᵐ t ∂μ, (z n t, a n t) ∈ B)
    (hz : Tendsto z atTop (𝓝 u))
    (ha : ∀ y : Lp H 2 μ, Tendsto (fun n => inner ℝ (a n) y) atTop (𝓝 (inner ℝ v y))) :
    ∀ᵐ t ∂μ, (u t, v t) ∈ B := by
  have hlim (w c : Lp H 2 μ) (hp : ∀ᵐ t ∂μ, (w t, c t) ∈ B) :
      0 ≤ inner ℝ (v - c) (u - w) := by
    have hac : ∀ y, Tendsto (fun n => inner ℝ (a n - c) y) atTop (𝓝 (inner ℝ (v - c) y)) := by
      intro y
      simp only [inner_sub_left]
      exact (ha y).sub tendsto_const_nhds
    apply ge_of_tendsto (inner_limit hac (hz.sub (tendsto_const_nhds (x := w))))
    apply Eventually.of_forall
    intro n
    rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [hg n, hp, Lp.coeFn_sub (a n) c, Lp.coeFn_sub (z n) w] with t ht hw h₁ h₂
    rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply]
    exact hm.1 ht hw
  obtain ⟨w,hw⟩ := testPair (maximalMonotone_iff_mAccretive.mp hm) (u + v)
  have h := hlim w _ hw
  rw [show v - (u + v - w) = -(u - w) by abel, inner_neg_left, neg_nonneg] at h
  have he := sub_eq_zero.mp (inner_self_eq_zero.mp (le_antisymm h real_inner_self_nonneg))
  subst w
  rwa [add_sub_cancel_left] at hw

end FourVolumeAnalysis.AN09
