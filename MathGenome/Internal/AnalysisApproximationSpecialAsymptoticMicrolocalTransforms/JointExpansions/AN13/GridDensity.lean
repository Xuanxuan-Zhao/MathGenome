import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.GridDensity
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.GridFacts
import Mathlib.MeasureTheory.Function.ContinuousMapDense

open MeasureTheory Filter
namespace JointExpansions.AN13.Grid

private theorem boundedBox {d : ℕ} (q : Cube d) : Bornology.IsBounded (box q) := by
  refine Metric.isBounded_iff.mpr ⟨Real.sqrt (∑ _ : Fin d, (1 : ℝ)^2), ?_⟩
  intro x hx y hy
  rw [EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_pow_left₀ dist_nonneg
  rw [Real.dist_eq, abs_le]
  obtain ⟨a,b⟩ := box_subset_omega q hx i
  obtain ⟨c,e⟩ := box_subset_omega q hy i
  constructor <;> linarith

theorem gridDensity (d : ℕ) (𝕜 : Type) [RCLike 𝕜] :
    Dense (⋃ J : ℕ, levelSteps d J 𝕜) := by
  classical
  have hr : box (root d) = omega d := by ext; simp [box, root, omega]
  let _ : IsProbabilityMeasure (domainMeasure d) := by
    constructor
    rw [domainMeasure, Measure.restrict_apply_univ, ← hr, (boxGeometry _).2.1]
    simp [root]
  have hΩ : ∀ᵐ x ∂domainMeasure d, x ∈ omega d :=
    ae_restrict_mem (hr ▸ (boxGeometry (root d)).1)
  rw [Metric.dense_iff]
  intro f ε hε
  have he : 0 < ε / 3 := by positivity
  obtain ⟨g, hgc, hfg, hg, hgm⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_pos.mpr he).ne'
  have hdist : dist f (hgm.toLp g) ≤ ε / 3 := by
    rw [Lp.dist_def, eLpNorm_congr_ae
      ((EventuallyEq.refl _ (⇑f)).sub hgm.coeFn_toLp)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfg).trans_eq
      (ENNReal.toReal_ofReal he.le)
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (hgc.uniformContinuous_of_continuous hg) _ he
  obtain ⟨J,hJ⟩ := ((tendsto_const_nhds (x := Real.sqrt d)).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).eventually
      (gt_mem_nhds hδ) |>.exists
  have hne (q : Cube d) : (box q).Nonempty := by
    by_contra h
    have hv := (boxGeometry q).2.1
    rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hv
    exact (ne_of_gt (by positivity : 0 < ENNReal.ofReal (1 / (2 : ℝ) ^ (q.level * d)))) hv.symm
  let c := fun q => g (hne q).choose
  let s := fun x => ∑ q ∈ fullGrid d J, (box q).indicator (fun _ => c q) x
  have hs : MemLp s 2 (domainMeasure d) :=
    memLp_finsetSum _ (f := fun q => (box q).indicator (fun _ => c q))
      fun q _ => (memLp_const _).indicator (boxGeometry q).1.nullMeasurableSet
  have hstep : ∀ᵐ x ∂domainMeasure d, ∀ q ∈ fullGrid d J,
      x ∈ box q → hs.toLp s x = c q := by
    filter_upwards [hs.coeFn_toLp] with x hx q hq h
    rw [hx]
    unfold s
    rw [Finset.sum_eq_single_of_mem q hq, Set.indicator_of_mem h]
    intro r hr' hn
    exact Set.indicator_of_notMem
      (fun hxr => Set.disjoint_left.mp ((gridPartition d J).2.2 hr' hq hn) hxr h) _
  refine ⟨hs.toLp s, ?_, Set.mem_iUnion.mpr ⟨J, c, hstep⟩⟩
  have hb : ∀ᵐ x ∂domainMeasure d, ‖(hs.toLp s - hgm.toLp g) x‖ ≤ ε / 3 := by
    filter_upwards [Lp.coeFn_sub (hs.toLp s) (hgm.toLp g), hstep, hgm.coeFn_toLp, hΩ]
      with x hsub hx hgx hxΩ
    obtain ⟨q,hq,h⟩ := ((gridPartition d J).2.1 x).mp hxΩ
    rw [hsub, Pi.sub_apply, hx q hq h, hgx, ← dist_eq_norm]
    apply le_of_lt
    apply hu
    have hl : q.level = J := by
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hq
      rfl
    exact lt_of_le_of_lt ((Metric.dist_le_diam_of_mem (boundedBox q)
      (hne q).choose_spec h).trans (boxGeometry q).2.2) (by rw [hl]; exact hJ)
  have hh := Lp.norm_le_of_ae_bound he.le hb
  simp [measureUnivNNReal] at hh
  rw [Metric.mem_ball, dist_comm]
  apply lt_of_le_of_lt (dist_triangle f (hgm.toLp g) _)
  rw [dist_comm (hgm.toLp g), dist_eq_norm (hs.toLp s)]
  linarith

end JointExpansions.AN13.Grid
