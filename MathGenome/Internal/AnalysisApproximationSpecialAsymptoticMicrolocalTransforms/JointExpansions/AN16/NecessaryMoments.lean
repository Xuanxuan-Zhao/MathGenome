import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.NecessaryMoments
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.MomentConditions
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_01

noncomputable section
open JointExpansions.AN19 MeasureTheory Metric
open scoped RealInnerProductSpace
namespace JointExpansions.AN16.NecessaryMoments
variable {n : ℕ}

private theorem weighted (f : SchwartzMap (E n) ℂ) (j : ℕ) (u : E n) :
    Integrable (fun x => (dot x u : ℂ) ^ j * f x) (euclideanVolume n) := by
  let L := Complex.ofRealCLM.comp (innerSL ℝ u)
  have h := (SchwartzMap.smulLeftCLM ℂ (⇑L ^ j) f).integrable
    (μ := (volume : Measure (E n)))
  rw [SchwartzMap.smulLeftCLM_apply (L.hasTemperateGrowth.pow j)] at h
  have he (x : E n) : (dot x u : ℂ) = L x := congrArg Complex.ofReal (real_inner_comm u x)
  simp only [he]
  exact h

-- Expand one factor at a time, absorbing each coordinate of x into the input.
theorem polynomial : Expected.polynomial := by
  intro n f j
  induction j generalizing f with
  | zero =>
    refine ⟨MvPolynomial.C (∫ x, f x ∂euclideanVolume n),
      MvPolynomial.isHomogeneous_C _ _, fun u => ?_⟩
    simp
  | succ j ih =>
    let L (i : Fin n) : E n →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin n => ℝ) i)
    let g (i : Fin n) := SchwartzMap.smulLeftCLM ℂ (L i) f
    have hg (i : Fin n) (x : E n) : g i x = (x i : ℂ) * f x :=
      SchwartzMap.smulLeftCLM_apply_apply (L i).hasTemperateGrowth f x
    choose p hp he using fun i => ih (g i)
    refine ⟨∑ i, p i * MvPolynomial.X i, MvPolynomial.IsHomogeneous.sum _ _ _
      (fun i _ => (hp i).mul (MvPolynomial.isHomogeneous_X _ _)), fun u => ?_⟩
    let H (i : Fin n) (x : E n) := (dot x u : ℂ) ^ j * g i x * (u i : ℂ)
    have expand (x : E n) : (dot x u : ℂ) ^ (j + 1) * f x = ∑ i, H i x := by
      have hd : (dot x u : ℂ) = ∑ i, (u i : ℂ) * (x i : ℂ) := by
        simp [dot, PiLp.inner_apply]
      rw [pow_succ, hd, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      unfold H
      rw [hg, hd]
      ring
    simp only [expand, map_sum, map_mul, MvPolynomial.eval_X]
    rw [integral_finsetSum _ (f := H) (fun i _ => (weighted (g i) j u).mul_const _)]
    apply Finset.sum_congr rfl
    intro i _
    unfold H
    rw [integral_mul_const, ← he i u]

private theorem projection (v : Direction n) (s : ℝ) (y : perp v) :
    dot (s • v.val + y.val) v.val = s := by
  unfold dot
  rw [real_inner_comm, inner_add_right, real_inner_smul_right,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
  simp

theorem moment : Expected.moment := by
  intro n f j v
  have h := (FiberVolume.directionSplit v).1
  have hw := weighted f j v.val
  unfold offsetVolume subspaceVolume at h
  have hi := h.integrable_comp_of_integrable hw
  simp only [Function.comp_def] at hi
  have hm := hw.aestronglyMeasurable
  rw [← h.map_eq] at hm ⊢
  rw [integral_map h.measurable.aemeasurable hm, integral_prod _ hi]
  simp only [projection, R, offsetVolume, subspaceVolume,
    integral_const_mul]

theorem necessary : Expected.necessary := by
  intro n hn f
  refine ⟨C05_01.hyperplaneSymmetry hn f, fun j => ⟨_, polynomial f j, moment f j⟩⟩

theorem compact : Expected.compact := by
  intro n f hf
  obtain ⟨r, hr⟩ := hf.isCompact.isBounded.subset_closedBall 0
  refine ⟨max 0 r, le_max_left _ _, fun v s hs => ?_⟩
  have hz (y : perp v) : f (s • v.val + y.val) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    have hb := mem_closedBall_zero_iff.mp (hr hx)
    have hu := abs_real_inner_le_norm (s • v.val + y.val) v.val
    change |dot (s • v.val + y.val) v.val| ≤ _ at hu
    rw [projection, norm_eq_of_mem_sphere, mul_one] at hu
    exact (not_le_of_gt hs) ((hu.trans hb).trans (le_max_right _ _))
  simp [R, hz]

end JointExpansions.AN16.NecessaryMoments
