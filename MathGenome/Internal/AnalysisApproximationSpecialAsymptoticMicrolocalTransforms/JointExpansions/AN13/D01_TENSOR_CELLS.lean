import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D01_TENSOR_CELLS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.GridFacts

open MeasureTheory Filter
open scoped ENNReal Topology
namespace JointExpansions.AN13.Grid
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma cellError (q : Cube d) (f : Point d → E) (x : Point d)
    (hc : ContinuousOn f (omega d)) (B : ℝ)
    (hb : ∀ y ∈ box q, ‖f x - f y‖ ≤ B) :
    ‖f x - cubeAverage q f‖ ≤ B := by
  obtain ⟨hm,hv,_⟩ := boxGeometry q
  have ht : volume (box q) < ∞ := by rw [hv]; exact ENNReal.ofReal_lt_top
  have hp : 0 < volume.real (box q) := by
    rw [measureReal_def, hv, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hi : Integrable (fun _ : Point d => f x) (volume.restrict (box q)) :=
    integrableOn_const ht.ne
  have hdiff : Integrable (fun y => f x - f y) (volume.restrict (box q)) := by
    apply Integrable.mono' (g := fun _ => B) (integrableOn_const ht.ne)
      (hi.aestronglyMeasurable.sub ((hc.mono (box_subset_omega q)).aestronglyMeasurable hm))
    exact (ae_restrict_mem hm).mono hb
  have hf : Integrable f (volume.restrict (box q)) := by
    exact (hi.sub hdiff).congr (Eventually.of_forall fun y => sub_sub_cancel (f x) (f y))
  have h := norm_setIntegral_le_of_norm_le_const (f := fun y => f x - f y) ht hb
  rw [integral_sub hi hf, setIntegral_const] at h
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← Real.norm_of_nonneg hp.le, ← norm_smul, smul_sub, cubeAverage,
    Real.norm_of_nonneg hp.le, smul_inv_smul₀ hp.ne', mul_comm]
  exact h

private lemma boundedDomain (d : ℕ) : Bornology.IsBounded (omega d) := by
  refine Metric.isBounded_iff.mpr ⟨Real.sqrt (∑ _ : Fin d, (1 : ℝ)^2), ?_⟩
  intro x hx y hy
  rw [EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_pow_left₀ dist_nonneg
  rw [Real.dist_eq, abs_le]
  have a := hx i
  have b := hy i
  simp only [Set.mem_Ico] at a b
  constructor <;> linarith

private lemma budget (hd : 0 < d) (n : ℕ) (hn : 0 < n) (s : ℝ) (hs : 0 < s) :
    ∃ J : ℕ, 2^(J*d) ≤ n ∧
      (2 : ℝ)^(-(J : ℝ)*s) ≤ (2 : ℝ)^s * (n : ℝ)^(-s/d) := by
  let J := Nat.log (2^d) n
  refine ⟨J, by rw [Nat.mul_comm, pow_mul]; exact Nat.pow_log_le_self _ hn.ne', ?_⟩
  have hd' : (0:ℝ) < d := by positivity
  have hn' : (n : ℝ) ≤ (2 : ℝ)^(d*(J+1)) := by
    rw [pow_mul]
    exact_mod_cast (Nat.lt_pow_succ_log_self (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hd.ne') n).le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) hn'
      (div_nonpos_of_nonpos_of_nonneg (by linarith : -s ≤ 0) hd'.le)) (by positivity))
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 1
  push_cast
  field_simp
  ring

theorem tensorCells : Expected.tensorCells := by
  classical
  intro d hd E _ _ _ f s L hs _ hf
  have hL : 0 ≤ L := by
    let y : Point d := WithLp.toLp 2 (fun _ => (1/2 : ℝ))
    have hy : y ∈ omega d := by intro i; norm_num [y]
    have hz : (0 : Point d) ∈ omega d := by intro i; simp
    have hne : (0 : Point d) ≠ y := by
      intro h
      have := congrArg (fun z : Point d => z ⟨0,hd⟩) h
      norm_num [y] at this
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hf _ hz _ hy))
      (Real.rpow_pos_of_pos (dist_pos.mpr hne) _)
  have hc : ContinuousOn f (omega d) := by
    intro x hx
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (g := fun y => L * dist y x ^ s) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [dist_eq_norm]
      exact hf y hy x hx
    · have h : Continuous (fun y => L * dist y x ^ s) :=
        continuous_const.mul ((continuous_id.dist continuous_const).rpow_const
          (fun _ => Or.inr hs.le))
      simpa [ContinuousWithinAt, Real.zero_rpow hs.ne'] using h.continuousWithinAt (x := x) (s := omega d)
  have hr : box (root d) = omega d := by ext; simp [box, root, omega]
  have hm : MeasurableSet (omega d) := hr ▸ (boxGeometry (root d)).1
  have hv : domainMeasure d Set.univ = 1 := by
    rw [domainMeasure, Measure.restrict_apply_univ, ← hr, (boxGeometry _).2.1]
    simp [root]
  have level (J : ℕ) (p : ℝ≥0∞) :
      eLpNorm (f - gridAverage J f) p (domainMeasure d) ≤
        ENNReal.ofReal ((d : ℝ) ^ (s/2) * L * (2 : ℝ) ^ (-(J : ℝ)*s)) := by
    have hg : StronglyMeasurable (gridAverage J f) :=
      Finset.stronglyMeasurable_fun_sum (fullGrid d J)
        (f := fun q => (box q).indicator (fun _ => cubeAverage q f))
        (fun q _ => stronglyMeasurable_const.indicator (boxGeometry q).1)
    have ha : AEStronglyMeasurable (f - gridAverage J f) (domainMeasure d) :=
      (hc.aestronglyMeasurable hm).sub hg.aestronglyMeasurable
    refine (eLpNorm_le_of_ae_bound ha (C := (d : ℝ) ^ (s/2) * L *
      (2 : ℝ) ^ (-(J : ℝ)*s)) ?_).trans (by simp [hv])
    filter_upwards [ae_restrict_mem (μ := volume) hm] with x hx
    obtain ⟨q,hq,hxq⟩ := ((gridPartition d J).2.1 x).mp hx
    have hl : q.level = J := by obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hq; rfl
    have he : gridAverage J f x = cubeAverage q f := by
      unfold gridAverage cellAverages
      rw [Finset.sum_eq_single_of_mem q hq, Set.indicator_of_mem hxq]
      intro r hr' hne
      exact Set.indicator_of_notMem
        (fun h => Set.disjoint_left.mp ((gridPartition d J).2.2 hr' hq hne) h hxq) _
    rw [Pi.sub_apply, he]
    apply cellError q f x hc
    intro y hy
    have hdist := (Metric.dist_le_diam_of_mem ((boundedDomain d).subset (box_subset_omega q))
      hxq hy).trans (boxGeometry q).2.2
    rw [hl] at hdist
    refine (hf x hx y (box_subset_omega q hy)).trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist hs.le) hL).trans_eq ?_)
    rw [Real.div_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      neg_mul, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), show 1 / 2 * s = s / 2 by ring]
    ring
  refine ⟨fun J => ⟨(gridPartition d J).1, fun p _ => level J p⟩, ?_⟩
  intro n hn
  obtain ⟨J,hJ,h⟩ := budget hd n hn s hs
  refine ⟨J, (gridPartition d J).1.trans_le hJ, fun p _ => (level J p).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc (_ * L)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end JointExpansions.AN13.Grid
