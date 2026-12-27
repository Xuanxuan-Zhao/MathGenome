import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.EntropyDissipation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D01_LOG_SOBOLEV

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace JointAnalysis.AN08
open private ouInt ouCont z from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.OUFlow
open private cd_cont from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.GaussianByParts
open private scaledFlowBound from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.EntropyDissipation
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

private lemma weighted {α : Type} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    (hw : Integrable (fun x => v x ^ 2 / u x) μ)
    (hp : ∀ x, 0 < u x) (hm : 0 < ∫ x, u x ∂μ) :
    (∫ x, v x ∂μ)^2 / (∫ x, u x ∂μ) ≤ ∫ x, v x ^ 2 / u x ∂μ := by
  let r := (∫ x, v x ∂μ) / (∫ x, u x ∂μ)
  have H := integral_mono ((hv.const_mul (2*r)).sub (hu.const_mul (r^2))) hw
    (show (fun x => 2*r * v x - r^2 * u x) ≤ (fun x => v x ^ 2 / u x) from by
      intro x
      apply (le_div_iff₀ (hp x)).2
      nlinarith [sq_nonneg (v x - r * u x)])
  change (∫ x, 2*r * v x - r^2 * u x ∂μ) ≤ _ at H
  rw [integral_sub (hv.const_mul _) (hu.const_mul _), integral_const_mul,
    integral_const_mul] at H
  refine le_trans (le_of_eq ?_) H
  unfold r
  field_simp
  ring

private def energy (h : E n → ℝ) (x : E n) :=
  (∑ i, coordD i h x ^ 2) / h x

private lemma energyData {h : E n → ℝ} (hh : ContDiff ℝ 2 h) {l C : ℝ}
    (hl : 0 < l) (b : ∀ x, l ≤ h x) (d : ∀ x, ‖fderiv ℝ h x‖ ≤ C) :
    Continuous (energy h) ∧ ∀ x, ‖energy h x‖ ≤ (∑ _i : Fin n, C^2) / l := by
  have hp x := hl.trans_le (b x)
  constructor
  · exact (continuous_finsetSum _ fun i _ =>
      (cd_cont (hh.of_le (by norm_num)) i).pow 2).div hh.continuous fun x => (hp x).ne'
  intro x
  unfold energy
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Finset.sum_nonneg
    fun i _ => sq_nonneg _) (hp x).le)]
  refine div_le_div₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ hl (b x)
  apply Finset.sum_le_sum
  intro i _
  have hle : ‖coordD i h x‖ ≤ C := by
    refine ((fderiv ℝ h x).le_opNorm (EuclideanSpace.single i 1)).trans ?_
    simpa using d x
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hle 2

private lemma pointwiseEnergy {h : E n → ℝ} (hh : ContDiff ℝ 2 h) {l C : ℝ}
    (hl : 0 < l) (b : ∀ x, l ≤ h x) (hb : ∀ x, ‖h x‖ ≤ C)
    (d : ∀ x, ‖fderiv ℝ h x‖ ≤ C) (t : ℝ)
    (grad : fderiv ℝ (ouFlow t h) = Real.exp (-t) • ouFlow t (fderiv ℝ h))
    (x : E n) (hm : 0 < ouFlow t h x) :
    energy (ouFlow t h) x ≤ Real.exp (-t)^2 * ouFlow t (energy h) x := by
  let μ := stdGaussian (E n)
  let u := fun g => h (z t x g)
  let v := fun i g => coordD i h (z t x g)
  have hu : Integrable u μ := ouInt t x hh.continuous hb
  have hp (g) : 0 < u g := hl.trans_le (b _)
  have D := ouInt t x (hh.continuous_fderiv (by norm_num)) d
  have hv (i) : Integrable (v i) μ :=
    D.apply_continuousLinearMap (EuclideanSpace.single i 1)
  obtain ⟨ec,eb⟩ := energyData hh hl b d
  have hw (i) : Integrable (fun g => v i g ^ 2 / u g) μ := by
    refine (ouInt t x ec eb).mono' (((hv i).aemeasurable.pow_const 2).div
      hu.aemeasurable).aestronglyMeasurable (.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hp g).le)]
    exact div_le_div_of_nonneg_right (Finset.single_le_sum
      (f := fun j => v j g ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)) (hp g).le
  have first (i) : coordD i (ouFlow t h) x =
      Real.exp (-t) * ∫ g, v i g ∂μ := by
    unfold coordD
    rw [grad, Pi.smul_apply, smul_apply]
    exact congrArg (fun r => Real.exp (-t) * r)
      (ContinuousLinearMap.integral_apply D (EuclideanSpace.single i 1))
  have eq : ouFlow t (energy h) x = ∑ i, ∫ g, v i g ^ 2 / u g ∂μ := by
    unfold ouFlow energy
    simp_rw [Finset.sum_div]
    exact integral_finsetSum _ (fun i _ => hw i)
  rw [eq, Finset.mul_sum]
  unfold energy
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  rw [first, mul_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (weighted hu (hv i) (hw i) hp hm) (sq_nonneg _)

private lemma decay {h : E n → ℝ} (hh : ContDiff ℝ 2 h) {l C : ℝ}
    (hl : 0 < l) (bounds : ∀ x, l ≤ h x ∧ h x ≤ C)
    (d : ∀ x, ‖fderiv ℝ h x‖ ≤ C) (dd : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ C)
    (t : ℝ) (ht : 0 < t) :
    (∫ x, energy (ouFlow t h) x ∂stdGaussian (E n)) ≤
      Real.exp (-t)^2 * ∫ x, energy h x ∂stdGaussian (E n) := by
  have b x := (bounds x).1
  have hb (x) : ‖h x‖ ≤ C := by
    rw [Real.norm_eq_abs, abs_of_pos (hl.trans_le (b x))]
    exact (bounds x).2
  obtain ⟨hc,grad,_⟩ := ouFlow_spatial t h hh C hb d dd
  have low x := (ouFlow_bounds t h hh.continuous l C bounds x).1
  have db : ∀ x, ‖fderiv ℝ (ouFlow t h) x‖ ≤ C := by
    rw [grad]
    apply scaledFlowBound d
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr ht.le
  obtain ⟨fc,fb⟩ := energyData hc hl low db
  obtain ⟨ec,eb⟩ := energyData hh hl b d
  rw [← ouFlow_invariant t ht.le (energy h) ec ⟨_,eb⟩, ← integral_const_mul]
  refine integral_mono (Integrable.of_bound fc.aestronglyMeasurable _ (.of_forall fb))
    (Integrable.const_mul ?_ _) fun x =>
      pointwiseEnergy hh hl b hb d t grad x (hl.trans_le (low x))
  refine Integrable.of_bound (ouCont t ec eb).aestronglyMeasurable ((∑ _i : Fin n, C^2) / l) (.of_forall fun x => ?_)
  simpa using scaledFlowBound eb t 1 (by simp) x

private lemma endpointBound {S J : ℝ → ℝ} {A B I : ℝ}
    (s0 : Tendsto S (𝓝[>] 0) (𝓝 A)) (sTop : Tendsto S atTop (𝓝 B))
    (ds : ∀ t, 0 < t → HasDerivAt S (-J t) t)
    (dj : ∀ t, 0 < t → J t ≤ Real.exp (-t)^2 * I) :
    A - B ≤ 1 / 2 * I := by
  let F := fun t => S t - Real.exp (-t)^2 * (I / 2)
  have df (t : ℝ) (ht : 0 < t) :
      HasDerivAt F (-J t + Real.exp (-t)^2 * I) t := by
    convert (ds t ht).sub ((((hasDerivAt_id' t).neg.exp).pow 2).mul_const (I / 2)) using 1
    norm_num
    ring
  have mono : MonotoneOn F (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun t ht => (df t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (df t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have h : 0 < t := interior_subset ht
      rw [(df t h).deriv]
      linarith [dj t h]
  have e0 : Tendsto (fun t : ℝ => Real.exp (-t)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (continuous_neg.rexp.continuousWithinAt (x := (0 : ℝ))
      (s := Set.Ioi 0)).tendsto
  have f0 : Tendsto F (𝓝[>] 0) (𝓝 (A - I / 2)) := by
    simpa [F] using s0.sub ((e0.pow 2).mul_const (I / 2))
  have fTop : Tendsto F atTop (𝓝 B) := by
    simpa [F] using sTop.sub ((Real.tendsto_exp_neg_atTop_nhds_zero.pow 2).mul_const (I / 2))
  have h : A - I / 2 ≤ B := by
    apply le_of_tendsto f0
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply ge_of_tendsto fTop
    filter_upwards [eventually_ge_atTop t] with r hr
    exact mono ht (lt_of_lt_of_le ht hr) hr
  linarith

theorem gaussianLogSobolev : Specs.gaussianLogSobolev := by
  intro n h hh l C hl bounds d dd
  obtain ⟨s0,sTop,ds⟩ := entropyDissipation h hh l C hl bounds d dd
  exact endpointBound (J := fun t => ∫ x, energy (ouFlow t h) x ∂stdGaussian (E n))
    s0 sTop ds (decay hh hl bounds d dd)

end JointAnalysis.AN08
