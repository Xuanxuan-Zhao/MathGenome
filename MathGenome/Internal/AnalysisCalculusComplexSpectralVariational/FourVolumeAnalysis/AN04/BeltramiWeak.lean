import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.BeltramiWeak
import Mathlib.Analysis.Calculus.ParametricIntegral
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D05_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.BeltramiFixedPoint
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
open MeasureTheory Filter Topology Complex Metric Asymptotics
namespace FourVolumeAnalysis.AN04
namespace BeltramiWeak

private lemma local_cont {g : ℂ → ℂ} (hg : Continuous g) :
    LocallyL2On Set.univ g := by
  intro K hK _
  exact (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2
    ((hg.norm.pow 2).continuousOn.integrableOn_compact hK)

private lemma test_int {g φ : ℂ → ℂ} (hg : LocallyL2On Set.univ g)
    (hd : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun z => g z * φ z) volume := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
  · exact (hg _ hc.isCompact (Set.subset_univ _)).integrable_mul
      (show MemLp φ 2 _ from hd.memLp_of_hasCompactSupport hc)
  · intro z hz
    by_contra hn
    exact hz (by simp [image_eq_zero_of_notMem_tsupport hn])

private lemma directional (h : PlaneL2) (R : ℝ)
    (hs : ∀ᵐ z ∂volume, z ∉ closedBall (0 : ℂ) R → h z = 0)
    (v a b : ℂ) (e : ∀ φ z, fderiv ℝ φ z v = a * wirtinger φ z + b * dbar φ z)
    (φ : ℂ → ℂ) (ht : IsPlaneTest Set.univ φ) :
    planePairing Set.univ (fun z => v + (a * beurling h z + b * h z)) φ =
      -planePairing Set.univ (fun z => z + cauchyPotential h z)
        (fun z => fderiv ℝ φ z v) := by
  obtain ⟨hv, hd, hw⟩ := cauchyPotentialWeak h (Lp.memLp h)
    ⟨_, isCompact_closedBall 0 R, hs⟩
  have eq : (Lp.memLp h).toLp _ = h := Lp.ext (Lp.memLp h).coeFn_toLp
  rw [eq] at hw
  have E := hw.2 φ ht
  have D := hd.2 φ ht
  have dc (u : ℂ) : Continuous (fun z => fderiv ℝ φ z u) :=
    (ht.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have di := test_int (local_cont continuous_id) (dc v) (ht.2.1.fderiv_apply ℝ v)
  have dv := test_int hv (dc v) (ht.2.1.fderiv_apply ℝ v)
  have cv := test_int (local_cont (continuous_const (y := v))) ht.1.continuous ht.2.1
  have ib := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := @id ℂ) (g := φ) (v := v) (by simpa using cv) di
    (test_int (local_cont continuous_id) ht.1.continuous ht.2.1)
    (fun _ _ => differentiableAt_id) (fun z _ => ht.1.differentiable (by simp) z)
  have hi := (ht.2.1.fderiv_apply ℝ I).comp_left (g := fun x : ℂ => I * x) (mul_zero _)
  have iW := test_int hv (((dc 1).sub ((continuous_const (y := I)).mul (dc I))).div_const (2 : ℂ))
    (((ht.2.1.fderiv_apply ℝ 1).sub hi).comp_left (g := fun x : ℂ => x / 2) (zero_div _))
  have iD := test_int hv (((dc 1).add ((continuous_const (y := I)).mul (dc I))).div_const (2 : ℂ))
    (((ht.2.1.fderiv_apply ℝ 1).add hi).comp_left (g := fun x : ℂ => x / 2) (zero_div _))
  change Integrable (fun z => cauchyPotential h z * wirtinger φ z) volume at iW
  change Integrable (fun z => cauchyPotential h z * dbar φ z) volume at iD
  have iB := (Lp.memLp (beurling h)).integrable_mul
    (show MemLp φ 2 volume from ht.1.continuous.memLp_of_hasCompactSupport ht.2.1)
  have ih := (Lp.memLp h).integrable_mul
    (show MemLp φ 2 volume from ht.1.continuous.memLp_of_hasCompactSupport ht.2.1)
  simp only [testDerivative, planePairing, setIntegral_univ, id_eq, fderiv_id,
    ContinuousLinearMap.id_apply] at E D ib ⊢
  simp only [add_mul, mul_assoc]
  erw [integral_add cv ((iB.const_mul a).add (ih.const_mul b)),
    integral_add (iB.const_mul a) (ih.const_mul b), integral_const_mul a,
    integral_const_mul b, integral_add di dv, ib, E, D]
  have he (z : ℂ) : cauchyPotential h z * fderiv ℝ φ z v =
      a * (cauchyPotential h z * wirtinger φ z) + b * (cauchyPotential h z * dbar φ z) := by
    rw [e]; ring
  simp_rw [he]
  erw [integral_add (iW.const_mul a) (iD.const_mul b), integral_const_mul a, integral_const_mul b]
  ring

private lemma exterior (g : ℂ → ℂ) (hg : Integrable g volume) (R : ℝ)
    (hs : ∀ᵐ w ∂volume, w ∉ closedBall (0 : ℂ) R → g w = 0) :
    let F := fun z w : ℂ => (z - w)⁻¹ * g w
    (∀ z ∉ closedBall (0 : ℂ) R, Integrable (F z) volume) ∧
    DifferentiableOn ℂ (fun z => ∫ w, F z w) (closedBall (0 : ℂ) R)ᶜ ∧
    (fun z => ∫ w, F z w) =O[cocompact ℂ] (fun z : ℂ => ‖z‖⁻¹) := by
  intro F
  have hm (z : ℂ) : AEStronglyMeasurable (F z) volume :=
    (measurable_const.sub measurable_id).inv.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have sep {z w : ℂ} (hw : w ∈ closedBall (0 : ℂ) R) : ‖z‖ - R ≤ ‖z - w‖ := by
    rw [mem_closedBall, dist_zero_right] at hw
    exact le_trans (sub_le_sub_left hw _) (norm_sub_norm_le _ _)
  have bound (z : ℂ) (d : ℝ) (hd : 0 < d) (hz : d ≤ ‖z‖ - R) :
      ∀ᵐ w ∂volume, ‖F z w‖ ≤ d⁻¹ * ‖g w‖ := by
    filter_upwards [hs] with w hw
    by_cases h : w ∈ closedBall (0 : ℂ) R
    · unfold F
      rw [norm_mul, norm_inv]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hd (hz.trans (sep h))
        |> fun e => by simpa [one_div] using e) (norm_nonneg _)
    · simp [F, hw h]
  have hi (z : ℂ) (hz : z ∉ closedBall (0 : ℂ) R) : Integrable (F z) volume := by
    simp only [mem_closedBall, dist_zero_right, not_le] at hz
    exact (hg.norm.const_mul _).mono' (hm z) (bound z _ (sub_pos.mpr hz) le_rfl)
  refine ⟨hi, ?_, ?_⟩
  · intro z hz
    have h0 := hi z hz
    change z ∉ closedBall (0 : ℂ) R at hz
    simp only [mem_closedBall, dist_zero_right, not_le] at hz
    let d := (‖z‖ - R) / 2
    have hd : 0 < d := by unfold d; linarith
    let S := {x : ℂ | R + d < ‖x‖}
    have hS : S ∈ 𝓝 z := (isOpen_lt continuous_const continuous_norm).mem_nhds
      (show R + d < ‖z‖ by unfold d; linarith)
    let G := fun x w : ℂ => (-1 / (x - w)^2) * g w
    have gm : AEStronglyMeasurable (G z) volume :=
      (measurable_const.div ((measurable_const.sub measurable_id).pow_const 2)).aestronglyMeasurable.mul
        hg.aestronglyMeasurable
    have lower {x w : ℂ} (hx : x ∈ S) (hw : w ∈ closedBall (0 : ℂ) R) : d ≤ ‖x-w‖ :=
      (le_of_lt (lt_sub_iff_add_lt'.mpr hx)).trans (sep hw)
    suffices HasDerivAt (fun x => ∫ w, F x w) (∫ w, G z w) z from
      this.differentiableAt.differentiableWithinAt
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS
      (Eventually.of_forall hm) h0 (F' := G) gm ?_ (hg.norm.const_mul (1 / d^2)) ?_).2
    · filter_upwards [hs] with w hw
      intro x hx
      by_cases h : w ∈ closedBall (0 : ℂ) R
      · dsimp [G]
        rw [norm_mul, norm_div, norm_neg, norm_one, norm_pow]
        exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ hd.le (lower hx h) 2)) (norm_nonneg _)
      · simp [G, hw h]
    · filter_upwards [hs] with w hw
      intro x hx
      by_cases h : w ∈ closedBall (0 : ℂ) R
      · exact (((hasDerivAt_id' x).sub_const w).fun_inv
          (norm_pos_iff.mp (hd.trans_le (lower hx h)))).mul_const (g w)
      · simpa [F, G, hw h] using (hasDerivAt_const x (0 : ℂ))
  · apply isBigO_iff.mpr
    refine ⟨2 * ∫ w, ‖g w‖, ?_⟩
    filter_upwards [tendsto_norm_cocompact_atTop.eventually
      (eventually_gt_atTop (max 0 (2*R)))] with z hz
    obtain ⟨hz0, hzR⟩ := max_lt_iff.mp hz
    have hb := bound z (‖z‖/2) (by positivity) (by linarith)
    apply (norm_integral_le_of_norm_le (hg.norm.const_mul _) hb).trans
    rw [integral_const_mul, Real.norm_of_nonneg (by positivity), inv_div, div_eq_mul_inv]
    exact le_of_eq (by ring)

end BeltramiWeak
open BeltramiWeak

theorem beltramiWeak : Expected.beltramiWeak := by
  intro μ R h he hs f
  let P := fun v a b z : ℂ => v + (a * beurling h z + b * h z)
  let p := P 1 1 1
  let q := P I I (-I)
  have lp (v a b : ℂ) : LocallyL2On Set.univ (P v a b) := by
    intro K hK hsub
    exact (local_cont (continuous_const (y := v)) K hK hsub).add
      ((((Lp.memLp (beurling h)).const_mul a).add ((Lp.memLp h).const_mul b)).restrict K)
  have A (z : ℂ) : weakWirtinger p q z = 1 + beurling h z := by
    simp only [weakWirtinger, p, q, P, mul_add, ← mul_assoc, I_mul_I, mul_neg]
    ring
  have B (z : ℂ) : weakDbar p q z = h z := by
    simp only [weakDbar, p, q, P, mul_add, ← mul_assoc, I_mul_I, mul_neg]
    ring
  refine ⟨⟨p, q, ⟨isOpen_univ, ?_, lp _ _ _, lp _ _ _, ?_⟩, A, B, ?_⟩, ?_⟩
  · intro K hK hsub
    have hv := (cauchyPotentialWeak h (Lp.memLp h) ⟨_, isCompact_closedBall 0 R, hs⟩).1
    exact (local_cont continuous_id K hK hsub).add (hv K hK hsub)
  · intro φ ht
    refine ⟨directional h R hs 1 1 1 ?_ φ ht, directional h R hs I I (-I) ?_ φ ht⟩
    · intro ψ z
      unfold wirtinger dbar
      ring
    · intro ψ z
      unfold wirtinger dbar
      linear_combination (fderiv ℝ ψ z I) * I_sq
  · simpa only [A, B] using he
  · have hi : Integrable (⇑h) volume := by
      have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
      have ht : IntegrableOn (⇑h) (closedBall (0 : ℂ) R) volume :=
        ((Lp.memLp h).restrict _).integrable (by norm_num)
      apply ((integrable_indicator_iff measurableSet_closedBall).mpr ht).congr
      filter_upwards [hs] with w hw
      by_cases hmem : w ∈ closedBall (0 : ℂ) R
      · exact Set.indicator_of_mem hmem _
      · rw [Set.indicator_of_notMem hmem, hw hmem]
    let g := fun w => (Real.pi : ℂ)⁻¹ * h w
    have sg : ∀ᵐ w ∂volume, w ∉ closedBall (0 : ℂ) R → g w = 0 := by
      filter_upwards [hs] with w hw using fun hn => by simp [g, hw hn]
    obtain ⟨hint, hd, ho⟩ := exterior g (hi.const_mul _) R sg
    have E (z w : ℂ) : cauchyKernel (z - w) * h w = (z - w)⁻¹ * g w := by
      simp only [cauchyKernel, g, one_div, mul_inv_rev, mul_assoc]
    simp only [f, cauchyPotential, E, add_sub_cancel_left]
    exact ⟨hint, differentiableOn_id.add hd, ho⟩

end FourVolumeAnalysis.AN04
