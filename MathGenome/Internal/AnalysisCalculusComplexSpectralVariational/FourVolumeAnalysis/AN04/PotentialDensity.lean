import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.PotentialDensity
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.PotentialBound
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal
namespace FourVolumeAnalysis.AN04.PotentialDensity

theorem smooth_disk_density : Expected.smooth_disk_density := by
  intro h a r hh hs
  let χ : ContDiffBump a := ⟨|r| + 1, |r| + 2, by positivity, by linarith⟩
  have hr : r ≤ χ.rIn := by
    change r ≤ |r| + 1
    linarith [le_abs_self r]
  obtain ⟨ε, _, hε, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose g _ hg he using fun n =>
    hh.exist_eLpNorm_sub_le (by norm_num) (by norm_num) (hε n)
  refine ⟨χ.rOut, fun n z => χ z • g n z, hr.trans_lt χ.rIn_lt_rOut, χ.rOut_pos, ?_, ?_⟩
  · intro n
    have hsupp : tsupport (fun z => χ z • g n z) ⊆ closedBall a χ.rOut :=
      (tsupport_smul_subset_left _ _).trans χ.tsupport_eq.subset
    exact ⟨χ.contDiff.smul (hg n),
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp⟩
  have ht' := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun _ => bot_le) fun n => le_trans ?_ (he n)
  rw [eLpNorm_sub_comm (f := h)]
  refine eLpNorm_mono_ae ((χ.continuous.smul (hg n).continuous).aestronglyMeasurable.sub hh.aestronglyMeasurable) ?_
  filter_upwards [hs] with z hz
  simp only [Pi.sub_apply]
  by_cases hm : z ∈ closedBall a r
  · rw [χ.one_of_mem_closedBall (closedBall_subset_closedBall hr hm), one_smul]
  · rw [hz hm, sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg χ.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one

open PotentialBound

theorem potential_limit : Expected.potential_limit := by
  intro h g a r hh hg sh sg ht b s
  have HD := differences_mem_ball a b r s
  obtain ⟨hk, hi, _⟩ := potential_bound h a b r s _ hh sh HD
  have hc := ENNReal.Tendsto.const_mul ht (Or.inr (memLp_one_iff_integrable.mpr hk).eLpNorm_ne_top)
  rw [mul_zero] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
    (fun _ => bot_le) fun n => ?_
  have hsub : ∀ᵐ z ∂volume, z ∉ closedBall a r → (g n - h) z = 0 := by
    filter_upwards [sg n, sh] with z hz hz' using fun h => by simp [hz h, hz' h]
  have hb := potential_bound (g n - h) a b r s _ ((hg n).sub hh) hsub HD
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) hb.2.2.2
  filter_upwards [hi, (potential_bound (g n) a b r s _ (hg n) (sg n) HD).2.1]
    with z hz hz'
  simp only [Pi.sub_apply, cauchyPotential, mul_sub]
  exact (integral_sub hz' hz).symm

theorem pairing_limit (f : ℂ → ℂ) (u : ℕ → ℂ → ℂ)
    (hf : LocallyL2On Set.univ f) (hu : ∀ n, LocallyL2On Set.univ (u n))
    (ht : ∀ (b : ℂ) (s : ℝ), Tendsto (fun n =>
      eLpNorm (u n - f) 2 (volume.restrict (closedBall b s))) atTop (𝓝 0))
    (φ : ℂ → ℂ) (hd : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => planePairing Set.univ (u n) φ) atTop
      (𝓝 (planePairing Set.univ f φ)) := by
  obtain ⟨s, hs⟩ := hc.isCompact.isBounded.subset_closedBall 0
  let K := closedBall (0 : ℂ) s
  have eq (w : ℂ → ℂ) : planePairing Set.univ w φ = ∫ z in K, (w * φ) z := by
    rw [planePairing, setIntegral_univ]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [Pi.mul_apply, image_eq_zero_of_notMem_tsupport (mt (@hs z) hz), mul_zero]
  have hp : MemLp φ 2 (volume.restrict K) := hd.memLp_of_hasCompactSupport hc
  have hlim := ENNReal.Tendsto.mul_const (ht 0 s) (Or.inr hp.eLpNorm_ne_top)
  rw [zero_mul] at hlim
  apply tendsto_iff_enorm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) fun n => ?_
  have h₁ := hu n K (isCompact_closedBall _ _) (Set.subset_univ _)
  have h₂ := hf K (isCompact_closedBall _ _) (Set.subset_univ _)
  rw [eq, eq, ← integral_sub (h₁.integrable_mul hp) (h₂.integrable_mul hp)]
  have he : (fun x => (u n * φ) x - (f * φ) x) = (u n - f) • φ := by
    ext x : 1
    simp [sub_mul]
  rw [he]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_enorm ((h₁.sub h₂).aestronglyMeasurable.smul hp.aestronglyMeasurable)]
  exact eLpNorm_smul_le_mul_eLpNorm (h₁.sub h₂).aestronglyMeasurable hp.aestronglyMeasurable

theorem weak_derivative_limit : Expected.weak_derivative_limit := by
  intro D hD f g u v hf hg hu hv huf hvg hw
  refine ⟨isOpen_univ, ?_⟩
  intro φ hφ
  have hd := hφ.1.continuous_fderiv (by simp)
  have hc := hφ.2.1
  have hi := (hc.fderiv_apply ℝ Complex.I).comp_left
    (g := fun a : ℂ => Complex.I * a) (mul_zero _)
  have htest : Continuous (D φ) ∧ HasCompactSupport (D φ) := by
    rcases hD with rfl | rfl
    · exact ⟨((hd.clm_apply continuous_const).add
        (continuous_const.mul (hd.clm_apply continuous_const))).div_const _,
        ((hc.fderiv_apply ℝ 1).add hi).comp_left (g := fun a : ℂ => a / 2) (zero_div _)⟩
    · exact ⟨((hd.clm_apply continuous_const).sub
        (continuous_const.mul (hd.clm_apply continuous_const))).div_const _,
        ((hc.fderiv_apply ℝ 1).sub hi).comp_left (g := fun a : ℂ => a / 2) (zero_div _)⟩
  apply tendsto_nhds_unique (pairing_limit g v hg hv hvg φ hφ.1.continuous hc)
  exact (pairing_limit f u hf hu huf _ htest.1 htest.2).neg.congr
    (fun n => ((hw n).2 φ hφ).symm)

end FourVolumeAnalysis.AN04.PotentialDensity
