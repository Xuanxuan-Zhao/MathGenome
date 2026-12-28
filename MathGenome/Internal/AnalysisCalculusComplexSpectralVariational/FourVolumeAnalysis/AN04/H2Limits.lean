import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.H2Limits
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D01_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D01_04
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.HardyLogModulus

open MeasureTheory Filter
open scoped Real Topology
open ExpandedFA.PartIV.HardyDisk hiding Disk Circle disk
open ExpandedFA.PartIV.PositiveHarmonic (circleHaar)
namespace FourVolumeAnalysis.AN04.H2Limits
open HardySpec CircleMeasure

theorem star_eq_of_nt {f : Disk → ℂ} {t : HardySpec.Circle} {w : ℂ}
    (h : NTLimit f t w) : HardySpec.star f t = w := by
  have hr : Tendsto radius atTop (𝓝 1) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    change Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
    simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp ht)
  have hz : Tendsto (fun n => (radius n : ℂ) * η t) atTop (𝓝[cone 2 t] (η t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using (hr.ofReal.mul_const (η t))
    have h0 : 0 ≤ radius n := sub_nonneg.mpr (div_le_self (by norm_num) (by linarith))
    have h1 : radius n < 1 := sub_lt_self _ (by positivity)
    have he : ‖η t‖ = 1 := by
      change ‖Hardy.η t‖ = 1
      rw [← coe_circleEquiv]
      simp
    refine ⟨radial_point_mem_disk h0 h1 t, ?_⟩
    rw [← sub_one_mul, norm_mul, norm_mul, he, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h1.le), abs_of_nonneg h0]
    linarith
  have hw : Tendsto (fun n => radial f (radius n) t) atTop (𝓝 w) :=
    (h 2 (by norm_num)).comp hz
  unfold HardySpec.star
  have hex : ∃ u, Tendsto (fun n => radial f (radius n) t) atTop (𝓝 u) := ⟨w, hw⟩
  rw [dite_eq_left hex]
  exact tendsto_nhds_unique hex.choose_spec hw

theorem boundary_limits (f : Disk → ℂ) (b : H2) (hb : ∀ z : Disk, f z = eval b z) :
    ∀ᵐ t ∂dm, HardySpec.star f t = boundary b t ∧ NTLimit f t (HardySpec.star f t) := by
  let g : _root_.Circle → ℂ := fun ζ => boundary b (circleEquiv.symm ζ)
  have hg : Integrable g circleHaar := by
    apply (preserving.integrable_comp_emb circleEquiv.measurableEmbedding).mp
    simp only [Function.comp_def, g, Homeomorph.symm_apply_apply]
    exact (Lp.memLp (boundary b)).integrable (by norm_num)
  obtain ⟨hc, ha⟩ := Poisson.convergence hg
  filter_upwards [preserving.quasiMeasurePreserving.tendsto_ae.eventually ha] with t ht
  have hn : NTLimit f t (boundary b t) := by
    intro A hA
    have h := hc _ ht A hA
    change Tendsto _ (𝓝[Hardy.cone A (circleEquiv.symm (circleEquiv t))]
      (circleEquiv t : ℂ)) (𝓝 (boundary b (circleEquiv.symm (circleEquiv t)))) at h
    rw [Homeomorph.symm_apply_apply, coe_circleEquiv] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    let x : Disk := ⟨z, hz.1⟩
    change (∫ ζ, P z ζ • g ζ ∂circleHaar) = extend f z
    rw [← CircleMeasure.integral_comp]
    simp only [g, Homeomorph.symm_apply_apply]
    refine Eq.trans ?_ ((poisson_evaluation b z hz.1).trans
      ((hb x).symm.trans (zeroExtend_apply f x).symm))
    apply integral_congr_ae
    filter_upwards with u
    change ((1 - ‖z‖ ^ 2) / ‖(circleEquiv u : ℂ) - z‖ ^ 2) • boundary b u = _
    rw [coe_circleEquiv]
    rfl
  exact ⟨star_eq_of_nt hn, by rwa [star_eq_of_nt hn]⟩

theorem limits : H2LimitsSpec.limits := by
  intro f hf
  obtain ⟨E, he, _, hr, _, hc⟩ := RadialParseval.model
  rw [← hr] at hf
  obtain ⟨b, rfl⟩ := hf
  have ha := boundary_limits (E b) b (he b)
  refine ⟨b, he b, ?_, ha, ?_⟩
  · intro a h
    rw [show a = fun n => b n from funext fun n => (hc b a h n).symm]
    exact boundary_series b
  · intro hne
    have hb : b ≠ 0 := fun h => hne (by rw [h, map_zero])
    obtain ⟨hl, hn⟩ := ExpandedFA.PartIV.HardyLogModulus.boundary_log_integrable b hb
    constructor
    · filter_upwards [ha, hn] with t h k
      exact h.1.symm ▸ k
    · apply hl.congr
      filter_upwards [ha] with t h
      rw [h.1]
      rfl

end FourVolumeAnalysis.AN04.H2Limits
