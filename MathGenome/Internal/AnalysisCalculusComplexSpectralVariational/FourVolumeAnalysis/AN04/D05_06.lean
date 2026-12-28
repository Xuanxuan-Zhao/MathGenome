import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.BeltramiWeak
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.BeltramiRegular
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.SmallPerturbation
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D05_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D05_06

open MeasureTheory
open scoped ENNReal
namespace FourVolumeAnalysis.AN04.D05_06

theorem weakSolution : Expected.weakSolution := by
  intro μ R hm hs hk
  obtain ⟨h, he, hh, hu⟩ := beltrami_fixedPoint μ R hm hs hk
  exact ⟨h, he, hu, hh, beltramiWeak μ R h he hh⟩

private lemma distortion {μ f p q : ℂ → ℂ} (hm : Measurable μ)
    (hk : eLpNorm μ ⊤ volume < 1)
    (home : IsPlaneHomeomorph Set.univ Set.univ f)
    (orient : PreservesPlaneOrientation Set.univ f)
    (hp : HasWeakPartialsL2 Set.univ f p q)
    (he : ∀ᵐ z ∂volume, weakDbar p q z = μ z * weakWirtinger p q z) :
    let k := (eLpNorm μ ⊤ volume).toReal
    IsAnalyticQuasiconformal ((1 + k) / (1 - k)) Set.univ Set.univ f := by
  intro k
  have ht := (hk.trans ENNReal.one_lt_top).ne
  have hn : 0 ≤ k := ENNReal.toReal_nonneg
  have hl : k < 1 := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal ht ENNReal.one_ne_top).mpr hk
  let K := (1 + k) / (1 - k)
  have hd : 0 < 1 - k := sub_pos.mpr hl
  have hK : 1 ≤ K := (le_div_iff₀ hd).mpr (by linarith)
  have hr : (K - 1) / (K + 1) = k := by
    apply (div_eq_iff (show K + 1 ≠ 0 by linarith)).mpr
    have h : K * (1 - k) = 1 + k := div_mul_cancel₀ _ hd.ne'
    linarith
  refine ⟨hK, home, orient, p, q, hp, (D05_04.beltrami home orient hp hK).1.mpr ?_⟩
  refine ⟨μ, hm, ?_, ?_⟩
  · rw [Measure.restrict_univ, hr]
    filter_upwards [ae_le_eLpNormEssSup (f := μ) (μ := volume)] with z hz
    have h : ‖μ z‖ₑ ≤ eLpNorm μ ⊤ volume := hz.trans eLpNormEssSup_le_eLpNorm_top
    simpa only [toReal_enorm] using ENNReal.toReal_mono ht h
  · rw [Measure.restrict_univ]
    exact he

private lemma jacobian {v f : ℂ → ℂ} {z a : ℂ}
    (hv : ‖fderiv ℝ v z‖ ≤ 1 / 2) (ha : ‖a‖ ≤ 1 / 2)
    (hf : wirtinger f z = 1 + wirtinger v z)
    (he : dbar f z = a * wirtinger f z) :
    0 < LinearMap.det (fderiv ℝ f z).toLinearMap := by
  rw [DilatationAlgebra.operatorNorm] at hv
  change ‖wirtinger v z‖ + ‖dbar v z‖ ≤ 1 / 2 at hv
  have hb : 0 < ‖wirtinger f z‖ := by
    have hh := norm_sub_le (wirtinger f z) (wirtinger v z)
    rw [hf, add_sub_cancel_right, norm_one] at hh
    rw [hf]
    linarith [norm_nonneg (dbar v z)]
  rw [DilatationAlgebra.determinant]
  change 0 < ‖wirtinger f z‖ ^ 2 - ‖dbar f z‖ ^ 2
  rw [he, norm_mul, mul_pow, ← one_sub_mul]
  exact mul_pos (by nlinarith [norm_nonneg a]) (pow_pos hb 2)

theorem smoothSolution : Expected.smoothSolution := by
  intro R _hR
  obtain ⟨CE, CM, hE, hM, reg⟩ := beltramiRegular
  obtain ⟨CR, hR, hreg⟩ := reg R
  let D := 4 * CE * CR
  have hD : 0 < D := by unfold D; positivity
  let ε := min (1 / 2 : ℝ) (min ((1 / 2) / CM) ((1 / 2) / D))
  have hε : ε ≤ 1 / 2 := min_le_left _ _
  have hsmall : ε ≤ min ((1 / 2) / CM) ((1 / 2) / D) := min_le_right _ _
  have hm : CM * ε ≤ 1 / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hM).mp (hsmall.trans (min_le_left _ _))
  have hd : D * ε ≤ 1 / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hD).mp (hsmall.trans (min_le_right _ _))
  refine ⟨ε, by unfold ε; positivity, hε, ?_⟩
  intro μ hμ _hc hs hk hb h he f k
  obtain ⟨_, hv, _, _, _, _, hnorm, hclass⟩ := hreg μ ε hμ hs hb hε hm h he
  have hv' : ∀ z, ‖fderiv ℝ (cauchyPotential h) z‖ ≤ 1 / 2 :=
    fun z => (hnorm z).trans hd
  obtain ⟨hf, hdist, home, orient⟩ := smallPerturbation _ hv hv'
  refine ⟨hf, hdist, ?_, ?_⟩
  · intro z
    obtain ⟨hz, _, eq⟩ := hclass z
    exact ⟨eq, jacobian (hv' z) ((hb.1 z).trans hε) hz eq⟩
  · have hs' : ∀ᵐ z ∂volume, z ∉ Metric.closedBall (0 : ℂ) R → h z = 0 := by
      filter_upwards [he, hs] with z hz hzero hout
      rw [hz, hzero hout, zero_mul]
    obtain ⟨p, q, hp, _, _, heq⟩ := (beltramiWeak μ R h he hs').1
    exact distortion hμ.continuous.measurable hk home orient hp heq

end FourVolumeAnalysis.AN04.D05_06
