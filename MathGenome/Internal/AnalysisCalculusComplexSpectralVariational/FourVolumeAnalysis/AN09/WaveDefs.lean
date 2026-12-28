import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.WaveDefs
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C05_05

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure MeasureTheory
open ExpandedFA.Unbounded.UnboundedNormalSpectralTheorem
namespace FourVolumeAnalysis.AN09
open WaveSpec
universe u v

abbrev realResolution : realResolutionType.{u} := @realResolutionValue.{u}
abbrev acSpace : acSpaceType.{u} := @acSpaceValue.{u}
abbrev acProjection : acProjectionType.{u} := @acProjectionValue.{u}
abbrev waveEvolution : waveEvolutionType.{u} := @waveEvolutionValue.{u}
abbrev waveTime : waveTimeType := waveTimeValue
abbrev HasWaveOperator : HasWaveOperatorType.{u,v} := @HasWaveOperatorValue.{u,v}
abbrev WaveExists : WaveExistsType.{u,v} := @WaveExistsValue.{u,v}
abbrev HasOrdinaryWaveOperator : HasOrdinaryWaveOperatorType.{u} :=
  @HasOrdinaryWaveOperatorValue.{u}
abbrev WaveComplete : WaveCompleteType.{u,v} := @WaveCompleteValue.{u,v}

theorem realResolution_integral : resolutionLaw.{u} := by
  intro H _ _ _ A h
  obtain ⟨C, he, _⟩ :=
    (selfadjoint_spectral H A h.1 (WaveSpec.closed A h) h.2.symm).1.choose_spec
  exact ((realizationLaws (realResolution A h)).2 C |>.2.2 Complex.ofReal
    Complex.measurable_ofReal).symm.trans he

theorem acSpace_characterization : acLaw.{u} := by
  intro H _ _ _ A h
  refine ⟨acClosed A h, fun x => ?_⟩
  unfold acSpaceValue
  rw [Submodule.mem_iInf]
  constructor
  · intro hx
    apply Measure.AbsolutelyContinuous.mk
    intro N hN hn
    have hz : realResolution A h N x = 0 := hx ⟨N, hN, hn⟩
    rw [(realResolution A h).diagonalMeasure_apply x N hN, hz]
    simp
  · intro hx N
    have hz := hx N.property.2
    rw [(realResolution A h).diagonalMeasure_apply x N.val N.property.1,
      ENNReal.ofReal_eq_zero] at hz
    change realResolution A h N.val x = 0
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (realResolution A h N.val x)])

/-- The evolution uses the bounded measurable branch of the spectral integral. -/
theorem waveSymbol_bounded (t : ℝ) :
    ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable
      (fun r : ℝ => Complex.exp (Complex.I * t * r)) := by
  refine ⟨Continuous.measurable (by fun_prop), 1, fun r => ?_⟩
  simp [Complex.norm_exp]

theorem HasWaveOperator.unique
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {plus : Bool} {A : Operator ℂ H H} {h : selfAdjoint A}
    {A₀ : Operator ℂ K K} {h₀ : selfAdjoint A₀} {J W V : K →L[ℂ] H}
    (hw : HasWaveOperator plus A h A₀ h₀ J W)
    (hv : HasWaveOperator plus A h A₀ h₀ J V) : W = V := by
  haveI : (waveTimeValue plus).NeBot := by
    cases plus <;> simp [waveTimeValue] <;> infer_instance
  exact ContinuousLinearMap.ext fun x => tendsto_nhds_unique (hw x) (hv x)

end FourVolumeAnalysis.AN09
