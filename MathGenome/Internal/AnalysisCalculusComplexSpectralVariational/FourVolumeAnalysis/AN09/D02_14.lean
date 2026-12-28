import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D02_14
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.TransportGauge
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.Complex.Log

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.TransportPotential
noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology Real ComplexConjugate
namespace FourVolumeAnalysis.AN09
open FreeTransportSpec TransportGaugeSpec WaveSpec

private theorem identifyPhase {v : ℝ → ℝ} {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated]
    {q : ℝ} (hq : Tendsto (Q v) l (𝓝 q))
    (shift : ∀ x : ℝ, Tendsto (fun t => x + t) l l)
    (f g : Space) (F : ℝ → Space) (hl : Tendsto F l (𝓝 g))
    (he : ∀ t, ⇑(F t) =ᵐ[volume] fun x => phase v (x+t) * f x) :
    g = Complex.exp (Complex.I * q) • f := by
  obtain ⟨s, hs, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae'
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
  filter_upwards [hlim, ae_all_iff.mpr (fun n => he (s n))] with x hx ex
  have hp : Tendsto (fun n => Q v (x + s n)) atTop (𝓝 q) :=
    hq.comp ((shift x).comp hs)
  have ht : Tendsto (fun n => phase v (x + s n) * f x) atTop
      (𝓝 (Complex.exp (Complex.I * q) * f x)) :=
    (Complex.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hp))).mul
        tendsto_const_nhds
  exact tendsto_nhds_unique (hx.congr ex) ht

private theorem phaseNontrivial (q : ℝ) (h : ¬ ∃ n : ℤ, q = n * (2 * π)) :
    Complex.exp (-Complex.I * q) ≠ 1 := by
  intro he
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp he
  apply h
  refine ⟨-n, ?_⟩
  have hi := congrArg Complex.im hn
  simp [Complex.mul_im, Complex.mul_re] at hi
  push_cast
  linarith

private theorem scatteringProduct (M : Space ≃ₗᵢ[ℂ] Space) (q : ℝ) :
    (ContinuousLinearMap.adjoint (Complex.exp (Complex.I * q) • (M : Space →L[ℂ] Space))).comp
      (M : Space →L[ℂ] Space) =
    Complex.exp (-Complex.I * q) • ContinuousLinearMap.id ℂ Space := by
  rw [map_smulₛₗ, M.adjoint_eq_symm]
  ext1 f
  simp [← Complex.exp_conj]

theorem transportScattering_conditional (potential : TransportPotentialSpec.statement) :
    TransportScatteringSpec.statement := by
  intro v hv hc
  obtain ⟨hp, hn, _, M, V, A, hm, _, hV, ht, _, _, hg, h, _, hu⟩ := transportGauge v hv hc
  let k := freeTransportSelfAdjoint
  obtain ⟨hnc, hpot⟩ := potential v hv hc V hV
  obtain ⟨_, _, _, _, _, _, _, hw⟩ := hpot A h k hg
  refine ⟨freeTransportMultiplier, hp, hn, k, V, A, h, M, hV, hg, hm, hnc,
    freeTransportPureAC k, ?_, ?_, phaseNontrivial _⟩
  · intro b
    obtain ⟨W, hW, hcW⟩ := hw b
    let q := if b then Qplus v else Qminus v
    have he : W = Complex.exp (Complex.I * q) • (M : Space →L[ℂ] Space) := by
      ext1 f
      have hfix : acProjectionValue operatorValue k f = f := by
        let := (acClosed operatorValue k).completeSpace_coe
        apply Submodule.starProjection_eq_self_iff.mpr
        rw [freeTransportPureAC k]
        exact Submodule.mem_top
      let F := fun t : ℝ => M.symm (waveEvolutionValue A h t
        (waveEvolutionValue operatorValue k (-t) f))
      have hl : Tendsto F (waveTimeValue b) (𝓝 (M.symm (W f))) := by
        have hwf := hW f
        rw [hfix] at hwf
        exact (M.symm.continuous.tendsto _).comp hwf
      have hf (t : ℝ) : ⇑(F t) =ᵐ[volume] fun x => phase v (x+t) * f x := by
        dsimp only [F]
        rw [hu h k, M.symm_apply_apply]
        have ht' := ht k (-t) (waveEvolutionValue operatorValue k (-t) f)
        rw [neg_neg] at ht'
        refine ht'.trans ?_
        have tr := (measurePreserving_sub_right (volume : Measure ℝ) (-t)).quasiMeasurePreserving.ae_eq_comp
          (freeTransportTranslation k t f)
        filter_upwards [tr] with x hx
        change waveEvolutionValue operatorValue k (-t) f (x - -t) = f (x - -t - t) at hx
        simp only [sub_neg_eq_add, add_sub_cancel_right] at hx ⊢
        rw [hx]
      have hs : M.symm (W f) = Complex.exp (Complex.I * q) • f := by
        cases b
        · exact identifyPhase hn (fun x => tendsto_atBot_add_const_left _ x tendsto_id) f _ F hl hf
        · exact identifyPhase hp (fun x => tendsto_atTop_add_const_left _ x tendsto_id) f _ F hl hf
      simpa using congrArg M hs
    rw [he] at hW hcW
    exact ⟨hW, hcW⟩
  · simpa [Qminus] using scatteringProduct M (Qplus v)

end FourVolumeAnalysis.AN09

theorem _root_.«FourVolumeAnalysis».«AN09».«transportScattering» : _root_.«FourVolumeAnalysis».«AN09».«TransportScatteringSpec».«statement» :=
  @_root_.«FourVolumeAnalysis».«AN09».«transportScattering_conditional» (@_root_.«FourVolumeAnalysis».«AN09».«transportPotential»)
