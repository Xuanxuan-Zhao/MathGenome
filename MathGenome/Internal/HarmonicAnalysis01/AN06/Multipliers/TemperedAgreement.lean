import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.TemperedMultipliers
import MathGenome.Internal.HarmonicAnalysis01.AN06.Multipliers.MihlinData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Multipliers.TemperedAgreement

/-! Agreement of the bounded Lᵖ multiplier with the tempered multiplier. -/

open MeasureTheory
open scoped ENNReal

namespace AN06.Multipliers.TemperedAgreement

open AN06.Fourier
open AN06.Fourier.Tempered (multiplier regularLp regularLp_toLp)
open AN06.Multipliers.Mihlin (HasL2Symbol)

private theorem l2_apply_schwartz {d : ℕ} {m : Euclidean d → ℂ}
    (hm : m.HasTemperateGrowth) {T : L2 d →L[ℂ] L2 d} (hT : HasL2Symbol T m)
    (f : Schwartz d) :
    T (f.toLp 2 volume) = (SchwartzMap.fourierMultiplierCLM ℂ m f).toLp 2 volume := by
  let g := SchwartzMap.fourierMultiplierCLM ℂ m f
  let v := SchwartzMap.smulLeftCLM ℂ m (schwartzFourier d f)
  have hFg : schwartzFourier d g = v := (schwartzFourier d).apply_symm_apply v
  apply (l2Fourier d).injective
  change l2Fourier d (T (f.toLp 2 volume)) = l2Fourier d (g.toLp 2 volume)
  rw [l2Fourier_toLp g, hFg]
  apply Lp.ext
  refine (hT (f.toLp 2 volume)).trans ?_
  change (fun ξ => m ξ * l2Fourier d (f.toLp 2 volume) ξ) =ᵐ[volume]
    (v.toLp 2 volume : Euclidean d → ℂ)
  rw [l2Fourier_toLp f]
  filter_upwards [(schwartzFourier d f).coeFn_toLp 2 volume, v.coeFn_toLp 2 volume]
    with ξ hξ hv
  rw [hξ, hv]
  exact (Tempered.schwartzMultiply_apply hm (schwartzFourier d f) ξ).symm

/-- The Lᵖ action of a compatible extension, viewed as a tempered distribution. -/
theorem agreement : Specs.AN06.Multipliers.TemperedAgreement.agreementType := by
  intro d _ p _ _ hp m hm _ T hT R hR
  have hdense : DenseRange (fun f : Schwartz d => f.toLp p volume) :=
    SchwartzMap.denseRange_toLpCLM hp.ne
  have hEq := hdense.equalizer
    ((regularLp (d := d) (p := p)).continuous.comp R.continuous)
    ((multiplier m).continuous.comp (regularLp (d := d) (p := p)).continuous)
  apply congrFun (hEq ?_)
  funext f
  change regularLp (R (f.toLp p volume)) = multiplier m (regularLp (f.toLp p volume))
  let g := SchwartzMap.fourierMultiplierCLM ℂ m f
  have hLp : R (f.toLp p volume) = g.toLp p volume := by
    apply Lp.ext
    have h := hR f (f.memLp p volume) (f.memLp 2 volume)
    change (R (f.toLp p volume) : Euclidean d → ℂ) =ᵐ[volume]
      (T (f.toLp 2 volume) : Euclidean d → ℂ) at h
    rw [l2_apply_schwartz hm hT f] at h
    exact h.trans ((g.coeFn_toLp 2 volume).trans (g.coeFn_toLp p volume).symm)
  rw [hLp, regularLp_toLp, regularLp_toLp]
  exact (TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq hm f).symm

end AN06.Multipliers.TemperedAgreement
