import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C02_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.TangentCurve
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.KernelGrowth
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp

open Filter Topology

namespace FourVolumeAnalysis.AN17

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {k : ℕ} {U : Set X} {J : X → ℝ} {G : X → EuclideanSpace ℝ (Fin k)} {u : X}

theorem equalityMultiplier
    (hU : IsOpen U) (hu : u ∈ U) (hJ : ContDiffOn ℝ 1 J U) (hG : ContDiffOn ℝ 1 G U)
    (hz : G u = 0) (hs : Function.Surjective (fderiv ℝ G u))
    (hm : ∀ᶠ v in 𝓝 u, G v = 0 → J u ≤ J v) :
    ∃! μ : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ, fderiv ℝ J u = μ.comp (fderiv ℝ G u) := by
  obtain ⟨R, hR, curves⟩ := tangentCurve hU hu hG hz hs
  have right (y) : fderiv ℝ G u (R y) = y := DFunLike.congr_fun hR y
  have dJ := ((hJ.contDiffAt (hU.mem_nhds hu)).differentiableAt one_ne_zero).hasFDerivAt
  have vanish (v : X) (hv : fderiv ℝ G u v = 0) : fderiv ℝ J u v = 0 := by
    obtain ⟨ε, γ, he, h0, _, hd, hf⟩ := curves ⟨v, hv⟩
    have ht : Tendsto γ (𝓝 0) (𝓝 u) := h0 ▸ hd.continuousAt
    have hmin : IsLocalMin (J ∘ γ) 0 := by
      change ∀ᶠ t in 𝓝 (0 : ℝ), J (γ 0) ≤ J (γ t)
      rw [h0]
      filter_upwards [ht.eventually hm, Ioo_mem_nhds (neg_neg_of_pos he) he] with t h ht'
      exact h (hf t ht').2
    exact hmin.hasDerivAt_eq_zero (dJ.comp_hasDerivAt_of_eq 0 hd h0.symm)
  refine ⟨(fderiv ℝ J u).comp R, ?_, ?_⟩
  · ext v
    have hv := vanish (v - R (fderiv ℝ G u v)) (by rw [map_sub, right, sub_self])
    exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans hv)
  · intro μ hμ
    rw [hμ]
    ext y
    simp only [ContinuousLinearMap.comp_apply, right]

theorem strictMinOfKernelBound
    {μ : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ} {c : ℝ}
    (hU : IsOpen U) (hu : u ∈ U) (hJ : ContDiffOn ℝ 2 J U) (hG : ContDiffOn ℝ 2 G U)
    (hz : G u = 0) (hs : Function.Surjective (fderiv ℝ G u))
    (hstat : fderiv ℝ J u = μ.comp (fderiv ℝ G u)) (hc : 0 < c)
    (hB : ∀ h : X, fderiv ℝ G u h = 0 →
      c * ‖h‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun x => J x - μ (G x))) u h h) :
    ∀ᶠ v in 𝓝 u, G v = 0 → v ≠ u → J u < J v := by
  obtain ⟨R, hR, _⟩ := tangentCurve hU hu (hG.of_le (by norm_num)) hz hs
  exact kernelGrowth J G u μ R c (hJ.contDiffAt (hU.mem_nhds hu))
    (hG.contDiffAt (hU.mem_nhds hu)) hz (fun y => DFunLike.congr_fun hR y) hstat hc hB

end FourVolumeAnalysis.AN17
