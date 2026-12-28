import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C05_02
import Mathlib.Topology.Order.IsLUB

open Filter Topology

namespace FourVolumeAnalysis.AN17.C05_02

theorem derivativeBoundNearNoncriticalLevel
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (J : X → ℝ) (hJ : ContDiff ℝ 1 J) (c : ℝ)
    (hPS : PalaisSmaleAt J hJ c) (hnc : ¬ IsCriticalValue J hJ c) :
    ∃ δ > (0 : ℝ), ∃ σ > (0 : ℝ), ∀ x : X, |J x - c| ≤ 2 * δ → σ ≤ ‖fderiv ℝ J x‖ := by
  by_contra h
  push Not at h
  obtain ⟨r, _, hr, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose v hv hd using fun n => h (r n) (hr n) (r n) (hr n)
  have he : Tendsto (fun n => J (v n)) atTop (𝓝 c) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h2 : Tendsto (fun n => 2 * r n) atTop (𝓝 0) := by
      simpa using hlim.const_mul (2 : ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ => dist_nonneg) (fun n => by simpa only [Real.dist_eq] using hv n)
  have hd0 : Tendsto (fun n => ‖fderiv ℝ J (v n)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => norm_nonneg _) (fun n => (hd n).le)
  obtain ⟨φ, x, hφ, hx⟩ := hPS v he hd0
  apply hnc
  refine ⟨x, tendsto_nhds_unique (hJ.continuous.continuousAt.tendsto.comp hx)
    (he.comp hφ.tendsto_atTop), ?_⟩
  have hc := (hJ.continuous_fderiv one_ne_zero).norm
  exact norm_eq_zero.mp (tendsto_nhds_unique (hc.continuousAt.tendsto.comp hx)
    (hd0.comp hφ.tendsto_atTop))

end FourVolumeAnalysis.AN17.C05_02
