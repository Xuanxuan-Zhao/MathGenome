import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.MultiplierNorm

open MeasureTheory
open scoped ComplexConjugate

namespace FourVolumeAnalysis.AN04

theorem planeFourier_beurling (h : PlaneL2) :
    ⇑(planeFourier (beurling h)) =ᵐ[volume] fun ξ => beurlingSymbol ξ * planeFourier h ξ := by
  rw [beurling, planeFourier.apply_symm_apply]
  exact MemLp.coeFn_toLp _

theorem beurling_fourier_iff (m : ℂ → ℂ) (hm : ∀ ξ, ξ ≠ 0 → m ξ = conj ξ / ξ)
    (h g : PlaneL2) : g = beurling h ↔
      (⇑(planeFourier g) =ᵐ[volume] fun ξ => m ξ * planeFourier h ξ) := by
  have he : ⇑(planeFourier (beurling h)) =ᵐ[volume] fun ξ => m ξ * planeFourier h ξ := by
    filter_upwards [planeFourier_beurling h, volume.ae_ne (0 : ℂ)] with ξ hx hn
    simp only [hx, hm ξ hn, beurlingSymbol, ite_eq_right hn]
  exact ⟨fun e => e.symm ▸ he, fun e => planeFourier.injective (Lp.ext (e.trans he.symm))⟩

theorem beurling_add (h k : PlaneL2) : beurling (h + k) = beurling h + beurling k := by
  apply planeFourier.injective
  rw [map_add]
  apply Lp.ext
  refine (planeFourier_beurling _).trans ?_
  rw [map_add]
  filter_upwards [Lp.coeFn_add (planeFourier h) (planeFourier k),
    Lp.coeFn_add (planeFourier (beurling h)) (planeFourier (beurling k)),
    planeFourier_beurling h, planeFourier_beurling k] with ξ ha hb hh hk
  simp only [ha, hb, Pi.add_apply, hh, hk, mul_add]

theorem beurling_smul (c : ℂ) (h : PlaneL2) : beurling (c • h) = c • beurling h := by
  apply planeFourier.injective
  rw [map_smul]
  apply Lp.ext
  refine (planeFourier_beurling _).trans ?_
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c (planeFourier h),
    Lp.coeFn_smul c (planeFourier (beurling h)), planeFourier_beurling h] with ξ ha hb hh
  simp only [ha, hb, Pi.smul_apply, hh, smul_eq_mul, mul_left_comm]

theorem norm_planeFourier_beurling_ae (h : PlaneL2) :
    ∀ᵐ ξ ∂volume, ‖planeFourier (beurling h) ξ‖ = ‖planeFourier h ξ‖ := by
  filter_upwards [planeFourier_beurling h, volume.ae_ne (0 : ℂ)] with ξ hx hn
  simp [hx, beurlingSymbol, hn, norm_ne_zero_iff.mpr hn]

theorem norm_beurling (h : PlaneL2) : ‖beurling h‖ = ‖h‖ := by
  rw [← planeFourier.norm_map (beurling h), ← planeFourier.norm_map h,
    Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
      (Lp.aestronglyMeasurable _) (norm_planeFourier_beurling_ae h)]

private theorem weighted_meas (h : PlaneL2) :
    AEStronglyMeasurable (weightedFourier h) volume := by
  have hc : Continuous (fun ξ : ℂ => ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ)) := by fun_prop
  exact hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)

private theorem weighted_norm (h : PlaneL2) :
    ∀ᵐ ξ ∂volume, ‖weightedFourier (beurling h) ξ‖ = ‖weightedFourier h ξ‖ := by
  filter_upwards [norm_planeFourier_beurling_ae h] with ξ hx
  simp only [weightedFourier, norm_mul, hx]

theorem memPlaneH2_beurling (h : PlaneL2) : MemPlaneH2 (beurling h) ↔ MemPlaneH2 h := by
  constructor
  · exact fun H => MemLp.of_le H (weighted_meas h) ((weighted_norm h).mono fun _ e => e.ge)
  · exact fun H => MemLp.of_le H (weighted_meas _) ((weighted_norm h).mono fun _ e => e.le)

theorem planeH2Norm_beurling (h : PlaneL2) : planeH2Norm (beurling h) = planeH2Norm h := by
  unfold planeH2Norm
  rw [eLpNorm_congr_norm_ae (weighted_meas _) (weighted_meas _) (weighted_norm h)]

end FourVolumeAnalysis.AN04
