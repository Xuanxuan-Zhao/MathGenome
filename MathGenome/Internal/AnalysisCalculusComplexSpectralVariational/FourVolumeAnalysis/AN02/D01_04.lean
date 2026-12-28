import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.D01_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.VolterraSolve
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.NormalizedLinear
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace FourVolumeAnalysis.AN02

theorem volterraDependence : Specs.FourVolumeAnalysis.AN02.volterraDependence := by
  obtain ⟨V, hprim, hV, hsolve⟩ := existsVolterraSolver
  refine ⟨V, hprim, hV, ?_⟩
  intro a ha
  obtain ⟨hex, hstab⟩ := hsolve a ha
  let S := fun g => (hex g).choose
  have sol (g) : S g = g + a • V (sineOp (S g)) := (hex g).choose_spec.1
  have stable (g h) : ‖S g - S h‖ ≤ ‖g - h‖ / (1 - |a|) :=
    hstab g h _ _ (sol g) (sol h)
  refine ⟨S, fun g u => ⟨(hex g).choose_spec.2 u, fun h => h.symm ▸ sol g⟩, stable, ?_⟩
  have lip : LipschitzWith ⟨(1 - |a|)⁻¹, inv_nonneg.mpr (sub_nonneg.mpr ha.le)⟩ S := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro g h
    change ‖S g - S h‖ ≤ (1 - |a|)⁻¹ * ‖g - h‖
    simpa only [div_eq_mul_inv, mul_comm] using stable g h
  let F := fun u : VolterraSpace => u - a • V (sineOp u)
  have smooth : ContDiff ℝ 1 F :=
    contDiff_id.sub ((a • V).contDiff.comp sineOp_contDiff)
  let H : VolterraSpace ≃ₜ VolterraSpace :=
    { toFun := F
      invFun := S
      left_inv := fun u => ((hex (F u)).choose_spec.2 u (sub_add_cancel _ _).symm).symm
      right_inv := fun g => sub_eq_iff_eq_add.mpr (sol g)
      continuous_toFun := smooth.continuous
      continuous_invFun := lip.continuous }
  let T := fun u => ContinuousLinearMap.id ℝ VolterraSpace - a • V.comp (cosMultiplier u)
  have deriv (u) : HasFDerivAt F (T u) u :=
    (hasFDerivAt_id u).sub ((a • V).hasFDerivAt.comp u (sineOp_hasFDerivAt u))
  have inv (u) : (T u).IsInvertible := by
    have hb : ‖a • V.comp (cosMultiplier u)‖ ≤ |a| := by
      apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg a)
      intro v
      rw [smul_apply, norm_smul, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg a)
      exact (V.le_of_opNorm_le hV (cosMultiplier u v)).trans (by
        rw [one_mul]
        have hv := (cosMultiplier u).le_of_opNorm_le (cosMultiplier_norm u) v
        rw [one_mul] at hv
        exact hv)
    obtain ⟨e, he, _⟩ := normalizedLinear (ContinuousLinearEquiv.refl ℝ VolterraSpace)
      (T u) (q := |a|) (by
        change ‖ContinuousLinearMap.id ℝ VolterraSpace - T u‖ ≤ |a|
        simpa only [T, sub_sub_cancel] using hb) ha
    exact ⟨e, he⟩
  suffices point : ∀ g, ContDiffAt ℝ 1 S g ∧ HasFDerivAt S (T (S g)).inverse g from
    ⟨contDiff_iff_contDiffAt.mpr fun g => (point g).1, fun g => ⟨inv _, (point g).2⟩⟩
  intro g
  obtain ⟨e, he⟩ := inv (S g)
  have hd : HasFDerivAt F e.toContinuousLinearMap (S g) := he.symm ▸ deriv _
  rw [← he, ContinuousLinearMap.inverse_equiv]
  exact ⟨H.toOpenPartialHomeomorph.contDiffAt_symm (Set.mem_univ g) hd smooth.contDiffAt,
    H.toOpenPartialHomeomorph.hasFDerivAt_symm (Set.mem_univ g) hd⟩

end FourVolumeAnalysis.AN02
