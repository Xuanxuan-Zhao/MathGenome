import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.ClassicalDuhamel
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.GeneratorLaws

open Filter Topology Set ExpandedFA.Semigroups C0SemigroupSpec GeneratorDeterminesSemigroup

namespace FourVolumeAnalysis.AN09

noncomputable section
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]
local instance : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
local instance : IsScalarTower ℝ 𝕜 X := IsScalarTower.restrictScalars ℝ 𝕜 X

theorem backward_orbit_derivative (T : C0Semigroup 𝕜 X) {z : ℝ → X}
    {s t : ℝ} (hst : s < t) (h : z s ∈ (generatorValue T).domain)
    (v : X) (hz : HasDerivAt z (generatorValue T ⟨z s, h⟩ + v) s) :
    HasDerivAt (fun r : ℝ => T.operators (t - r).toNNReal (z r))
      (T.operators (t - s).toNNReal v) s := by
  let y : (generatorValue T).domain := ⟨z s, h⟩
  have ho := (T.hasDerivWithinAt_orbit y (t - s) (sub_pos.mpr hst).le).hasDerivAt
    (Ici_mem_nhds (sub_pos.mpr hst))
  have hf : HasDerivAt (fun r : ℝ => T.operators (t - r).toNNReal (z s))
      (-T.operators (t - s).toNNReal (generatorValue T y)) s :=
    ho.comp_const_sub t s
  have ht : Tendsto (fun r : ℝ => (t - r).toNNReal) (𝓝[≠] s) (𝓝 (t - s).toNNReal) :=
    (continuous_real_toNNReal.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hl := (tendsto_apply T ht hz.tendsto_slope).add hf.tendsto_slope
  simp only [y, map_add, ← sub_eq_add_neg, add_sub_cancel_left] at hl
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply hl.congr'
  refine Eventually.of_forall fun r => ?_
  simp only [slope_def_module]
  rw [(T.operators _).map_smul_of_tower, map_sub, ← smul_add]
  congr 1
  abel

theorem backward_orbit_continuousOn (T : C0Semigroup 𝕜 X) {z : ℝ → X}
    {b t : ℝ} (ht : t ≤ b) (hz : ContinuousOn z (Icc 0 b)) :
    ContinuousOn (fun r : ℝ => T.operators (t - r).toNNReal (z r)) (Icc 0 t) := by
  intro s hs
  exact tendsto_apply T
    ((continuous_real_toNNReal.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)
    ((hz.mono (Icc_subset_Icc_right ht)) s hs)
end

theorem classical_duhamel : ClassicalDuhamelSpec.formula := by
  intro 𝕜 X _ _ _ _ T b z g
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  intro hg hz t ht
  have hc : ContinuousOn z (Icc 0 b) := fun s hs => (hz s hs).choose_spec.continuousWithinAt
  have hi := (backward_orbit_continuousOn T ht.2 hg).intervalIntegrable_of_Icc ht.1 (μ := MeasureTheory.volume)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (backward_orbit_continuousOn T ht.2 hc) (by
      intro s hs
      have hsb := hs.2.trans_le ht.2
      obtain ⟨h, hd⟩ := hz s ⟨hs.1.le, hsb.le⟩
      exact backward_orbit_derivative T hs.2 h (g s)
        (hd.hasDerivAt (Icc_mem_nhds hs.1 hsb))) hi
  simp only [sub_self, Real.toNNReal_zero, C0Semigroup.zero_apply, sub_zero] at he
  rw [he, add_sub_cancel]

theorem homogeneous_solution : ClassicalDuhamelSpec.homogeneous := by
  intro 𝕜 X _ _ _ _ T b z hz
  have he : ∀ t ∈ Icc 0 b, z t = T.operators t.toNNReal (z 0) := by
    intro t ht
    have hf := classical_duhamel T b z (fun _ => 0) continuousOn_const (by
      intro s hs
      obtain ⟨h, hd⟩ := hz s hs
      exact ⟨h, by simpa only [add_zero] using hd⟩) t ht
    simpa using hf
  exact ⟨he, fun h t ht => by rw [he t ht, h, map_zero]⟩

end FourVolumeAnalysis.AN09
