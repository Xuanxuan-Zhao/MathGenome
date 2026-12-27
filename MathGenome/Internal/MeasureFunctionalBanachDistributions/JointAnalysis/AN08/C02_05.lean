import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C02_05
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.UcStability
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C12BoundedSequences

namespace JointAnalysis.AN08.C02_05
open ExpandedFA.P1 Filter
open scoped Topology
universe u v w

theorem subspace : Spec.subspace.{u,v} := UcStability.uniformlyConvex_subspace
theorem quotient : Spec.quotient.{u,v} := UcStability.uniformlyConvex_quotient

/-- A single norming test at the limit detects separation of the normalized
vectors. The normalization is only undone on the eventual nonzero set. -/
theorem normRecovery : Spec.normRecovery.{u,v,w} := by
  intro 𝕜 E _ _ _ huc ι l s x hw hn
  by_cases hx : x = 0
  · simpa [hx] using hn
  have hp := norm_pos_iff.mpr hx
  have hc : (‖x‖ : 𝕜) ≠ 0 := by exact_mod_cast hp.ne'
  have hr : Tendsto (fun i => (‖s i‖ : 𝕜)) l (𝓝 (‖x‖ : 𝕜)) :=
    (RCLike.continuous_ofReal.tendsto _).comp hn
  have he : ∀ᶠ i in l, 0 < ‖s i‖ := hn.eventually (lt_mem_nhds hp)
  let a (z : E) := (‖z‖ : 𝕜)⁻¹ • z
  have unit (z : E) (hz : 0 < ‖z‖) : ‖a z‖ = 1 := by
    simp only [a, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hz,
      inv_mul_cancel₀ hz.ne']
  obtain ⟨f, hf, hfx⟩ := C05Norming.norming_functional 𝕜 E x
  have ht : Tendsto (fun i => f (s i)) l (𝓝 (f x)) := by
    let : TopologicalSpace E :=
      C12DualPairSpec.DualPairTopologyValue 𝕜 E (E →L[𝕜] 𝕜) (topDualPairing 𝕜 E)
    exact ((C12BoundedSequences.weak_evaluation_continuous 𝕜 E f).tendsto x).comp hw
  have hax : f (a x) = 1 := by
    unfold a
    rw [map_smul, smul_eq_mul, hfx, inv_mul_cancel₀ hc]
  have ha : Tendsto (fun i => f (a (s i))) l (𝓝 (f (a x))) := by
    simpa only [a, map_smul, smul_eq_mul] using (hr.inv₀ hc).mul ht
  let m (z : E) := (2 : 𝕜)⁻¹ • (a z + a x)
  have hm : Tendsto (fun i => f (m (s i))) l (𝓝 (f (m x))) := by
    simpa only [m, map_smul, map_add, smul_eq_mul] using
      (ha.add_const (f (a x))).const_mul (2 : 𝕜)⁻¹
  have hm1 : ‖f (m x)‖ = 1 := by
    simp only [m, map_smul, map_add, hax, smul_eq_mul, one_add_one_eq_two]
    norm_num
  have hu : Tendsto (fun i => a (s i)) l (𝓝 (a x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hsep⟩ := huc (min ε 2) (lt_min hε (by norm_num)) (min_le_right _ _)
    have hb : 1 - δ < ‖f (m x)‖ := by rw [hm1]; exact sub_lt_self 1 hδ
    filter_upwards [he, hm.norm.eventually (lt_mem_nhds hb)] with i hi hmid
    rw [dist_eq_norm]
    apply lt_of_lt_of_le _ (min_le_left ε 2)
    by_contra! h
    apply (not_le_of_gt hmid)
    calc
      _ ≤ ‖f‖ * ‖m (s i)‖ := f.le_opNorm _
      _ ≤ 1 * ‖m (s i)‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg _)
      _ ≤ 1 - δ := by
        rw [one_mul]
        exact hsep _ _ (unit _ hi).le (unit _ hp).le h
  have restore (z : E) (hz : 0 < ‖z‖) : (‖z‖ : 𝕜) • a z = z := by
    have hz' : (‖z‖ : 𝕜) ≠ 0 := by exact_mod_cast hz.ne'
    exact smul_inv_smul₀ hz' z
  have hs : Tendsto s l (𝓝 x) := by
    have h := hr.smul hu
    rw [restore x hp] at h
    exact h.congr' (he.mono fun i hi => restore _ hi)
  simpa using (hs.sub_const x).norm

end JointAnalysis.AN08.C02_05
