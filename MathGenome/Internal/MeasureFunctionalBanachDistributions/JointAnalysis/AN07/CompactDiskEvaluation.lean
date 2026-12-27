import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.CompactDiskEvaluation
import Mathlib.Analysis.LocallyConvex.Separation

namespace JointAnalysis.AN07.CompactDiskEvaluation

open Set

private lemma rotate {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    ∃ a : 𝕜, ‖a‖ ≤ 1 ∧ RCLike.re (a * z) = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  refine ⟨(‖z‖ : 𝕜) / z, ?_, ?_⟩
  · rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self (norm_ne_zero_iff.mpr hz)]
  · rw [div_mul_cancel₀ _ hz, RCLike.ofReal_re]

private lemma coefficients {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    (f : (ι → 𝕜) →L[𝕜] 𝕜) :
    ∃ a : ι → 𝕜, ∀ y, f y = ∑ i, a i * y i := by
  classical
  refine ⟨fun i => f (Pi.single i 1), fun y => ?_⟩
  have hy : (∑ i, y i • (Pi.single i 1 : ι → 𝕜)) = y := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    f y = f (∑ i, y i • (Pi.single i 1 : ι → 𝕜)) := congrArg f hy.symm
    _ = _ := by simp [map_sum, mul_comm]

theorem evaluation : CompactDiskEvaluationSpec.Evaluation := by
  classical
  intro 𝕜 E _ _ _ _ _ _ _ _ D hd hc ha Φ hb
  let t := fun ℓ : E →L[𝕜] 𝕜 => {x | Φ ℓ = ℓ x}
  have ht : ∀ ℓ, IsClosed (t ℓ) := fun ℓ => isClosed_eq continuous_const ℓ.continuous
  suffices h : ∀ s : Finset (E →L[𝕜] 𝕜), (D ∩ ⋂ ℓ ∈ s, t ℓ).Nonempty by
    obtain ⟨x, hx, hx'⟩ := hc.inter_iInter_nonempty t ht h
    exact ⟨x, hx, mem_iInter.mp hx'⟩
  intro s
  let P : E →L[𝕜] (s → 𝕜) := ContinuousLinearMap.pi fun i : s => i.val
  let v : s → 𝕜 := fun i => Φ i.val
  suffices hv : v ∈ P '' D by
    obtain ⟨x, hx, he⟩ := hv
    exact ⟨x, hx, mem_iInter₂.mpr fun ℓ hℓ => congrFun he.symm ⟨ℓ, hℓ⟩⟩
  by_contra hn
  have hconv : Convex ℝ (P '' D) :=
    ha.2.linear_image (P.toLinearMap.restrictScalars ℝ)
  obtain ⟨f, r, hr, hv⟩ := RCLike.geometric_hahn_banach_closed_point
    (𝕜 := 𝕜) hconv (hc.image P.continuous).isClosed hn
  obtain ⟨a, ha'⟩ := coefficients f
  let L : E →L[𝕜] 𝕜 := ∑ i : s, a i • i.val
  have he : Φ L = f v := by
    simp [L, map_sum, ha', v]
  have hx : ∀ x, L x = f (P x) := by
    intro x
    simp [L, ha', P]
  apply hv.not_ge
  refine (RCLike.re_le_norm _).trans ?_
  rw [← he]
  refine (hb L).trans (csSup_le (hd.image _) ?_)
  rintro _ ⟨x, hxd, rfl⟩
  obtain ⟨b, hb', he'⟩ := rotate (L x)
  have h := hr _ (mem_image_of_mem P (ha.1.smul_mem hb' hxd))
  rw [← hx, map_smul, smul_eq_mul, he'] at h
  exact h.le

end JointAnalysis.AN07.CompactDiskEvaluation
