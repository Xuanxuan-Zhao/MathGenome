import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.NullQuotient
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.SeminormNullQuotient

open ExpandedFA.P1.SeminormNullQuotient ExpandedFA.P1.C01Norm

namespace JointAnalysis.AN07.NullQuotient

theorem existsNormedCopy : JointAnalysis.AN07.NullQuotient.Spec.ExistsNormedCopy := by
  intro 𝕜 E _ _ _ p
  obtain ⟨s, hd, hn, _, hx⟩ := seminorm_null_quotient_normed_space 𝕜 E p
  obtain ⟨hs, hk⟩ := seminorm_null_quotient_map 𝕜 E p
  refine ⟨s, hd, hn, hs, hk, hx, ?_⟩
  intro t ht hp
  let := normedGroup (show Seminorm 𝕜 (V p) from s) hd
  apply continuous_of_continuousAt_zero (proj p)
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  have he : (fun x : E => ‖proj p x‖) = ⇑p := funext hx
  rw [he]
  simpa only [map_zero] using hp.tendsto (0 : E)

noncomputable section
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  (p : Seminorm 𝕜 E)

instance instNormedAddCommGroup : NormedAddCommGroup (V p) :=
  normedGroup (existsNormedCopy p).choose (existsNormedCopy p).choose_spec.choose

instance instNormedSpace : NormedSpace 𝕜 (V p) where
  norm_smul_le a z := (map_smul_eq_mul (existsNormedCopy p).choose a z).le

theorem proj_surjective : Function.Surjective (proj p) :=
  (existsNormedCopy p).choose_spec.choose_spec.2.1

theorem ker_proj : LinearMap.ker (proj p) = nullSubspace p :=
  (existsNormedCopy p).choose_spec.choose_spec.2.2.1

@[simp] theorem norm_proj (x : E) : ‖proj p x‖ = p x :=
  (existsNormedCopy p).choose_spec.choose_spec.2.2.2.1 x

theorem continuous_proj [TopologicalSpace E] [IsTopologicalAddGroup E]
    (hp : Continuous p) : Continuous (proj p) :=
  (existsNormedCopy p).choose_spec.choose_spec.2.2.2.2 hp

end
end JointAnalysis.AN07.NullQuotient
