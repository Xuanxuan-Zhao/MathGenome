import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.DualCompletion
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.Links
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.DualDisk

namespace JointAnalysis.AN07.DualCompletion
open JointAnalysis.AN07.NullQuotient JointAnalysis.AN07.Links
open ExpandedFA.P1.SeminormNullQuotient

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] {p : Seminorm 𝕜 E}

theorem extend_test {f : E →L[𝕜] 𝕜} (hf : f ∈ dualDisk p) :
    ∃! T : B p →L[𝕜] 𝕜, ‖T‖ ≤ 1 ∧ ∀ x, T (j p x) = f x := by
  have hk : nullSubspace p ≤ LinearMap.ker f.toLinearMap := by
    intro x hx
    change p x = 0 at hx
    change f x = 0
    exact norm_eq_zero.mp (le_antisymm ((hf x).trans_eq hx) (norm_nonneg _))
  let g : V p →ₗ[𝕜] 𝕜 := (nullSubspace p).liftQ f.toLinearMap hk
  have hg : ∀ z, ‖g z‖ ≤ 1 * ‖z‖ := by
    intro z
    obtain ⟨x, rfl⟩ := proj_surjective p z
    rw [norm_proj, one_mul]
    exact hf x
  obtain ⟨T, he, hn, _⟩ := C01_02.extension 𝕜 (V p) (B p) 𝕜
    (i p) (dense_i p) (g.mkContinuous 1 hg)
  have ht : ∀ x, T (j p x) = f x := fun x => DFunLike.congr_fun he (proj p x)
  refine ⟨T, ⟨hn.trans_le (g.mkContinuous_norm_le zero_le_one hg), ht⟩, ?_⟩
  intro R hR
  exact DFunLike.coe_injective ((dense_j p).equalizer R.continuous T.continuous
    (funext fun x => (hR.2 x).trans (ht x).symm))

theorem pullback_test [IsTopologicalAddGroup E] (hp : Continuous p)
    (T : B p →L[𝕜] 𝕜) (hT : ‖T‖ ≤ 1) :
    ∃ f ∈ dualDisk p, ∀ x, T (j p x) = f x := by
  let Jp : E →L[𝕜] B p := ⟨j p, continuous_j p hp⟩
  refine ⟨T.comp Jp, ?_, fun _ => rfl⟩
  intro x
  change ‖T (j p x)‖ ≤ p x
  simpa only [one_mul, norm_j] using T.le_of_opNorm_le hT (j p x)

theorem correspondence : Spec.Correspondence := by
  intro 𝕜 E _ _ _
  refine ⟨fun p => existsNormedCopy p, ?_⟩
  intro _ _ p hp
  exact ⟨fun _ hf => extend_test hf, pullback_test hp⟩

end JointAnalysis.AN07.DualCompletion
