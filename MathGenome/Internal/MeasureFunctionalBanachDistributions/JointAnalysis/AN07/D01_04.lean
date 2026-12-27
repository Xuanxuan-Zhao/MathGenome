import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C03_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C05_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.BaireBarrels
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C01_09
import Mathlib.Analysis.RCLike.Lemmas

open ExpandedFA.P1
open scoped Topology

namespace JointAnalysis.AN07.D01_04

private theorem coordinateBounds {𝕜 : Type*} [RCLike 𝕜] {B : Set (ℕ → 𝕜)}
    (h : Bounded B) : ∀ i : ℕ, ∃ r : ℝ, ∀ x ∈ B, ‖x i‖ ≤ r := by
  have hB := (BoundedSets.bounded_iff_isVonNBounded 𝕜 B).mp h
  intro i
  exact (NormedSpace.image_isVonNBounded_iff 𝕜).mp
    (Bornology.isVonNBounded_pi_iff.mp hB i)

theorem productExample : D01_04Spec.ProductExample := by
  intro 𝕜 _
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have scalar : FrechetSpace 𝕜 𝕜 := by
    refine ⟨⟨inferInstance, inferInstance, inferInstance, ?_⟩, inferInstance⟩
    unfold TranslationComplete
    rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  have hf := C03_03.productFrechet 𝕜 ℕ (fun _ => 𝕜) (fun _ => scalar)
  have : BaireSpace (ℕ → 𝕜) := C05_01.fSpaceBaire 𝕜 _ hf.1
  have hl : LCS 𝕜 (ℕ → 𝕜) := ⟨⟨inferInstance, inferInstance⟩, hf.2⟩
  refine ⟨hf, ⟨baireBarrelled 𝕜 _ hl, ?_⟩, ?_⟩
  · intro B hc hb
    choose r hr using coordinateBounds hb
    have hp := isCompact_pi_infinite (X := fun _ : ℕ => 𝕜)
      (s := fun i => Metric.closedBall (0 : 𝕜) (r i))
      (fun i => isCompact_closedBall _ _)
    apply hp.of_isClosed_subset hc
    intro x hx i
    simpa only [Metric.mem_closedBall, dist_zero_right] using hr i x hx
  · intro hn
    obtain ⟨U, hu, hb⟩ := (C02_05.normable_iff_bounded_neighborhood 𝕜 _ hl).mp hn
    choose r hr using coordinateBounds hb
    -- Exceed every coordinate bound, then reset finitely many entries to zero.
    choose y hy using fun i => NormedField.exists_lt_norm 𝕜 (r i)
    obtain ⟨I, hI⟩ := exists_finset_piecewise_mem_of_mem_nhds hu y
    obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset I
    exact (hy i).not_ge (by simpa [hi] using hr i _ hI)

theorem banachFailure : D01_04Spec.BanachFailure := by
  intro 𝕜 E _ _ _ _ hinf
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  intro h
  apply hinf
  apply (C01_09.compact_closed_unit_ball_iff_finite_dimensional 𝕜 E).mp
  apply h _ Metric.isClosed_closedBall
  exact (BoundedSets.bounded_iff_isVonNBounded ℝ _).mpr
    (NormedSpace.isVonNBounded_closedBall ℝ E 1)

end JointAnalysis.AN07.D01_04
