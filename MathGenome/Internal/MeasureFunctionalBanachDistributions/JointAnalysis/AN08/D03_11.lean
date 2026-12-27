import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_11
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.SummingWeakCompact
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.SummingWeakLimit
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C01_02
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences

namespace JointAnalysis.AN08.Summing
open Filter
open scoped Topology
universe u v

theorem weakCompactAndConvergence : Spec.weakCompactAndConvergenceType.{u,v} :=
  ⟨@weakCompact, @tendsto_of_weak⟩

private theorem compactClosureInduced {A B : Type*} [t : TopologicalSpace B]
    (f : A → B) (hf : Function.Surjective f) (s : Set A)
    (h : IsCompact (closure (f '' s))) :
    @IsCompact A (TopologicalSpace.induced f t)
      (@closure A (TopologicalSpace.induced f t) s) := by
  let _ := TopologicalSpace.induced f t
  have hi : Topology.IsInducing f := ⟨rfl⟩
  rw [hi.isCompact_iff, hi.closure_eq_preimage_closure_image,
    hf.image_preimage]
  exact h

theorem notSummingId : Spec.notSummingIdType.{u} := by
  intro 𝕜 X _ _ _ _ p hp hinf h
  let B := Metric.closedBall (0 : X) 1
  have hc := weakCompact hp (ContinuousLinearMap.id 𝕜 X) h
  change IsCompact (closure (toWeakSpace 𝕜 X '' (id '' B))) at hc
  rw [Set.image_id] at hc
  have hsub := (C01_02.eberleinSmulian 𝕜 X B).1.mp
    (compactClosureInduced (toWeakSpace 𝕜 X) (toWeakSpace 𝕜 X).surjective B hc)
  have hs : IsSeqCompact B := by
    intro s hs
    obtain ⟨x, r, hr, hx⟩ := hsub s hs
    have ht : Tendsto (s ∘ r) atTop (𝓝 x) :=
      tendsto_of_weak hp (ContinuousLinearMap.id 𝕜 X) h (s ∘ r) x hx
    exact ⟨x, Metric.isClosed_closedBall.mem_of_tendsto ht
      (Eventually.of_forall fun n => hs (r n)), r, hr, ht⟩
  exact hinf (FiniteDimensional.of_isCompact_closedBall 𝕜 zero_lt_one hs.isCompact)

end JointAnalysis.AN08.Summing
