import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C01_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C01_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C01_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C01_04
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C14DualSeparability

namespace JointAnalysis.AN08.C01_07

open ExpandedFA.P1 EberleinSmulian.Spec Filter TopologicalSpace
open scoped Topology
universe u v

theorem separableCriterion : Spec.separableCriterion.{u,v} := by
  intro 𝕜 X _ _ _ _
  constructor
  · intro h M hM _
    exact (C01_04.subspaceAndQuotient 𝕜 X h M hM).1
  intro h
  let B := {x : X | ‖x‖ ≤ 1}
  have hc : @IsClosed X (weakTopology 𝕜 X) B := by
    simpa only [sub_zero] using C12NormLsc.weak_closed_balls 𝕜 X 0 1
  apply (C01_01.goldstine_and_reflexive_ball.2.1 𝕜 X).mpr
  have compact := (C01_02.eberleinSmulian 𝕜 X B).1.mpr
  rw [@IsClosed.closure_eq X (weakTopology 𝕜 X) B hc] at compact
  apply compact
  intro s hs
  let M := (Submodule.span 𝕜 (Set.range s)).topologicalClosure
  have hM : IsClosed (M : Set X) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace M := hM.isComplete.completeSpace_coe
  have sep : IsSeparable (M : Set X) :=
    ((Set.countable_range s).isSeparable.span (R := 𝕜)).closure
  let t : ℕ → M := fun n =>
    ⟨s n, Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_range_self n))⟩
  have hb : Bornology.IsBounded (Set.range t) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hs n
  obtain ⟨k, hk, x, hx⟩ :=
    C01_04.weakSubsequence 𝕜 M (h M hM sep.separableSpace) t hb
  refine ⟨x.val, k, hk, ?_⟩
  have ht : Tendsto (t ∘ k) atTop
      (@nhds M (C12DualPairSpec.DualPairTopologyValue 𝕜 M (M →L[𝕜] 𝕜) (topDualPairing 𝕜 M)) x) := by
    rw [AN07.WeakModels.weak 𝕜 M, nhds_induced, tendsto_comap_iff]
    exact hx
  rw [dualPairTopology_evaluation 𝕜 M, nhds_iInf] at ht
  unfold WeakSequentialRelativeCompact.Spec.weakTopology
  rw [dualPairTopology_evaluation 𝕜 X, nhds_iInf]
  simp only [tendsto_iInf, nhds_induced, tendsto_comap_iff, Function.comp_def] at ht ⊢
  exact fun f => ht (f.comp M.subtypeL)

theorem dualSeparable : Spec.dualSeparable.{u,v} :=
  C14DualSeparability.dual_separable_of_separable_reflexive

end JointAnalysis.AN08.C01_07
