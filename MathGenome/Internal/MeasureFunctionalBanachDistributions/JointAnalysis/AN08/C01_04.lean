import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C01_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.WeakModels
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C14IsomorphismInvariance
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C14Stability
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C14WeakSubsequence

namespace JointAnalysis.AN08.C01_04

open ExpandedFA.P1 Filter
universe u v w

theorem isomorphism : Spec.isomorphism.{u,v,w} :=
  C14IsomorphismInvariance.reflexivity_isomorphism_invariance

theorem subspaceAndQuotient : Spec.subspaceAndQuotient.{u,v} := by
  intro 𝕜 E _ _ _ _ hE M hM
  exact (C14Stability.reflexivity_stability 𝕜 E M hM).1 hE

theorem dual : Spec.dual.{u,v} := by
  intro 𝕜 E _ _ _ _
  exact (C14Stability.reflexivity_stability 𝕜 E ⊤ isClosed_univ).2

theorem weakSubsequence : Spec.weakSubsequence.{u,v} := by
  intro 𝕜 E _ _ _ _ hE a ha
  obtain ⟨k, hk, x, hx⟩ :=
    C14WeakSubsequence.reflexive_weak_subsequence 𝕜 E hE a ha
  refine ⟨k, hk, x, ?_⟩
  rw [AN07.WeakModels.weak 𝕜 E, nhds_induced, tendsto_comap_iff] at hx
  exact hx

end JointAnalysis.AN08.C01_04
