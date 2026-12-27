import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.WeakModels
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C12DualPair

namespace JointAnalysis.AN07.WeakModels

open ExpandedFA.P1
universe u v w

theorem initial : Spec.initial.{u,v,w} :=
  dualPairTopology_initial

theorem finiteBasis : Spec.finiteBasis.{u,v,w} :=
  dualPairTopology_nhds_basis

-- Both native spaces use the same initial topology on WeakBilin.
theorem weak : Spec.weak.{u,v} := by
  intro 𝕜 E _ _ _ _
  rfl

theorem weakStar : Spec.weakStar.{u,v} := by
  intro 𝕜 E _ _ _ _
  rfl

theorem evaluation : Spec.evaluation.{u,v} := by
  intro 𝕜 E _ _ _ x f
  rfl

theorem canonical : Spec.canonical.{u,v} := by
  intro 𝕜 E _ _ _
  ext x f
  exact evaluation 𝕜 E x f

theorem reflexive : Spec.reflexive.{u,v} := by
  intro 𝕜 E _ _ _
  exact Iff.rfl

theorem dualModels : Spec.dualModels.{u,v} := by
  intro 𝕜 E _ _ _
  exact ⟨weak 𝕜 (E →L[𝕜] 𝕜), weakStar 𝕜 E⟩

end JointAnalysis.AN07.WeakModels
