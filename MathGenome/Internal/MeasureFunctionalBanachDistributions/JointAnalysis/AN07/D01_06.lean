import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.MetrizableBornological
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.BarrelUB
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.WeakstarSequenceQualification
import Mathlib.Analysis.Normed.Module.RCLike.Basic

open ExpandedFA.P1 ExpandedFA.P1.WeakstarSequenceQualification Metric
open scoped Topology

namespace JointAnalysis.AN07

theorem weightedCoordinates : D01_06Spec.statement := by
  intro 𝕜 _
  have hE : LCS 𝕜 (C00L1 𝕜) := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have hK : LCS 𝕜 𝕜 := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have hb (x : C00L1 𝕜) : Bounded (Set.range fun n => scaledCoordinate 𝕜 n x) :=
    BoundedSets.convergent_sequence_bounded 𝕜 𝕜 _ 0 (scaledCoordinate_pointwise_tendsto 𝕜 x)
  have hne : ¬ ∀ V ∈ 𝓝 (0 : 𝕜), ∃ U ∈ 𝓝 (0 : C00L1 𝕜),
      ∀ n, scaledCoordinate 𝕜 n '' U ⊆ V := by
    intro he
    obtain ⟨U, hU, hsub⟩ := he _ (closedBall_mem_nhds _ zero_lt_one)
    obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hU
    obtain ⟨n, hn⟩ := scaledCoordinate_unbounded 𝕜 (1 / r)
    apply hn.not_ge
    apply ContinuousLinearMap.opNorm_bound_of_ball_bound hr 1 (scaledCoordinate 𝕜 n)
    intro z hz
    exact mem_closedBall_zero_iff.mp (hsub n ⟨z, hball hz, rfl⟩)
  exact ⟨hb, hne, metrizable_bornological 𝕜 _ hE, fun h =>
    hne (BarrelUB.uniformBoundedness 𝕜 _ 𝕜 ℕ hE hK h (scaledCoordinate 𝕜) hb)⟩

end JointAnalysis.AN07
