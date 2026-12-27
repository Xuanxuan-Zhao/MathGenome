import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_14
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D01_10
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.NuclearCompact
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.NuclearComposition
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C01_09

namespace JointAnalysis.AN07.D01_14
open Links

theorem nuclearBanach : Spec.NuclearBanach := by
  intro 𝕜 E _ _ _ _
  let := NormedSpace.restrictScalars ℝ 𝕜 E
  let := IsScalarTower.restrictScalars ℝ 𝕜 E
  change IsNuclearSpace 𝕜 E ↔ FiniteDimensional 𝕜 E
  rw [isNuclearSpace_iff]
  constructor
  · intro hn
    let p := normSeminorm 𝕜 E
    obtain ⟨q, hq, hpq, hJ⟩ := hn p continuous_norm
    let A : E →L[𝕜] B q := ⟨j q, continuous_j q hq⟩
    let i : E →ₗᵢ[𝕜] B p := ⟨j p, norm_j p⟩
    have hi : IsNuclearMap i.toContinuousLinearMap := by
      have he : (ContinuousLinearMap.id 𝕜 (B p)).comp ((J hpq).comp A) =
          i.toContinuousLinearMap := by
        ext x
        exact J_j hpq x
      rw [← he]
      exact hJ.comp A _
    apply (C01_09.compact_closed_unit_ball_iff_finite_dimensional 𝕜 E).mp
    have hc := nuclearCompact hi (Metric.closedBall (0 : E) 1) Metric.isBounded_closedBall
    apply (i.isometry.isClosedEmbedding.isCompact_preimage hc).of_isClosed_subset
      Metric.isClosed_closedBall
    exact fun x hx => subset_closure ⟨x, hx, rfl⟩
  · intro h p hp
    have hs : Function.Surjective (j p) := by
      have hc := (LinearMap.range (j p)).closed_of_finiteDimensional
      intro y
      have hy : y ∈ closure (LinearMap.range (j p) : Set (B p)) := dense_j p y
      rw [hc.closure_eq] at hy
      exact hy
    have := FiniteDimensional.of_surjective (j p) hs
    exact ⟨p, hp, le_refl p, finiteRankNuclear (by infer_instance)⟩

end JointAnalysis.AN07.D01_14
