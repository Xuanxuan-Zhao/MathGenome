import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCircleExtension
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MCircleAnalyticExtension
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MCircleIsolatedCutoffExclusion
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MNoCluster

open Set
open Specs.YeChenExp.MSingularSet (cutoffSingularSet)

namespace YeChenExp

/-- The continuation covering contains the whole regular component that meets the
initial disk. -/
theorem rescaledIterate_limitCover_contains_component :
    Specs.YeChenExp.MCircleExtension.rescaledIterate_limitCover_contains_component_type := by
  intro c μ Γ U r a i z ρ G hRegime hPuzzle hScale ha hi hPositive hρ A D hDA hNonconstant
    hConverges
  obtain ⟨δ, hCutoff, W, H, v, hWopen, hWconn, hDW, hHG, hCover, hLimit, hMaps,
    _, _, _, hv, _, hNoCluster⟩ :=
    rescaledIterate_limitCover_noCluster c μ Γ U r a i z ρ G hRegime hPuzzle hScale ha hi
      hPositive hρ hDA hNonconstant hConverges
  let S := cutoffSingularSet c U r (δ.1 : ℝ)
  have hδ : 0 < (δ.1 : ℝ) := Rat.cast_pos.mpr δ.2
  have hCount : S.Countable :=
    (countability_and_exclusion_of_identity_limits c μ U r hRegime hScale).2.1 (δ.1 : ℝ) hδ
  have hExceptional : ((insert 0 S)ᶜ)ᶜ.Countable := by
    simpa only [compl_compl] using hCount.insert (0 : ℂ)
  have hzD : z ∈ D := Metric.mem_ball_self hρ
  obtain ⟨K, _, _, hRegular, hNonzero, hBase, _, hOpenImage⟩ :=
    rescaledIterate_holomorphic_extension_of_no_cluster hRegime hScale hPositive hWopen
      (isOpen_regularLocus U r μ).connectedComponentIn isPreconnected_connectedComponentIn
      ⟨z, hDA hzD, hDW hzD⟩ (connectedComponentIn_subset _ _) hCover hLimit hv hExceptional hNoCluster
  have hDetect (x : ℂ) (hx : x ∈ A) : K x ∉ S ↔ x ∈ W := by
    have h := hBase x hx
    change (K x ∉ insert 0 S ↔ x ∈ W) at h
    simpa only [mem_insert_iff, hNonzero x hx, false_or] using h
  have hAW : A ⊆ W := by
    by_contra hFail
    have hClosed : IsClosed S := isClosed_singularSet c U r _
    obtain ⟨x, hxA, _, hxS, hxIsolated⟩ :=
      isolated_omitted_value_of_not_subset hClosed hCount hOpenImage hDetect hFail
    exact isolated_cutoff_value_not_regular c μ Γ U r hRegime hPuzzle hScale
      (δ.1 : ℝ) hδ (K x) hxS hxIsolated (hRegular hxA)
  exact ⟨δ, hCutoff, W, H, hWopen, hWconn, hAW, hHG, hCover, hLimit,
    fun x hx => hMaps ⟨hAW hx, hx⟩⟩

end YeChenExp
