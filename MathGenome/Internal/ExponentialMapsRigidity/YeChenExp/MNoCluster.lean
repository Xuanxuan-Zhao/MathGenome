import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNoCluster
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNoClusterOmittedWitness
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MNoClusterFiberPropagation
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MLimitSheets
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MNoClusterOmittedWitness
open Set
open Specs.YeChenExp.MSingularSet (cutoffSingularSet)

namespace YeChenExp

/-- The continuation covering has no boundary cluster value in its base at a
point of the original regular component, given the omitted singular value. -/
theorem rescaledIterate_limitCover_noCluster_conditional
    (limitCover : Specs.YeChenExp.MLimitSheets.rescaledIterate_limitCover_type)
    (omittedSingularValue :
      Specs.YeChenExp.MNoClusterOmittedWitness.exists_omitted_singular_value_type) :
    Specs.YeChenExp.MNoCluster.rescaledIterate_limitCover_noCluster_type := by
  intro c μ Γ U r a i z ρ G hRegime hPuzzle hScale ha hi hPositive hρ A D hDA hNonconstant
    hConverges
  obtain ⟨δ, hCutoff, W, H, hWopen, hWconn, hDW, hHG, hCovering, hLimit, hMaps⟩ :=
    limitCover c μ Γ U r a i z ρ G hRegime hPuzzle hScale ha hi hPositive hρ hDA
      hNonconstant hConverges
  have hδ : 0 < (δ.1 : ℝ) := Rat.cast_pos.mpr δ.2
  let X : Set ℂ := (insert 0 (cutoffSingularSet c U r (δ.1 : ℝ)))ᶜ
  obtain ⟨v, hvB, hvPos, hvSmall, hvOutsideCutoff, hvNonregular⟩ :=
    omittedSingularValue c μ Γ U r hRegime hPuzzle hScale (δ.1 : ℝ) hδ
  have hvBase : v ∈ X := hvOutsideCutoff
  have hAopen : IsOpen A := (isOpen_regularLocus U r μ).connectedComponentIn
  have hvOmitted : v ∉ H '' (W ∩ A) := by
    rintro ⟨q, hq, rfl⟩
    exact hvNonregular (hMaps hq)
  exact ⟨δ, hCutoff, W, H, v, hWopen, hWconn, hDW, hHG, hCovering, hLimit, hMaps,
    hvB, hvPos, hvSmall, hvBase, hvNonregular,
    no_cluster_of_omitted_value hWopen hWconn hCovering hAopen hvBase hvOmitted⟩

end YeChenExp

theorem _root_.«YeChenExp».«rescaledIterate_limitCover_noCluster» : _root_.«Specs».«YeChenExp».«MNoCluster».«rescaledIterate_limitCover_noCluster_type» :=
  @_root_.«YeChenExp».«rescaledIterate_limitCover_noCluster_conditional» (@_root_.«YeChenExp».«rescaledIterate_limitCover») (@_root_.«YeChenExp».«exists_omitted_singular_value»)
