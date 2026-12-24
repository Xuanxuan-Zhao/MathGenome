import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiPatches

open Filter Set
open scoped Topology

namespace YeChenII.HiPrefixSpec

open DiskSpec HiRescaledSpec HiPatchesSpec HiTargetDefsSpec LimitSpec RatdefsSpec

/-- A finite patch limit of a varying prefix in either scale setting extends
to the whole pointed source kernel, for the same lag and terminal chart. -/
def rescaledPrefixLimitExtension_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u},
    HasRescaledPatchConvergence h →
    (∀ᶠ n in freeFilter u,
      (h.levels.history n).source ∈ (D12Complex.sphereCoordinate h.sourceCoord).source) →
    HasTransferTarget h.levels h.targetCoord h.targetPhase h.q h.r h.α₀ →
    (match h.terminal with
      | .positiveScale => True
      | .smallerScale _ _ _ s _ => ScaleIsLittleO (freeFilter u) s h.r) →
    (∃ z ∈ h.kernel, ∃ w ∈ h.kernel, h.F z ≠ h.F w) →
    ∀ (j : RescaledLag h) (V : Set ℂ) (G : ℂ → ℂ),
      IsOpen V → V.Nonempty → V ⊆ h.kernel → HasRescaledPrefixLimitOn j V G →
      ∃ H : ℂ → ℂ, HasRescaledPrefixLimit j H ∧ EqOn H G V

end YeChenII.HiPrefixSpec
