import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CurrentMaps
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentData
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter TopologicalSpace
open scoped ContDiff Topology
namespace A056

namespace CurrentMaps
abbrev AmbientCurrent := @A056.AmbientCurrent
abbrev AmbientTest := @A056.AmbientTest
abbrev timeSlice := @A056.timeSlice
abbrev spaceProjection := @A056.spaceProjection
abbrev spaceInclusion := @A056.spaceInclusion
abbrev timeComponent := @A056.timeComponent
abbrev sliceTest := @A056.sliceTest
abbrev intervalPairing := @A056.intervalPairing
abbrev IsIntervalProduct := @A056.IsIntervalProduct
abbrev CompactNormal := @A056.CompactNormal
abbrev IsPushCutoff := @A056.IsPushCutoff
abbrev cutoffPullback := @A056.cutoffPullback
abbrev smoothPushPairing := @A056.smoothPushPairing
abbrev IsSmoothPush := @A056.IsSmoothPush
abbrev IsCompactNeighborhood := @A056.IsCompactNeighborhood
abbrev IsSmoothApproximation := @A056.IsSmoothApproximation
abbrev IsPushApproximation := @A056.IsPushApproximation
abbrev IsPushPairing := @A056.IsPushPairing
abbrev IsPushLimit := @A056.IsPushLimit
abbrev straightHomotopy := @A056.straightHomotopy
abbrev supportDisplacement := @A056.supportDisplacement
abbrev IsHomotopyCurrent := @A056.IsHomotopyCurrent
end CurrentMaps

open private smoothPull from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ExteriorCalculus

theorem cutoffPullback_apply : CurrentMapsSpec.cutoffPullback_apply := by
  intro N q m T f χ h α x
  have hs : ContDiff ℝ ∞ (χ • formPullback m f α) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport χ
    · apply h.1.contDiffAt.smul
      cases m with
      | ofNat k => exact smoothPull (k := k) (h.2.2.2 y hy) α.contDiff.contDiffAt
      | negSucc _ => exact contDiffAt_const
    · apply (contDiffAt_const (c := (0 : Covector N m))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      change χ z = 0 at hz
      simp [hz]
  unfold cutoffPullback
  rw [dif_pos ⟨hs,h.2.1⟩]
  rfl

theorem supportDisplacement_empty : CurrentMapsSpec.supportDisplacement_empty := by
  intro N q m T f g h
  simp [supportDisplacement, h, Real.sSup_empty]

theorem straightHomotopy_slice : CurrentMapsSpec.straightHomotopy_slice := by
  intro N q f g s x
  have hx : spaceProjection N (timeSlice s x) = x := by
    ext i
    change (timeSlice s x) i.succ = x i
    simp [timeSlice]
  rw [straightHomotopy, hx]
  simp [timeSlice]

theorem sliceTest_apply : CurrentMapsSpec.sliceTest_apply := by
  intro N k α s x v
  rfl

end A056
