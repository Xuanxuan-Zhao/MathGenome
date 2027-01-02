import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G2_3
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.DimValue
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CoverLower

namespace PC2D1.TOP01.G2_3
open TopologicalSpace PC2D1.TOP01.DimValue JointGeometry
universe u

theorem dim_closedSubspace_le (X : Type u) [TopologicalSpace X] [MetrizableSpace X]
    [CompactSpace X] (Y : Set X) (hY : IsClosed Y) :
    letI : CompactSpace Y := isCompact_iff_compactSpace.mp hY.isCompact
    Dim Y ≤ Dim X := by
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hY.isCompact
  change Dim Y ≤ Dim X
  have mono : Monotone (WithTop.map Int.ofNat) :=
    Monotone.withTop_map (fun _ _ h => Int.ofNat_le.mpr h)
  cases isEmpty_or_nonempty Y with
  | inl hy =>
    rw [dim_empty Y]
    cases isEmpty_or_nonempty X with
    | inl hx => exact (dim_empty X).ge
    | inr hx =>
      rw [dim_nonempty X]
      exact le_trans (b := WithTop.map Int.ofNat (0 : ℕ∞))
        (WithTop.coe_le_coe.mpr (show (-1 : ℤ) ≤ 0 by decide))
        (mono (show 0 ≤ coveringDimension X from zero_le))
  | inr hy =>
    let : Nonempty X := hy.map Subtype.val
    rw [dim_nonempty Y, dim_nonempty X]
    exact mono (coveringDimension_closedSubspace_le X Y hY)

end PC2D1.TOP01.G2_3
