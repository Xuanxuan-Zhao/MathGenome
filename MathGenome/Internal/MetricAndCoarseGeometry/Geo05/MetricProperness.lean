import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.CompactBallGrowth
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.CompactBallLimit
import Mathlib.Topology.MetricSpace.Bounded

namespace Geo05

universe u

/-- The properness part of metric Hopf–Rinow. -/
theorem properSpace_of_complete_locallyCompact_lengthSpace
    {X : Type u} [MetricSpace X] [CompleteSpace X] [LocallyCompactSpace X]
    (hX : LengthSpace X) : ProperSpace X := by
  refine ⟨?_⟩
  intro o r
  let radii : Set ℝ := {s | IsCompact (Metric.closedBall o s)}
  have downward {s t : ℝ} (hst : s ≤ t) (ht : t ∈ radii) : s ∈ radii :=
    ht.of_isClosed_subset Metric.isClosed_closedBall (Metric.closedBall_subset_closedBall hst)
  have unbounded : ¬ BddAbove radii := by
    intro hb
    obtain ⟨s, hs, hcompact⟩ := Metric.exists_isCompact_closedBall o
    have hmem : s ∈ radii := hcompact
    let R := sSup radii
    have hR : 0 < R := hs.trans_le (le_csSup hb hmem)
    have hlimit : IsCompact (Metric.closedBall o R) := by
      refine isCompact_closedBall_of_forall_lt hX hR ?_
      intro t _ ht
      obtain ⟨v, hv, htv⟩ := (lt_csSup_iff hb ⟨s, hmem⟩).mp ht
      exact downward htv.le hv
    obtain ⟨δ, hδ, hlarger⟩ := exists_isCompact_closedBall_add hX o hR.le hlimit
    have hmem' : R + δ ∈ radii := hlarger
    exact (not_le_of_gt (lt_add_of_pos_right R hδ)) (le_csSup hb hmem')
  obtain ⟨s, hs, hrs⟩ := not_bddAbove_iff.mp unbounded r
  exact downward hrs.le hs

/-- The closed bounded set formulation of properness. -/
theorem isCompact_of_isClosed_isBounded_of_lengthSpace
    {X : Type u} [MetricSpace X] [CompleteSpace X] [LocallyCompactSpace X]
    (hX : LengthSpace X) {s : Set X} (hs : IsClosed s) (hb : Bornology.IsBounded s) :
    IsCompact s := by
  let : ProperSpace X := properSpace_of_complete_locallyCompact_lengthSpace hX
  exact Metric.isCompact_of_isClosed_isBounded hs hb

end Geo05
