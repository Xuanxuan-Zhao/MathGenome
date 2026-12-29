import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GVolumeInterior
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

open MeasureTheory
universe u
namespace A056.Geometry

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [m : MeasurableSpace V] [b : BorelSpace V]

theorem volume_frontier_eq_zero (K : Set V) (_hc : IsCompact K) (hK : Convex ℝ K) :
    volume (frontier K) = 0 :=
  hK.addHaar_frontier volume

theorem volume_pos_iff_interior_nonempty (K : Set V) (hc : IsCompact K) (hK : Convex ℝ K) :
    0 < volume K ↔ (interior K).Nonempty := by
  constructor
  · intro hp
    by_contra hempty
    have hz := volume_frontier_eq_zero K hc hK
    rw [frontier, hc.isClosed.closure_eq, Set.not_nonempty_iff_eq_empty.mp hempty,
      Set.sdiff_empty] at hz
    exact hp.ne' hz
  · intro hi
    exact (isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)

theorem interior_nonempty_iff_affineSpan_top {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (K : Set V) (_hc : IsCompact K) (hK : Convex ℝ K) :
    (interior K).Nonempty ↔ affineSpan ℝ K = ⊤ :=
  hK.interior_nonempty_iff_affineSpan_eq_top

theorem volume_lt_of_ssubset (K : Set V) (hc : IsCompact K) (_hK : Convex ℝ K)
    (L : Set V) (_hd : IsCompact L) (hL : Convex ℝ L)
    (h : K ⊂ L) (hi : (interior L).Nonempty) : volume K < volume L := by
  have hn : ¬ interior L ⊆ K := by
    intro hs
    have ht := closure_minimal hs hc.isClosed
    rw [hL.closure_interior_eq_closure_of_nonempty_interior hi] at ht
    exact h.2 (subset_closure.trans ht)
  have hp : 0 < volume (L \ K) :=
    ((isOpen_interior.sdiff hc.isClosed).measure_pos volume
      (Set.not_subset.mp hn)).trans_le (measure_mono (Set.sdiff_subset_sdiff_left interior_subset))
  have he := measure_sdiff_add_inter (μ := volume) L hc.measurableSet
  rw [Set.inter_eq_self_of_subset_right h.1, add_comm] at he
  exact (ENNReal.lt_add_right hc.measure_lt_top.ne hp.ne').trans_eq he

end A056.Geometry
