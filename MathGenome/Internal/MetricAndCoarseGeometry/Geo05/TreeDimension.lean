import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Asdim
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.TreeBands
import Mathlib.Topology.Connected.Clopen

/-! The lower bound on the asymptotic dimension of unbounded real trees. -/

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

/-- A geodesic space with asymptotic dimension at most zero is bounded. -/
theorem bounded_of_geodesic_asdimLE_zero (hGeo : Geodesic X) (hDim : AsdimLE X 0) :
    Bornology.IsBounded (Set.univ : Set X) := by
  obtain ⟨families, B, hcover, hdiam, hsep⟩ := hDim 1 zero_lt_one
  have cover (x : X) : ∃ s ∈ families 0, x ∈ s := by
    obtain ⟨i, s, hs, hx⟩ := hcover x
    have hi : i = 0 := Fin.fin_one_eq_zero i
    exact ⟨s, hi ▸ hs, hx⟩
  -- A unit ball centered in a cover member stays in that member.
  have ball_subset {s : Set X} (hs : s ∈ families 0) {x : X} (hx : x ∈ s) :
      Metric.ball x 1 ⊆ s := by
    intro y hy
    obtain ⟨t, ht, hyt⟩ := cover y
    by_cases h : s = t
    · exact h ▸ hyt
    · obtain ⟨S, hS, hdist⟩ := (setEDist_gt_iff zero_le_one).mp (hsep 0 s hs t ht h)
      have hlt : dist x y < 1 := (dist_comm x y).trans_lt (Metric.mem_ball.mp hy)
      exact (not_lt_of_ge (hS.le.trans (hdist x hx y hyt)) hlt).elim
  have clopen {s : Set X} (hs : s ∈ families 0) : IsClopen s := by
    refine ⟨isOpen_compl_iff.mp (Metric.isOpen_iff.mpr ?_), Metric.isOpen_iff.mpr ?_⟩
    · intro x hx
      refine ⟨1, zero_lt_one, ?_⟩
      intro y hy hys
      exact hx (ball_subset hs hys (Metric.mem_ball.mpr
        ((dist_comm x y).trans_lt (Metric.mem_ball.mp hy))))
    · exact fun x hx => ⟨1, zero_lt_one, ball_subset hs hx⟩
  refine Metric.isBounded_iff.mpr ⟨B, ?_⟩
  intro x _ y _
  obtain ⟨s, hs, hx⟩ := cover x
  obtain ⟨p⟩ := hGeo x y
  let : PreconnectedSpace (SegmentSpec.ArcInterval x y) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hpre : p.val ⁻¹' s = Set.univ := by
    apply ((clopen hs).preimage p.property.1.continuous).eq_univ
    refine ⟨SegmentSpec.arcStart x y, ?_⟩
    change p.val (SegmentSpec.arcStart x y) ∈ s
    rwa [p.property.2.1]
  have hend : SegmentSpec.arcEnd x y ∈ p.val ⁻¹' s := by
    rw [hpre]
    exact Set.mem_univ _
  change p.val (SegmentSpec.arcEnd x y) ∈ s at hend
  rw [p.property.2.2] at hend
  exact hdiam 0 s hs x hx y hend

/-- Every unbounded real tree has asymptotic dimension exactly one. -/
theorem realTree_asdim_eq_one (hTree : IsRealTree X)
    (hUnbounded : ¬ Bornology.IsBounded (Set.univ : Set X)) : asdim X = 1 :=
  asdim_eq_one_iff.mpr ⟨realTree_asdimLE_one hTree,
    fun hZero => hUnbounded (bounded_of_geodesic_asdimLE_zero hTree.1 hZero)⟩

end Geo05
