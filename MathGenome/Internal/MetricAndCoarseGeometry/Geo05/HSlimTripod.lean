import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HTripodFibers
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSlimTripod
import Batteries.Tactic.OpenPrivate

/-! Quantitative comparison of slimness and tripod fiber diameter. -/

open Set Metric

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

open SegmentSpec (ArcInterval arcParameter)

open private cyclic_side_order tripodLegLength_next from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HTripodFibers

private theorem triangleSidePoint_mem (T : GeodesicTriangle X) (p : TriangleSideParameter T) :
    triangleSidePoint T p ∈ triangleSide T p.1 := by
  rcases p with ⟨i, r⟩
  exact ⟨_, rfl⟩

private theorem triangleSidePoint_dist_same (T : GeodesicTriangle X) (i : Fin 3)
    (r s : ArcInterval (T.v i) (T.v (i + 1))) :
    dist (triangleSidePoint T ⟨i, r⟩) (triangleSidePoint T ⟨i, s⟩) = |(r : ℝ) - s| := by
  rw [triangleSidePoint_eq_toUnitSegment, triangleSidePoint_eq_toUnitSegment]
  exact (GeodesicSegment.toUnitSegment (T.side i)).property.1.dist_eq r s

/-- The opposite side stays at least one tripod leg length from the common vertex. -/
private theorem tripodLegLength_le_dist_opposite (T : GeodesicTriangle X) (i : Fin 3)
    (q : X) (hq : q ∈ triangleSide T (i + 1 + 1)) :
    tripodLegLength T (i + 1) ≤ dist (T.v (i + 1)) q := by
  obtain ⟨a, rfl⟩ := hq
  let j : Fin 3 := i + 1 + 1
  let r := arcParameter (T.v j) (T.v (j + 1)) a
  change _ ≤ dist (T.v (i + 1)) ((T.side j).val a)
  rw [← triangleSidePoint_arcParameter T j a]
  let w := triangleSidePoint T ⟨j, r⟩
  change _ ≤ dist (T.v (i + 1)) w
  obtain ⟨hstart, hend⟩ := triangleSidePoint_dist_endpoints T j r
  have hj : j + 1 = i := by
    dsimp [j]
    fin_cases i <;> decide
  have hsum : dist (T.v j) w + dist (T.v i) w = dist (T.v j) (T.v i) := by
    rw [← hj]
    linarith only [hstart, hend]
  have h₁ := dist_triangle (T.v (i + 1)) w (T.v j)
  have h₂ := dist_triangle (T.v (i + 1)) w (T.v i)
  rw [dist_comm w (T.v j)] at h₁
  rw [dist_comm w (T.v i)] at h₂
  rw [tripodLegLength_next, gromovProduct_eq]
  change (dist (T.v (i + 1)) (T.v j) + dist (T.v (i + 1)) (T.v i) -
    dist (T.v j) (T.v i)) / 2 ≤ dist (T.v (i + 1)) w
  linarith only [h₁, h₂, hsum]

private theorem adjacent_fiber_dist_le (T : GeodesicTriangle X) {δ : ℝ}
    (hδ : 0 < δ) (hslim : SlimTriangle T δ) (i : Fin 3)
    (r : ArcInterval (T.v i) (T.v (i + 1)))
    (s : ArcInterval (T.v (i + 1)) (T.v (i + 1 + 1)))
    (he : tripodComparison T ⟨i, r⟩ = tripodComparison T ⟨i + 1, s⟩) :
    dist (triangleSidePoint T ⟨i, r⟩) (triangleSidePoint T ⟨i + 1, s⟩) ≤ 6 * δ := by
  obtain ⟨ht, hm⟩ := (tripodComparison_adjacent_eq_iff T i r s).1 he
  let o := T.v (i + 1)
  let a := triangleSidePoint T ⟨i, r⟩
  let b := triangleSidePoint T ⟨i + 1, s⟩
  let t : ℝ := s.val
  change dist a b ≤ 6 * δ
  by_cases hnear : t ≤ 2 * δ
  · have ha : dist o a = t := ((triangleSidePoint_dist_endpoints T i r).2).trans ht
    have hb : dist o b = t := (triangleSidePoint_dist_endpoints T (i + 1) s).1
    calc
      dist a b ≤ dist o a + dist o b := dist_triangle_left a b o
      _ ≤ 6 * δ := by linarith only [ha, hb, hnear, hδ]
  -- Move toward the common vertex so the opposite side is farther than δ.
  have hu : 0 ≤ t - 2 * δ := sub_nonneg.mpr (le_of_not_ge hnear)
  let r' : ArcInterval (T.v i) o :=
    ⟨r.val + 2 * δ, add_nonneg r.property.1 (by positivity), by linarith only [ht, hu]⟩
  let s' : ArcInterval o (T.v (i + 1 + 1)) :=
    ⟨t - 2 * δ, hu, (sub_le_self _ (by positivity)).trans s.property.2⟩
  let a' := triangleSidePoint T ⟨i, r'⟩
  let b' := triangleSidePoint T ⟨i + 1, s'⟩
  have ha' : dist o a' = t - 2 * δ := by
    rw [(triangleSidePoint_dist_endpoints T i r').2]
    change dist (T.v i) o - (r.val + 2 * δ) = t - 2 * δ
    linarith only [ht]
  have hb' : dist o b' = t - 2 * δ := (triangleSidePoint_dist_endpoints T (i + 1) s').1
  obtain ⟨w, hw, haw⟩ := hslim.2 i a' (triangleSidePoint_mem T ⟨i, r'⟩)
  obtain ⟨⟨j, hji⟩, hw⟩ := mem_iUnion.mp hw
  have hw' : w ∈ triangleSide T (i + 1) := by
    rcases cyclic_side_order (Ne.symm hji) with h | h
    · simpa only [h] using hw
    · have hj : j = i + 1 + 1 := by rw [h]; fin_cases j <;> decide
      have hfar := tripodLegLength_le_dist_opposite T i w (hj ▸ hw)
      have hwO := dist_triangle o a' w
      exfalso
      linarith only [hfar, hwO, ha', haw, hm, hδ]
  obtain ⟨p, rfl⟩ := hw'
  let v := arcParameter o (T.v (i + 1 + 1)) p
  let w := triangleSidePoint T ⟨i + 1, v⟩
  have haw' : dist a' w ≤ δ := by
    simpa only [w, v, o, triangleSidePoint_arcParameter] using haw
  have hbw : dist b' w ≤ δ := by
    calc
      dist b' w = |(s' : ℝ) - v| := triangleSidePoint_dist_same T (i + 1) s' v
      _ = |dist a' o - dist w o| := by
        rw [dist_comm a' o, dist_comm w o, ha', (triangleSidePoint_dist_endpoints T (i + 1) v).1]
      _ ≤ dist a' w := abs_dist_sub_le a' w o
      _ ≤ δ := haw'
  have haa' : dist a a' = 2 * δ := by
    rw [triangleSidePoint_dist_same T i r r']
    change |r.val - (r.val + 2 * δ)| = _
    rw [abs_of_nonpos (by linarith only [hδ])]
    ring
  have hbb' : dist b' b = 2 * δ := by
    rw [triangleSidePoint_dist_same T (i + 1) s' s]
    change |t - 2 * δ - t| = _
    rw [abs_of_nonpos (by linarith only [hδ])]
    ring
  have hab' := dist_triangle a a' b
  have hww := dist_triangle a' w b'
  have hab := dist_triangle a' b' b
  rw [dist_comm w b'] at hww
  linarith only [hab', hab, hww, haa', hbb', haw', hbw]

private theorem tripodFiberBound_of_slimTriangle_pos (T : GeodesicTriangle X) {δ : ℝ}
    (hδ : 0 < δ) (hslim : SlimTriangle T δ) : TripodFiberBound T (6 * δ) := by
  refine ⟨by positivity, ?_⟩
  rintro ⟨i, r⟩ ⟨j, s⟩ he
  by_cases hij : i = j
  · subst j
    have hrs := (tripodComparison_isometry T i).injective he
    subst s
    rw [dist_self]
    positivity
  · rcases cyclic_side_order hij with h | h
    · subst j
      exact adjacent_fiber_dist_le T hδ hslim i r s he
    · subst i
      rw [dist_comm]
      exact adjacent_fiber_dist_le T hδ hslim j s r he.symm

/-- A slim triangle has tripod fibers of diameter at most six times its slimness constant. -/
theorem tripodFiberBound_of_slimTriangle (T : GeodesicTriangle X) {δ : ℝ}
    (hslim : SlimTriangle T δ) : TripodFiberBound T (6 * δ) := by
  refine ⟨mul_nonneg (by norm_num) hslim.1, fun p q he => ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  have hδ' : 0 < δ + ε / 6 := add_pos_of_nonneg_of_pos hslim.1 (by positivity)
  have hslim' : SlimTriangle T (δ + ε / 6) := by
    refine ⟨hδ'.le, fun i a ha => ?_⟩
    obtain ⟨b, hb, hab⟩ := hslim.2 i a ha
    exact ⟨b, hb, hab.trans (le_add_of_nonneg_right (by positivity))⟩
  have hb := (tripodFiberBound_of_slimTriangle_pos T hδ' hslim').2 p q he
  linarith only [hb]

theorem uniformTripodFiberBound_of_uniformlySlim (_ : Geodesic X) (δ : ℝ)
    (h : UniformlySlim X δ) : UniformTripodFiberBound X (6 * δ) :=
  ⟨mul_nonneg (by norm_num) h.1, fun T => tripodFiberBound_of_slimTriangle T (h.2 T)⟩

theorem uniformlySlim_of_uniformTripodFiberBound (τ : ℝ)
    (h : UniformTripodFiberBound X τ) : UniformlySlim X τ := by
  refine ⟨h.1, fun T => ⟨h.1, ?_⟩⟩
  intro i a ha
  obtain ⟨s, rfl⟩ := ha
  let p : TriangleSideParameter T := ⟨i, arcParameter (T.v i) (T.v (i + 1)) s⟩
  obtain ⟨q, r, hqr, hq, hr⟩ := tripodComparison_two_sides T (tripodComparison T p)
  have partner (q : TriangleSideParameter T) (hqi : q.1 ≠ i)
      (hq : tripodComparison T q = tripodComparison T p) :
      ∃ b ∈ otherTriangleSides T i, dist ((T.side i).val s) b ≤ τ := by
    refine ⟨triangleSidePoint T q, mem_iUnion.mpr ⟨⟨q.1, hqi⟩, triangleSidePoint_mem T q⟩, ?_⟩
    rw [← triangleSidePoint_arcParameter T i s]
    exact (h.2 T).2 p q hq.symm
  by_cases hqi : q.1 = i
  · exact partner r (fun hri => hqr (hqi.trans hri.symm)) hr
  · exact partner q hqi hq

end Geo05
