import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KReverseAdjacent
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLowerConverse

/-! Reverse squared-distance comparison implies four-point comparison at curvature zero. -/

open Filter Set unitInterval
open scoped ENNReal Topology

namespace Geo05

open KModels

universe u
variable {X : Type u} [MetricSpace X]

private noncomputable def flatAngle (p x y : X) : ℝ :=
  comparisonAngle 0 (dist p x) (dist p y) (dist x y)

private theorem flatAngle_defined {p x y : X} (hx : 0 < dist p x) (hy : 0 < dist p y) :
    AngleDefined 0 (dist p x) (dist p y) (dist x y) := by
  refine ⟨(admissibleLengths_iff _ _ _ _).2 ?_, hx, hy⟩
  refine ⟨dist_nonneg, dist_nonneg, dist_nonneg, ?_, dist_triangle p x y, ?_, ?_⟩
  · simpa only [dist_comm y x] using dist_triangle p y x
  · simpa only [dist_comm x p] using dist_triangle x p y
  · change ENNReal.ofReal _ < 2 * Specs.Geo05.KModels.DValue 0
    simp [Specs.Geo05.KModels.DValue]

private theorem isOpen_pos_dist (x : X) : IsOpen {q : X | 0 < dist q x} :=
  isOpen_lt continuous_const (continuous_id.dist continuous_const)

private theorem flatAngle_continuousAt {p x y : X} (hx : 0 < dist p x) (hy : 0 < dist p y) :
    ContinuousAt (fun q => flatAngle q x y) p := by
  let legs : X → ℝ × ℝ × ℝ := fun q => (dist q x, dist q y, dist x y)
  have hlegs : Continuous legs := by dsimp [legs]; fun_prop
  have hmaps : MapsTo legs ({q : X | 0 < dist q x} ∩ {q : X | 0 < dist q y})
      {a | AngleDefined 0 a.1 a.2.1 a.2.2} :=
    fun _ h => flatAngle_defined h.1 h.2
  exact ((KAngles.continuousOnComparisonAngle 0).comp hlegs.continuousOn hmaps).continuousAt
    (((isOpen_pos_dist x).inter (isOpen_pos_dist y)).mem_nhds ⟨hx, hy⟩)

private theorem point_length {p : X} (a : GermRepresentative p) :
    a.point a.length = a.endpoint := by
  have ha : a.length ∈ Icc 0 a.length := ⟨a.length_pos.le, le_rfl⟩
  unfold GermRepresentative.point GermSpec.GermRepresentative.point
  rw [dite_eq_left ha]
  exact a.segment.property.2.2

private theorem flatAngle_le_germ (h : ReverseSquaredDistanceComparison X)
    {p : X} (a b : GermRepresentative p) :
    flatAngle p a.endpoint b.endpoint ≤ germAngle 0 a.toGerm b.toGerm := by
  have hangle := (KReverseAdjacent.jointAngle h a b (s := a.length) (t := b.length)
    ⟨a.length_pos, le_rfl⟩ ⟨b.length_pos, le_rfl⟩).2.2
  change comparisonAngle 0 a.length b.length (dist (a.point a.length) (b.point b.length)) ≤
    germAngle 0 a.toGerm b.toGerm at hangle
  rw [point_length, point_length] at hangle
  exact hangle

private theorem flatAngle_sum_interior (hg : ∀ p q : X, Nonempty (GeodesicSegment p q))
    (h : ReverseSquaredDistanceComparison X) {p x y z : X}
    (γ : GeodesicSegment p z) (t : I) (hL : 0 < dist p z)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (hx : 0 < dist (γ.val t) x) (hy : 0 < dist (γ.val t) y) :
    flatAngle (γ.val t) x y + flatAngle (γ.val t) y z + flatAngle (γ.val t) z x ≤
      2 * Real.pi := by
  obtain ⟨γx⟩ := hg (γ.val t) x
  obtain ⟨γy⟩ := hg (γ.val t) y
  obtain ⟨a, ha, _⟩ := KReverseAdjacent.exists_representative γx hx
  obtain ⟨b, hb, _⟩ := KReverseAdjacent.exists_representative γy hy
  obtain ⟨l, r, _, hr, hlr⟩ := KReverseAdjacent.exists_opposite_representatives γ t hL ht0 ht1
  have hax := KReverseAdjacent.adjacentAngleSum h γ t l r a hlr
  have hby := KReverseAdjacent.adjacentAngleSum h γ t l r b hlr
  obtain ⟨hexists, htriangle⟩ := KReverseAdjacent.germAngles (p := γ.val t) h
  have hcomm (g j : GeodesicGerm (γ.val t)) :
      germAngle 0 g j = germAngle 0 j g :=
    germAngle_eq (KAngleTriangle.hasGermAngle_comm.mp (hexists j g))
  have hab := htriangle a.toGerm l.toGerm b.toGerm
  rw [hcomm a.toGerm l.toGerm] at hab
  have hxy := flatAngle_le_germ h a b
  have hyz := flatAngle_le_germ h b r
  have hzx := flatAngle_le_germ h r a
  rw [ha, hb] at hxy
  rw [hb, hr, hcomm b.toGerm r.toGerm] at hyz
  rw [hr, ha] at hzx
  linarith only [hax, hby, hab, hxy, hyz, hzx]

/-- In a geodesic metric space, reverse squared-distance comparison along every
segment implies the four-point lower curvature bound at zero. -/
theorem cbb_zero_of_reverseSquaredDistanceComparison (hg : Geodesic X)
    (h : ReverseSquaredDistanceComparison X) : CBB 0 X := by
  intro p x y z _ _ _ _ hxy hyz _
  change flatAngle p x y + flatAngle p y z + flatAngle p z x ≤ 2 * Real.pi
  have hx : 0 < dist p x := hxy.2.1
  have hy : 0 < dist p y := hxy.2.2
  have hz : 0 < dist p z := hyz.2.2
  have hg' := SegmentLaws.geodesic_iff_normalized.mp hg
  obtain ⟨γ⟩ := hg' p z
  have h01 : (0 : I) < 1 := by
    change (0 : ℝ) < 1
    exact zero_lt_one
  have : NeBot (𝓝[>] (0 : I)) := nhdsGT_neBot_of_exists_gt ⟨1, h01⟩
  have hγ : Tendsto (fun t : I => γ.val t) (𝓝[>] (0 : I)) (𝓝 p) := by
    have ht : Tendsto (fun t : I => γ.val t) (𝓝[>] (0 : I)) (𝓝 (γ.val 0)) :=
      γ.val.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [γ.val.source] using ht
  have hlimit := (((flatAngle_continuousAt hx hy).tendsto.comp hγ).add
    ((flatAngle_continuousAt hy hz).tendsto.comp hγ)).add
    ((flatAngle_continuousAt hz hx).tendsto.comp hγ)
  apply le_of_tendsto hlimit
  have hparam : Ioo (0 : I) 1 ∈ 𝓝[>] (0 : I) := Ioo_mem_nhdsGT h01
  filter_upwards [hparam,
    hγ.eventually ((isOpen_pos_dist x).mem_nhds hx),
    hγ.eventually ((isOpen_pos_dist y).mem_nhds hy)] with t ht htx hty
  exact flatAngle_sum_interior hg' h γ t hz ht.1 ht.2 htx hty

end Geo05
