import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Ultralimit
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.SegmentLaws

open Filter unitInterval
open scoped NNReal Topology

namespace Geo05

universe u

variable {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}

/-- Taking the same time on each coordinate segment gives a uniformly bounded sequence. -/
def ultralimitSegmentPoint {x y : AdmissibleSequence X o}
    (p : ∀ i, GeodesicSegment (x.val i) (y.val i)) (t : I) :
    AdmissibleSequence X o := by
  refine ⟨fun i => (p i).val t, ?_⟩
  obtain ⟨Bx, hx⟩ := x.property
  obtain ⟨By, hy⟩ := y.property
  refine ⟨(Bx + By) + Bx, fun i => ?_⟩
  have hxy := (dist_triangle_right (x.val i) (y.val i) (o i)).trans
    (add_le_add (hx i) (hy i))
  have hpx : dist ((p i).val t) (x.val i) ≤ dist (x.val i) (y.val i) := by
    rw [dist_comm, SegmentLaws.dist_source]
    exact mul_le_of_le_one_left dist_nonneg t.property.2
  exact (dist_triangle _ (x.val i) _).trans (add_le_add (hpx.trans hxy) (hx i))

/-- The chosen coordinate segments give a normalized segment in the ultralimit.
This construction works for every ultrafilter and includes coincident endpoint classes. -/
theorem existsUltralimitSegment
    (ω : Ultrafilter ℕ) (x y : AdmissibleSequence X o)
    (p : ∀ i, GeodesicSegment (x.val i) (y.val i)) :
    ∃ z : I → AdmissibleSequence X o,
      (∀ t i, (z t).val i = (p i).val t) ∧
      ∃ q : GeodesicSegment (ultralimitMk ω x) (ultralimitMk ω y),
        ∀ t, q.val t = ultralimitMk ω (z t) := by
  let z := ultralimitSegmentPoint p
  let f : I → Ultralimit ω X o := fun t => ultralimitMk ω (z t)
  have hdist (s t : I) :
      dist (f s) (f t) = dist s t * dist (ultralimitMk ω x) (ultralimitMk ω y) := by
    change dist (ultralimitMk ω (z s)) (ultralimitMk ω (z t)) = _
    rw [ultralimitDistMk, ultralimitDistMk]
    apply tendsto_nhds_unique (tendstoUltraDist ω (z s) (z t))
    have hcoord :
        (fun i => dist ((z s).val i) ((z t).val i)) =
          (fun i => dist s t * dist (x.val i) (y.val i)) :=
      funext fun i => (p i).property s t
    rw [hcoord]
    exact (tendstoUltraDist ω x y).const_mul (dist s t)
  have hf : Continuous f := by
    let L : ℝ≥0 := ⟨dist (ultralimitMk ω x) (ultralimitMk ω y), dist_nonneg⟩
    apply (LipschitzWith.of_dist_le_mul (K := L) (f := f) _).continuous
    intro s t
    rw [hdist, mul_comm]
    exact le_rfl
  have hzero : z 0 = x := Subtype.ext (funext fun i => (p i).val.source)
  have hone : z 1 = y := Subtype.ext (funext fun i => (p i).val.target)
  let q : Path (ultralimitMk ω x) (ultralimitMk ω y) :=
    { toFun := f
      continuous_toFun := hf
      source' := congrArg (ultralimitMk ω) hzero
      target' := congrArg (ultralimitMk ω) hone }
  exact ⟨z, fun _ _ => rfl, ⟨q, hdist⟩, fun _ => rfl⟩

/-- A free ultralimit of pointed geodesic metric spaces is geodesic. -/
theorem ultralimitGeodesic (o : ∀ i, X i) (ω : Ultrafilter ℕ) (_hω : FreeUltrafilter ω)
    (hX : ∀ i, Geodesic (X i)) : Geodesic (Ultralimit ω X o) := by
  apply SegmentLaws.geodesic_iff_normalized.mpr
  intro a b
  obtain ⟨x, rfl⟩ := ultralimitMkSurjective o ω a
  obtain ⟨y, rfl⟩ := ultralimitMkSurjective o ω b
  have hp (i : ℕ) : Nonempty (GeodesicSegment (x.val i) (y.val i)) :=
    SegmentLaws.geodesic_iff_normalized.mp (hX i) _ _
  obtain ⟨_, _, q, _⟩ := existsUltralimitSegment ω x y (fun i => Classical.choice (hp i))
  exact ⟨q⟩

end Geo05
