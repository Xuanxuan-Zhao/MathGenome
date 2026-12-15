import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Cone
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.ScaleGeodesic
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.UltraGeodesic
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.ConeGeodesic

open Filter unitInterval

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X] {o : ℕ → X} {r : ℕ → ℝ}

/-- Geodesicity passes from a metric space to each of its asymptotic cones. -/
theorem coneGeodesic (o : ℕ → X) (r : ℕ → ℝ)
    (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω) (hr : ∀ i, 0 < r i)
    (hrInf : Tendsto r atTop atTop) (hX : Geodesic X) :
    Geodesic (Cone ω X o r hω hr hrInf) :=
  ultralimitGeodesic (fun i => Scaled.equiv X (r i) (hr i) (o i)) ω hω
    (fun i => (ScaleGeodesic.geodesic_iff (hr i)).2 hX)

/-- Evaluate the chosen segments in the original space at a common parameter.
The resulting sequence is admissible and its classes form a cone segment. -/
theorem existsConeSegment (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω)
    (hr : ∀ i, 0 < r i) (hrInf : Tendsto r atTop atTop) (x y : ConeSequence X o r)
    (p : ∀ i, GeodesicSegment (x.val i) (y.val i)) :
    ∃ z : I → ConeSequence X o r,
      (∀ t i, (z t).val i = (p i).val t) ∧
      ∃ q : GeodesicSegment (coneMk ω hω hr hrInf x) (coneMk ω hω hr hrInf y),
        ∀ t, q.val t = coneMk ω hω hr hrInf (z t) := by
  let e := coneSequenceEquiv (X := X) (o := o) hr
  have hscaled (i : ℕ) :
      ∃ s : GeodesicSegment ((e x).val i) ((e y).val i),
        ∀ t : I, s.val t = Scaled.equiv X (r i) (hr i) ((p i).val t) := by
    obtain ⟨E, hE⟩ := ScaleGeodesic.segment_equiv (hr i) (x.val i) (y.val i)
    exact ⟨E (p i), hE (p i)⟩
  choose s hs using hscaled
  obtain ⟨w, hw, q, hq⟩ := existsUltralimitSegment ω (e x) (e y) s
  refine ⟨fun t => e.symm (w t), ?_, q, ?_⟩
  · intro t i
    change ((w t).val i).unscaled = (p i).val t
    rw [hw, hs]
    rfl
  · intro t
    change q.val t = ultralimitMk ω (e (e.symm (w t)))
    rw [e.apply_symm_apply, hq]

end Geo05
