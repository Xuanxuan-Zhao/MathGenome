import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Cone
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.ScaleGeodesic
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KCatCriterion
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.UltraCat

open Filter

namespace Geo05

universe u

/-- Dividing the metric by a positive real preserves CAT(0). -/
theorem scaledCatZero {X : Type u} [MetricSpace X] {r : ℝ} (hr : 0 < r)
    (hX : CAT 0 X) : CAT 0 (Scaled X r hr) := by
  have hg := (ScaleGeodesic.geodesic_iff hr).mpr (KCatCriterion.geodesic_of_cat_zero hX)
  apply (KCatCriterion.cat_zero_iff_squaredDistanceComparison hg).mpr
  intro z a b p t
  rcases (Scaled.equiv X r hr).surjective z with ⟨z, rfl⟩
  rcases (Scaled.equiv X r hr).surjective a with ⟨a, rfl⟩
  rcases (Scaled.equiv X r hr).surjective b with ⟨b, rfl⟩
  obtain ⟨E, hEval⟩ := ScaleGeodesic.segment_equiv hr a b
  rcases E.surjective p with ⟨q, rfl⟩
  have h := KCatCriterion.squaredDistanceComparison_of_cat_zero hX z q t
  simp only [hEval, Scaled.dist_equiv, div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
  exact (div_le_div_iff_of_pos_right (pow_pos hr 2)).mpr h

/-- The asymptotic cone of a CAT(0) space at any moving basepoints is CAT(0). -/
theorem coneCatZero {X : Type u} [MetricSpace X] (o : ℕ → X) (r : ℕ → ℝ)
    (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω) (hr : ∀ i, 0 < r i)
    (hrInf : Tendsto r atTop atTop) (hX : CAT 0 X) :
    CAT 0 (Cone ω X o r hω hr hrInf) :=
  ultralimitCatZero (X := fun i => Scaled X (r i) (hr i))
    (fun i => Scaled.equiv X (r i) (hr i) (o i)) ω hω
    (fun i => scaledCatZero (hr i) hX)

end Geo05
