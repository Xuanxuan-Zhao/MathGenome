import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.UltraGeodesic
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KCatChoice

open Filter
open scoped Topology

namespace Geo05

universe u

/-- The ultralimit of a pointed sequence of CAT(0) spaces is CAT(0). -/
theorem ultralimitCatZero {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (ω : Ultrafilter ℕ) (_hω : FreeUltrafilter ω)
    (hX : ∀ i, CAT 0 (X i)) : CAT 0 (Ultralimit ω X o) := by
  apply KCatChoice.cat_zero_of_exists_segmentSquaredDistanceComparison
  intro a b
  obtain ⟨x, rfl⟩ := ultralimitMkSurjective o ω a
  obtain ⟨y, rfl⟩ := ultralimitMkSurjective o ω b
  let p (i : ℕ) : GeodesicSegment (x.val i) (y.val i) :=
    Classical.choice (geodesic_iff_normalized.mp
      (KCatCriterion.geodesic_of_cat_zero (hX i)) _ _)
  obtain ⟨v, hv, q, hq⟩ := existsUltralimitSegment ω x y p
  refine ⟨q, ?_⟩
  intro z t
  obtain ⟨w, rfl⟩ := ultralimitMkSurjective o ω z
  rw [hq t]
  simp only [ultralimitDistMk]
  have hleft := (tendstoUltraDist ω w (v t)).pow 2
  have hright :=
    (((tendstoUltraDist ω w x).pow 2).const_mul (1 - (t : ℝ))).add
      (((tendstoUltraDist ω w y).pow 2).const_mul (t : ℝ)) |>.sub
        (((tendstoUltraDist ω x y).pow 2).const_mul ((t : ℝ) * (1 - (t : ℝ))))
  apply le_of_tendsto_of_tendsto' hleft hright
  intro i
  simpa only [hv t i] using
    KCatCriterion.squaredDistanceComparison_of_cat_zero (hX i) (w.val i) (p i) t

end Geo05
