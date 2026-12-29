import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPoissonData

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace A056

namespace GPoissonData

abbrev PointConfig := @A056.PointConfig
abbrev pointCount := @A056.pointCount
abbrev IsHomogeneousPoisson := @A056.IsHomogeneousPoisson
abbrev pointSites := @A056.pointSites
abbrev geometricGraph := @A056.geometricGraph
abbrev geometricEdgeCount := @A056.geometricEdgeCount
abbrev sampleEdgeCount := @A056.sampleEdgeCount
abbrev windowEdgeCount := @A056.windowEdgeCount
abbrev booleanCoverage := @A056.booleanCoverage

end GPoissonData

variable {d : ℕ} (ξ : PointConfig d) {W : Set (E d)}

theorem pointCount_cast (hW : MeasurableSet W) (hb : Bornology.IsBounded W) :
    (pointCount ξ W : ℝ≥0∞) = ξ.val W := by
  obtain ⟨n, x, hx⟩ := ξ.property W hW hb
  have h : ξ.val W = n := by
    rw [← Measure.restrict_apply_univ, hx, Measure.finsetSum_apply]
    simp
  simp [pointCount, h]

theorem finite_windowSites (hW : MeasurableSet W) (hb : Bornology.IsBounded W) :
    (W ∩ pointSites ξ).Finite := by
  obtain ⟨n, x, hx⟩ := ξ.property W hW hb
  refine (Set.finite_range x).subset ?_
  rintro y ⟨hy, hsite⟩
  by_contra hyx
  apply hsite
  have he : ξ.val.restrict W {y} = ξ.val {y} := by
    rw [Measure.restrict_apply (measurableSet_singleton y),
      Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hy)]
  rw [← he, hx, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hn : x i ∉ ({y} : Set (E d)) := fun h => hyx ⟨i, h⟩
  rw [Measure.dirac_apply, Set.indicator_of_notMem hn]

end A056
