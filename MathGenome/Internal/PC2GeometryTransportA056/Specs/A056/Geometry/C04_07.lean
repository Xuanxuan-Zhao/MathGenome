import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSurfaceVariation
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBoundaryArea

open MeasureTheory
namespace A056.Geometry.C04_07Spec

def surface_boundary : Prop :=
  ∀ {m : ℕ}, 1 ≤ m → ∀ K : ConvexBody (E (m+1)),
    (interior (K : Set (E (m+1)))).Nonempty →
    (mixedAreaMeasure (fun _ : Fin m => K) :
      Measure (Metric.sphere (0 : E (m+1)) 1)) Set.univ =
      H (m : ℝ) (frontier (K : Set (E (m+1))))

open GMixedMeasureSpec GSurfaceVariationSpec in
def mixed_area_and_variation : Prop :=
  mixedAreaMeasure_iff.{0} ∧ continuous_mixedAreaMeasure.{0} ∧
  mixedAreaMeasure_symmetric.{0} ∧ mixedAreaMeasure_add.{0} ∧
  mixedAreaMeasure_smul.{0} ∧ mixedAreaMeasure_translate.{0} ∧
  mixedAreaMeasure_orthogonal.{0} ∧ mixedAreaMeasure_centroid.{0} ∧
  surface_firstVariation.{0} ∧ surface_mass.{0} ∧ surface_poly.{0} ∧
  surface_boundary

end A056.Geometry.C04_07Spec
