import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C01_03_Projection
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C01_03_Volume
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C01_03

namespace JointGeometry.GEO03

/-- Euclidean projection, attained squared distance between affine flats,
and unsigned and signed parallelotope volume formulas. -/
theorem euclidean_projection_distance_and_gram_volume :
    Specs.GEO03.EuclideanProjectionDistanceAndGramVolume := by
  intro V _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P _ _ a X U
    exact translatedFlat_projection_unique_nearest a X U
  · intro P _ _ a b U W
    exact translatedFlats_squared_distance a b U W
  · intro k v
    exact parallelotope_volume_sq v
  · intro k v
    exact det_gram_pos_iff v
  · intro k _ o v b hb
    exact signed_parallelotope_volume_eq_det o v b hb

end JointGeometry.GEO03
