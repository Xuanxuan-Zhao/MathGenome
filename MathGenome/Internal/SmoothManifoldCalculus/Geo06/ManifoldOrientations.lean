import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldOrientations
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.Equivalences

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothBundleOperations
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentBundleRealization
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentBundleStructure
/-! Conditional derivations for the determinant-line descriptions of C05.01.
The pinned orientation theorems use the same rays and chart signs as the Specs.
The smooth bundle realization uses the frozen tangent and exterior interfaces. -/

set_option autoImplicit false

namespace Geo06.ManifoldOrientations

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.OrientationData
open _root_.Specs.Geo06.ManifoldOrientations

universe u

abbrev DeterminantLine_conditional : DeterminantLineType.{u} :=
  @DeterminantLineValue.{u}

abbrev RayField_conditional : RayFieldType.{u} :=
  @RayFieldValue.{u}

abbrev Orientation_conditional : OrientationType.{u} :=
  @OrientationValue.{u}

abbrev SignedCharts_conditional : SignedChartsType.{u} :=
  @SignedChartsValue.{u}

abbrev LocalGenerators_conditional : LocalGeneratorsType.{u} :=
  @LocalGeneratorsValue.{u}

theorem determinant_finrank_conditional : determinant_finrankType.{u} :=
  OrientationResults.determinant_finrank

set_option maxHeartbeats 800000 in
/-- The exterior-bundle coordinates agree on every vector, since agreement on
decomposable wedges determines the whole linear map. -/
theorem determinant_bundle_conditional
    (tangent : Specs.Geo06.TangentBundleStructure.exists_bundleType.{u})
    (realize : Specs.Geo06.TangentBundleRealization.exists_tangentRealizationType.{u})
    (exterior : Specs.Geo06.SmoothBundleOperations.exists_exteriorType.{u, u, u}) :
    determinant_bundleType.{u} := by
  intro n a M _ S
  obtain ⟨TB⟩ := tangent S
  obtain ⟨R⟩ := realize S TB
  let := R.space.topology
  obtain ⟨D, hModel⟩ := exterior R.space.bundle n
  let := D.space.topology
  refine ⟨TB, R, D, hModel, ?_⟩
  intro c p v
  let e := D.space.bundle.trivialization c
  have hp : p.val ∈ R.space.bundle.baseSet c := by
    rw [R.baseSet c]
    exact p.property
  have he : p.val ∈ e.baseSet := by
    change p.val ∈ (D.space.bundle.trivialization c).baseSet
    rw [D.space.bundle.trivialization_baseSet, D.baseSet c]
    exact hp
  let := D.space.bundle.linear c
  let φ := (e.linearEquivAt ℝ p.val he).toLinearMap
  let ψ := D.modelEquiv.toLinearMap.comp
    (determinantCoordinates TB.fiberCoordinates c.val c.property p).toLinearMap
  have hφψ : φ = ψ := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    change (e ⟨p.val, exteriorPower.ιMulti ℝ n w⟩).2 =
      D.modelEquiv (exteriorPower.map n
        (TB.fiberCoordinates.equiv c.val c.property p.val p.property).toLinearMap
        (exteriorPower.ιMulti ℝ n w))
    rw [D.coordinates c p.val hp, exteriorPower.map_apply_ιMulti]
    apply congrArg (fun ws => D.modelEquiv (exteriorPower.ιMulti ℝ n ws))
    funext j
    exact R.coordinates c p.val p.property (w j)
  exact DFunLike.congr_fun hφψ v

theorem smooth_generators_conditional : smooth_generatorsType.{u} :=
  OrientationResults.smooth_generators

theorem generators_orientation_conditional : generators_orientationType.{u} :=
  OrientationResults.generators_orientation

theorem signed_charts_conditional : signed_chartsType.{u} :=
  OrientationResults.signed_charts

theorem signed_orientation_conditional : signed_orientationType.{u} :=
  OrientationResults.signed_orientation

theorem transition_jacobian_conditional
    (jacobian : Specs.Geo06.TangentBundleStructure.transition_jacobianType.{u}) :
    transition_jacobianType.{u} := by
  intro n a M _ S K c d hc hd p U F hU hpU hF hrep
  unfold transitionDeterminant
  apply congrArg LinearMap.det
  apply LinearMap.ext
  intro v
  simpa using jacobian S K c d hc hd p.val p.property.1 p.property.2
    U F hU hpU hF hrep ((K.equiv c hc p.val p.property.1).symm v)

theorem comparison_conditional : comparisonType.{u} :=
  OrientationResults.comparison

theorem connected_two_conditional : connected_twoType.{u} :=
  OrientationResults.connected_two

theorem zero_dimension_conditional : zero_dimensionType.{u} :=
  OrientationResults.zero_dimension

theorem empty_conditional : emptyType.{u} :=
  OrientationResults.empty

end Geo06.ManifoldOrientations

universe v8_closure_8a83d71a65e4bfeb_u0
abbrev _root_.«Geo06».«ManifoldOrientations».«DeterminantLine» : _root_.«Specs».«Geo06».«ManifoldOrientations».«DeterminantLineType».{v8_closure_8a83d71a65e4bfeb_u0} :=
  @_root_.«Geo06».«ManifoldOrientations».«DeterminantLine_conditional».{v8_closure_8a83d71a65e4bfeb_u0}
abbrev _root_.«Geo06».«ManifoldOrientations».«LocalGenerators» : _root_.«Specs».«Geo06».«ManifoldOrientations».«LocalGeneratorsType».{v8_closure_8a83d71a65e4bfeb_u0} :=
  @_root_.«Geo06».«ManifoldOrientations».«LocalGenerators_conditional».{v8_closure_8a83d71a65e4bfeb_u0}
abbrev _root_.«Geo06».«ManifoldOrientations».«Orientation» : _root_.«Specs».«Geo06».«ManifoldOrientations».«OrientationType».{v8_closure_8a83d71a65e4bfeb_u0} :=
  @_root_.«Geo06».«ManifoldOrientations».«Orientation_conditional».{v8_closure_8a83d71a65e4bfeb_u0}
abbrev _root_.«Geo06».«ManifoldOrientations».«RayField» : _root_.«Specs».«Geo06».«ManifoldOrientations».«RayFieldType».{v8_closure_8a83d71a65e4bfeb_u0} :=
  @_root_.«Geo06».«ManifoldOrientations».«RayField_conditional».{v8_closure_8a83d71a65e4bfeb_u0}
abbrev _root_.«Geo06».«ManifoldOrientations».«SignedCharts» : _root_.«Specs».«Geo06».«ManifoldOrientations».«SignedChartsType».{v8_closure_8a83d71a65e4bfeb_u0} :=
  @_root_.«Geo06».«ManifoldOrientations».«SignedCharts_conditional».{v8_closure_8a83d71a65e4bfeb_u0}
theorem _root_.«Geo06».«ManifoldOrientations».«comparison» : _root_.«Specs».«Geo06».«ManifoldOrientations».«comparisonType».{v8_closure_8a83d71a65e4bfeb_u0} :=
  @_root_.«Geo06».«ManifoldOrientations».«comparison_conditional».{v8_closure_8a83d71a65e4bfeb_u0}
theorem _root_.«Geo06».«ManifoldOrientations».«connected_two» : _root_.«Specs».«Geo06».«ManifoldOrientations».«connected_twoType».{v8_closure_8a83d71a65e4bfeb_u0} :=
  @_root_.«Geo06».«ManifoldOrientations».«connected_two_conditional».{v8_closure_8a83d71a65e4bfeb_u0}
theorem _root_.«Geo06».«ManifoldOrientations».«determinant_bundle» : _root_.«Specs».«Geo06».«ManifoldOrientations».«determinant_bundleType».{v8_closure_8a83d71a65e4bfeb_u0} :=
  @_root_.«Geo06».«ManifoldOrientations».«determinant_bundle_conditional».{v8_closure_8a83d71a65e4bfeb_u0} (@_root_.«Geo06».«TangentBundleStructure».«exists_bundle».{v8_closure_8a83d71a65e4bfeb_u0}) (@_root_.«Geo06».«TangentBundleRealization».«exists_tangentRealization».{v8_closure_8a83d71a65e4bfeb_u0}) (@_root_.«Geo06».«SmoothBundleOperations».«exists_exterior».{v8_closure_8a83d71a65e4bfeb_u0, v8_closure_8a83d71a65e4bfeb_u0, v8_closure_8a83d71a65e4bfeb_u0})
theorem _root_.«Geo06».«ManifoldOrientations».«determinant_finrank» : _root_.«Specs».«Geo06».«ManifoldOrientations».«determinant_finrankType».{v8_closure_8a83d71a65e4bfeb_u0} :=
  @_root_.«Geo06».«ManifoldOrientations».«determinant_finrank_conditional».{v8_closure_8a83d71a65e4bfeb_u0}
theorem _root_.«Geo06».«ManifoldOrientations».«empty» : _root_.«Specs».«Geo06».«ManifoldOrientations».«emptyType».{v8_closure_8a83d71a65e4bfeb_u0} :=
  @_root_.«Geo06».«ManifoldOrientations».«empty_conditional».{v8_closure_8a83d71a65e4bfeb_u0}
theorem _root_.«Geo06».«ManifoldOrientations».«generators_orientation» : _root_.«Specs».«Geo06».«ManifoldOrientations».«generators_orientationType».{v8_closure_8a83d71a65e4bfeb_u0} :=
  @_root_.«Geo06».«ManifoldOrientations».«generators_orientation_conditional».{v8_closure_8a83d71a65e4bfeb_u0}
theorem _root_.«Geo06».«ManifoldOrientations».«signed_charts» : _root_.«Specs».«Geo06».«ManifoldOrientations».«signed_chartsType».{v8_closure_8a83d71a65e4bfeb_u0} :=
  @_root_.«Geo06».«ManifoldOrientations».«signed_charts_conditional».{v8_closure_8a83d71a65e4bfeb_u0}
theorem _root_.«Geo06».«ManifoldOrientations».«signed_orientation» : _root_.«Specs».«Geo06».«ManifoldOrientations».«signed_orientationType».{v8_closure_8a83d71a65e4bfeb_u0} :=
  @_root_.«Geo06».«ManifoldOrientations».«signed_orientation_conditional».{v8_closure_8a83d71a65e4bfeb_u0}
theorem _root_.«Geo06».«ManifoldOrientations».«smooth_generators» : _root_.«Specs».«Geo06».«ManifoldOrientations».«smooth_generatorsType».{v8_closure_8a83d71a65e4bfeb_u0} :=
  @_root_.«Geo06».«ManifoldOrientations».«smooth_generators_conditional».{v8_closure_8a83d71a65e4bfeb_u0}
theorem _root_.«Geo06».«ManifoldOrientations».«transition_jacobian» : _root_.«Specs».«Geo06».«ManifoldOrientations».«transition_jacobianType».{v8_closure_8a83d71a65e4bfeb_u0} :=
  @_root_.«Geo06».«ManifoldOrientations».«transition_jacobian_conditional».{v8_closure_8a83d71a65e4bfeb_u0} (@_root_.«Geo06».«TangentBundleStructure».«transition_jacobian».{v8_closure_8a83d71a65e4bfeb_u0})
theorem _root_.«Geo06».«ManifoldOrientations».«zero_dimension» : _root_.«Specs».«Geo06».«ManifoldOrientations».«zero_dimensionType».{v8_closure_8a83d71a65e4bfeb_u0} :=
  @_root_.«Geo06».«ManifoldOrientations».«zero_dimension_conditional».{v8_closure_8a83d71a65e4bfeb_u0}
