import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0102
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.InducedConnections

/-! Local connection calculus for C01.02 of GEO-07-01. -/

set_option autoImplicit false

namespace Geo0701.C0102

open P202.Geometry

universe u v w z t

theorem covOn_pointDerivative : Specs.Geo0701.C0102.covOn_pointDerivativeType.{u,v,w} :=
  ConnectionCalculus.covOn_pointDerivative

theorem pointDerivative_global : Specs.Geo0701.C0102.pointDerivative_globalType.{u,v,w} :=
  @ConnectionForms.pointDerivative_global

theorem connectionForm_smooth : Specs.Geo0701.C0102.connectionForm_smoothType.{u,v,w} :=
  ConnectionCalculus.connectionForm_smooth

theorem connectionForm_characterization :
    Specs.Geo0701.C0102.connectionForm_characterizationType.{u,v,w} :=
  ConnectionCalculus.connectionForm_characterization

theorem local_frame_formula : Specs.Geo0701.C0102.local_frame_formulaType.{u,v,w} :=
  ConnectionCalculus.local_frame_formula

theorem local_frame_synthesis : Specs.Geo0701.C0102.local_frame_synthesisType.{u,v,w} :=
  @ConnectionCalculus.local_frame_synthesis

theorem local_transition_inverse : Specs.Geo0701.C0102.local_transition_inverseType.{u,v,w} :=
  ConnectionCalculus.local_transition_inverse

theorem local_frame_transformation :
    Specs.Geo0701.C0102.local_frame_transformationType.{u,v,w} :=
  ConnectionCalculus.local_frame_transformation

theorem canonical_pullback_exists_unique :
    Specs.Geo0701.C0102.canonical_pullback_exists_uniqueType.{u,v,w} :=
  ConnectionCalculus.canonical_pullback_exists_unique

theorem pullbackSection_smooth :
    Specs.Geo0701.C0102.pullbackSection_smoothType.{u,v,w} := by
  intro n m r a b M N _ _ S T ι E _ _ _ B F hF s
  let P := P202.PullbackData.bundle B T F hF
  exact (PullbackConnections.pullSection B F hF P s).property

theorem curve_frame_formula : Specs.Geo0701.C0102.curve_frame_formulaType.{u,v,w} :=
  @ConnectionCalculus.curve_frame_formula

theorem segment_derivative : Specs.Geo0701.C0102.segment_derivativeType.{u,v,w} :=
  ConnectionCalculus.segment_derivative

theorem curve_derivative_section : Specs.Geo0701.C0102.curve_derivative_sectionType.{u,v,w} :=
  @ConnectionCalculus.curve_derivative_section

theorem covariantDerivativeWithin_reparam :
    Specs.Geo0701.C0102.covariantDerivativeWithin_reparamType.{u,v,w} :=
  ConnectionCalculus.covariantDerivativeWithin_reparam

theorem dual_bundle_exists : Specs.Geo0701.C0102.dual_bundle_existsType.{u,v,w} :=
  SmoothManifolds.BundleOperations.exists_dual

theorem dual_exists_unique : Specs.Geo0701.C0102.dual_exists_uniqueType.{u,v,w} :=
  InducedConnections.dual_exists_unique

theorem tensor_bundle_exists : Specs.Geo0701.C0102.tensor_bundle_existsType.{u,v,w,z,t} :=
  SmoothManifolds.BundleOperations.exists_tensor

theorem tensor_exists_unique : Specs.Geo0701.C0102.tensor_exists_uniqueType.{u,v,w,z,t} :=
  InducedConnections.tensor_exists_unique

theorem tensorSection_smooth : Specs.Geo0701.C0102.tensorSection_smoothType.{u,v,w,z,t} :=
  @InducedConnections.tensorSection_smooth

theorem balanced_product_derivative :
    Specs.Geo0701.C0102.balanced_product_derivativeType.{u,v,w,z,t} :=
  InducedConnections.balanced_product_derivative

theorem evaluation_contraction_smooth :
    Specs.Geo0701.C0102.evaluation_contraction_smoothType.{u,v,w} :=
  @InducedConnections.evaluation_contraction_smooth

theorem evaluation_contraction_derivative :
    Specs.Geo0701.C0102.evaluation_contraction_derivativeType.{u,v,w} :=
  @InducedConnections.evaluation_contraction_derivative

theorem mixed_calculus_exists : Specs.Geo0701.C0102.mixed_calculus_existsType.{u,v,w} :=
  InducedConnections.mixed_calculus_exists

end Geo0701.C0102
