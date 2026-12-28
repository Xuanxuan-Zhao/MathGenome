import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DetOrientation
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.Equivalences

noncomputable section
namespace JointTopology.DetOrientation
universe u v w

abbrev SmoothOrientation_conditional : DetData.SmoothOrientationType.{u} :=
  DetData.SmoothOrientationValue.{u}

abbrev LocalSigns_conditional : DetData.LocalSignsType.{u} :=
  DetData.LocalSignsValue.{u}

abbrev IsBoundaryOrientation_conditional : DetData.IsBoundaryOrientationType.{u} :=
  DetData.IsBoundaryOrientationValue.{u}

abbrev IsOrderedProduct_conditional : DetData.IsOrderedProductType.{u} :=
  DetData.IsOrderedProductValue.{u}

abbrev NormalFirst_conditional : DetData.NormalFirstType.{u,v,w} :=
  DetData.NormalFirstValue.{u,v,w}

abbrev IsInclusionDifferential_conditional : DetData.IsInclusionDifferentialType.{u,v} :=
  DetData.IsInclusionDifferentialValue.{u,v}

abbrev NormalFiber_conditional : DetData.NormalFiberType.{u,v} :=
  DetData.NormalFiberValue.{u,v}

abbrev Coorientation_conditional : DetData.CoorientationType.{u,v} :=
  DetData.CoorientationValue.{u,v}

abbrev IsInducedCoorientation_conditional : DetData.IsInducedCoorientationType.{u,v} :=
  DetData.IsInducedCoorientationValue.{u,v}

theorem signed_charts_conditional : DetData.signed_chartsType.{u} :=
  SmoothManifolds.OrientationResults.signed_charts.{u}

theorem signed_orientation_conditional : DetData.signed_orientationType.{u} :=
  SmoothManifolds.OrientationResults.signed_orientation.{u}

theorem transition_jacobian_conditional : DetData.transition_jacobianType.{u} :=
  SmoothManifolds.OrientationResults.transition_jacobian.{u}

theorem zero_dimension_conditional : DetData.zero_dimensionType.{u} :=
  SmoothManifolds.OrientationResults.zero_dimension.{u}

end JointTopology.DetOrientation

universe v8_closure_bd59461af2fa54ae_u0 v8_closure_bd59461af2fa54ae_u1 v8_closure_bd59461af2fa54ae_u2
abbrev _root_.«JointTopology».«DetOrientation».«Coorientation» : _root_.«JointTopology».«DetData».«CoorientationType».{v8_closure_bd59461af2fa54ae_u0, v8_closure_bd59461af2fa54ae_u1} :=
  @_root_.«JointTopology».«DetOrientation».«Coorientation_conditional».{v8_closure_bd59461af2fa54ae_u0, v8_closure_bd59461af2fa54ae_u1}
abbrev _root_.«JointTopology».«DetOrientation».«IsBoundaryOrientation» : _root_.«JointTopology».«DetData».«IsBoundaryOrientationType».{v8_closure_bd59461af2fa54ae_u0} :=
  @_root_.«JointTopology».«DetOrientation».«IsBoundaryOrientation_conditional».{v8_closure_bd59461af2fa54ae_u0}
abbrev _root_.«JointTopology».«DetOrientation».«IsInclusionDifferential» : _root_.«JointTopology».«DetData».«IsInclusionDifferentialType».{v8_closure_bd59461af2fa54ae_u0, v8_closure_bd59461af2fa54ae_u1} :=
  @_root_.«JointTopology».«DetOrientation».«IsInclusionDifferential_conditional».{v8_closure_bd59461af2fa54ae_u0, v8_closure_bd59461af2fa54ae_u1}
abbrev _root_.«JointTopology».«DetOrientation».«IsInducedCoorientation» : _root_.«JointTopology».«DetData».«IsInducedCoorientationType».{v8_closure_bd59461af2fa54ae_u0, v8_closure_bd59461af2fa54ae_u1} :=
  @_root_.«JointTopology».«DetOrientation».«IsInducedCoorientation_conditional».{v8_closure_bd59461af2fa54ae_u0, v8_closure_bd59461af2fa54ae_u1}
abbrev _root_.«JointTopology».«DetOrientation».«IsOrderedProduct» : _root_.«JointTopology».«DetData».«IsOrderedProductType».{v8_closure_bd59461af2fa54ae_u0} :=
  @_root_.«JointTopology».«DetOrientation».«IsOrderedProduct_conditional».{v8_closure_bd59461af2fa54ae_u0}
abbrev _root_.«JointTopology».«DetOrientation».«LocalSigns» : _root_.«JointTopology».«DetData».«LocalSignsType».{v8_closure_bd59461af2fa54ae_u0} :=
  @_root_.«JointTopology».«DetOrientation».«LocalSigns_conditional».{v8_closure_bd59461af2fa54ae_u0}
abbrev _root_.«JointTopology».«DetOrientation».«NormalFiber» : _root_.«JointTopology».«DetData».«NormalFiberType».{v8_closure_bd59461af2fa54ae_u0, v8_closure_bd59461af2fa54ae_u1} :=
  @_root_.«JointTopology».«DetOrientation».«NormalFiber_conditional».{v8_closure_bd59461af2fa54ae_u0, v8_closure_bd59461af2fa54ae_u1}
abbrev _root_.«JointTopology».«DetOrientation».«NormalFirst» : _root_.«JointTopology».«DetData».«NormalFirstType».{v8_closure_bd59461af2fa54ae_u0, v8_closure_bd59461af2fa54ae_u1, v8_closure_bd59461af2fa54ae_u2} :=
  @_root_.«JointTopology».«DetOrientation».«NormalFirst_conditional».{v8_closure_bd59461af2fa54ae_u0, v8_closure_bd59461af2fa54ae_u1, v8_closure_bd59461af2fa54ae_u2}
abbrev _root_.«JointTopology».«DetOrientation».«SmoothOrientation» : _root_.«JointTopology».«DetData».«SmoothOrientationType».{v8_closure_bd59461af2fa54ae_u0} :=
  @_root_.«JointTopology».«DetOrientation».«SmoothOrientation_conditional».{v8_closure_bd59461af2fa54ae_u0}
theorem _root_.«JointTopology».«DetOrientation».«signed_charts» : _root_.«JointTopology».«DetData».«signed_chartsType».{v8_closure_bd59461af2fa54ae_u0} :=
  @_root_.«JointTopology».«DetOrientation».«signed_charts_conditional».{v8_closure_bd59461af2fa54ae_u0}
theorem _root_.«JointTopology».«DetOrientation».«signed_orientation» : _root_.«JointTopology».«DetData».«signed_orientationType».{v8_closure_bd59461af2fa54ae_u0} :=
  @_root_.«JointTopology».«DetOrientation».«signed_orientation_conditional».{v8_closure_bd59461af2fa54ae_u0}
theorem _root_.«JointTopology».«DetOrientation».«transition_jacobian» : _root_.«JointTopology».«DetData».«transition_jacobianType».{v8_closure_bd59461af2fa54ae_u0} :=
  @_root_.«JointTopology».«DetOrientation».«transition_jacobian_conditional».{v8_closure_bd59461af2fa54ae_u0}
theorem _root_.«JointTopology».«DetOrientation».«zero_dimension» : _root_.«JointTopology».«DetData».«zero_dimensionType».{v8_closure_bd59461af2fa54ae_u0} :=
  @_root_.«JointTopology».«DetOrientation».«zero_dimension_conditional».{v8_closure_bd59461af2fa54ae_u0}
