import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Characteristic_UniverseComparison
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Characteristic_BundleAlgebra
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Characteristic_BoundaryExtension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Characteristic_SmallDescent

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Characteristic_UniverseComparison
namespace JointGeometry.Characteristic

universe u v

noncomputable def monomialSymmetric_conditional : Specs.monomialSymmetric_type.{u} :=
  @Specs.monomialSymmetric.{u}

noncomputable def elementaryExpression_conditional : Specs.elementaryExpression_type :=
  Specs.elementaryExpression

noncomputable def bundleClass_conditional : Specs.bundleClass_type.{u, v} :=
  @Specs.bundleClass.{u, v}

noncomputable def powerSum_conditional : Specs.powerSum_type.{u, v} :=
  @Specs.powerSum.{u, v}

noncomputable def tangentClass_conditional : Specs.tangentClass_type.{u} :=
  @Specs.tangentClass.{u}

noncomputable def characteristicNumber_conditional : Specs.characteristicNumber_type.{u} :=
  @Specs.characteristicNumber.{u}

noncomputable def zeroBundleClass_conditional : Specs.zeroBundleClass_type.{u} :=
  @Specs.zeroBundleClass.{u}

theorem elementaryExpression_spec_conditional : Specs.elementaryExpression_spec_type :=
  BundleAlgebra.elementaryExpression_spec

theorem zeroExtension_conditional : Specs.zeroExtension_type :=
  BundleAlgebra.zeroExtension

theorem rootExpansion_conditional : Specs.rootExpansion_type.{u, v} :=
  BundleAlgebra.rootExpansion.{u, v}

theorem powerSumRoots_conditional : Specs.powerSumRoots_type.{u} :=
  BundleAlgebra.powerSumRoots.{u}

theorem bundleDegree_conditional : Specs.bundleDegree_type.{u, v} :=
  BundleAlgebra.bundleDegree.{u, v}

theorem bundleSum_conditional : Specs.bundleSum_type.{u, v} :=
  BundleAlgebra.bundleSum.{u, v}

theorem powerSumAdd_conditional : Specs.powerSumAdd_type.{u, v} :=
  BundleAlgebra.powerSumAdd.{u, v}

theorem zeroBundleClass_eq_conditional : Specs.zeroBundleClass_eq_type.{u} :=
  BundleAlgebra.zeroBundleClass_eq.{u}

/-- The functional on the geometric quotient evaluates the tangent characteristic number
of any closed manifold once that number is identified across carrier universes. -/
theorem bordismFunctional_conditional
    (compare : UniverseComparisonSpecs.representativeNumber_eq_characteristicNumber_universe_type.{u}) :
    Specs.bordismFunctional_type.{u} := by
  intro d lam G _ hzero hadd
  obtain ⟨L, hL⟩ := SmallDescent.representativeNumber_descends_of_boundary_extension
    boundaryTangentClass_extends.{0} d lam G hzero hadd
  refine ⟨L, ?_⟩
  intro a M _ S hS A hD
  obtain ⟨D⟩ := hD
  exact (hL A).trans (compare S hS A D lam)

end JointGeometry.Characteristic

universe v8_closure_98928a43bc396ed7_u0 v8_closure_98928a43bc396ed7_u1
theorem _root_.«JointGeometry».«Characteristic».«bordismFunctional» : _root_.«JointGeometry».«Characteristic».«Specs».«bordismFunctional_type».{v8_closure_98928a43bc396ed7_u0} :=
  @_root_.«JointGeometry».«Characteristic».«bordismFunctional_conditional».{v8_closure_98928a43bc396ed7_u0} (@_root_.«JointGeometry».«Characteristic».«UniverseComparison».«representativeNumber_eq_characteristicNumber_universe».{v8_closure_98928a43bc396ed7_u0})
noncomputable def _root_.«JointGeometry».«Characteristic».«bundleClass» : _root_.«JointGeometry».«Characteristic».«Specs».«bundleClass_type».{v8_closure_98928a43bc396ed7_u0, v8_closure_98928a43bc396ed7_u1} :=
  @_root_.«JointGeometry».«Characteristic».«bundleClass_conditional».{v8_closure_98928a43bc396ed7_u0, v8_closure_98928a43bc396ed7_u1}
theorem _root_.«JointGeometry».«Characteristic».«bundleDegree» : _root_.«JointGeometry».«Characteristic».«Specs».«bundleDegree_type».{v8_closure_98928a43bc396ed7_u0, v8_closure_98928a43bc396ed7_u1} :=
  @_root_.«JointGeometry».«Characteristic».«bundleDegree_conditional».{v8_closure_98928a43bc396ed7_u0, v8_closure_98928a43bc396ed7_u1}
theorem _root_.«JointGeometry».«Characteristic».«bundleSum» : _root_.«JointGeometry».«Characteristic».«Specs».«bundleSum_type».{v8_closure_98928a43bc396ed7_u0, v8_closure_98928a43bc396ed7_u1} :=
  @_root_.«JointGeometry».«Characteristic».«bundleSum_conditional».{v8_closure_98928a43bc396ed7_u0, v8_closure_98928a43bc396ed7_u1}
noncomputable def _root_.«JointGeometry».«Characteristic».«characteristicNumber» : _root_.«JointGeometry».«Characteristic».«Specs».«characteristicNumber_type».{v8_closure_98928a43bc396ed7_u0} :=
  @_root_.«JointGeometry».«Characteristic».«characteristicNumber_conditional».{v8_closure_98928a43bc396ed7_u0}
noncomputable def _root_.«JointGeometry».«Characteristic».«elementaryExpression» : _root_.«JointGeometry».«Characteristic».«Specs».«elementaryExpression_type» :=
  @_root_.«JointGeometry».«Characteristic».«elementaryExpression_conditional»
theorem _root_.«JointGeometry».«Characteristic».«elementaryExpression_spec» : _root_.«JointGeometry».«Characteristic».«Specs».«elementaryExpression_spec_type» :=
  @_root_.«JointGeometry».«Characteristic».«elementaryExpression_spec_conditional»
noncomputable def _root_.«JointGeometry».«Characteristic».«monomialSymmetric» : _root_.«JointGeometry».«Characteristic».«Specs».«monomialSymmetric_type».{v8_closure_98928a43bc396ed7_u0} :=
  @_root_.«JointGeometry».«Characteristic».«monomialSymmetric_conditional».{v8_closure_98928a43bc396ed7_u0}
noncomputable def _root_.«JointGeometry».«Characteristic».«powerSum» : _root_.«JointGeometry».«Characteristic».«Specs».«powerSum_type».{v8_closure_98928a43bc396ed7_u0, v8_closure_98928a43bc396ed7_u1} :=
  @_root_.«JointGeometry».«Characteristic».«powerSum_conditional».{v8_closure_98928a43bc396ed7_u0, v8_closure_98928a43bc396ed7_u1}
theorem _root_.«JointGeometry».«Characteristic».«powerSumAdd» : _root_.«JointGeometry».«Characteristic».«Specs».«powerSumAdd_type».{v8_closure_98928a43bc396ed7_u0, v8_closure_98928a43bc396ed7_u1} :=
  @_root_.«JointGeometry».«Characteristic».«powerSumAdd_conditional».{v8_closure_98928a43bc396ed7_u0, v8_closure_98928a43bc396ed7_u1}
theorem _root_.«JointGeometry».«Characteristic».«powerSumRoots» : _root_.«JointGeometry».«Characteristic».«Specs».«powerSumRoots_type».{v8_closure_98928a43bc396ed7_u0} :=
  @_root_.«JointGeometry».«Characteristic».«powerSumRoots_conditional».{v8_closure_98928a43bc396ed7_u0}
theorem _root_.«JointGeometry».«Characteristic».«rootExpansion» : _root_.«JointGeometry».«Characteristic».«Specs».«rootExpansion_type».{v8_closure_98928a43bc396ed7_u0, v8_closure_98928a43bc396ed7_u1} :=
  @_root_.«JointGeometry».«Characteristic».«rootExpansion_conditional».{v8_closure_98928a43bc396ed7_u0, v8_closure_98928a43bc396ed7_u1}
noncomputable def _root_.«JointGeometry».«Characteristic».«tangentClass» : _root_.«JointGeometry».«Characteristic».«Specs».«tangentClass_type».{v8_closure_98928a43bc396ed7_u0} :=
  @_root_.«JointGeometry».«Characteristic».«tangentClass_conditional».{v8_closure_98928a43bc396ed7_u0}
noncomputable def _root_.«JointGeometry».«Characteristic».«zeroBundleClass» : _root_.«JointGeometry».«Characteristic».«Specs».«zeroBundleClass_type».{v8_closure_98928a43bc396ed7_u0} :=
  @_root_.«JointGeometry».«Characteristic».«zeroBundleClass_conditional».{v8_closure_98928a43bc396ed7_u0}
theorem _root_.«JointGeometry».«Characteristic».«zeroBundleClass_eq» : _root_.«JointGeometry».«Characteristic».«Specs».«zeroBundleClass_eq_type».{v8_closure_98928a43bc396ed7_u0} :=
  @_root_.«JointGeometry».«Characteristic».«zeroBundleClass_eq_conditional».{v8_closure_98928a43bc396ed7_u0}
theorem _root_.«JointGeometry».«Characteristic».«zeroExtension» : _root_.«JointGeometry».«Characteristic».«Specs».«zeroExtension_type» :=
  @_root_.«JointGeometry».«Characteristic».«zeroExtension_conditional»
