import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DSmoothBundle

namespace JointTopology.DSmoothBundle
noncomputable section
universe u v w z t l

def VectorBundle_conditional : BundleContracts.VectorBundleType.{u,v,w} :=
  @BundleDefs.VectorBundle.{u,v,w}

def Pullback_conditional : BundleContracts.PullbackType.{u,v,w,z} :=
  @BundleDefs.Pullback.{u,v,w,z}

def WhitneySum_conditional : BundleContracts.WhitneySumType.{u,v,w,z,t} :=
  @BundleDefs.WhitneySum.{u,v,w,z,t}

def Dual_conditional : BundleContracts.DualType.{u,v,w} :=
  @BundleDefs.Dual.{u,v,w}

def Tensor_conditional : BundleContracts.TensorType.{u,v,w,z,t} :=
  @BundleDefs.Tensor.{u,v,w,z,t}

def ExteriorPower_conditional : BundleContracts.ExteriorPowerType.{u,v,w} :=
  @BundleDefs.ExteriorPower.{u,v,w}

def Subbundle_conditional : BundleContracts.SubbundleType.{u,v,w} :=
  @BundleDefs.Subbundle.{u,v,w}

def QuotientBundle_conditional : BundleContracts.QuotientBundleType.{u,v,w,z,t} :=
  @BundleDefs.QuotientBundle.{u,v,w,z,t}

def FiberMetric_conditional : BundleContracts.FiberMetricType.{u,v,w} :=
  @BundleDefs.FiberMetric.{u,v,w}

def TangentBundle_conditional : BundleContracts.TangentBundleType.{u} :=
  @BundleDefs.TangentBundle.{u}

def Cotangent_conditional : BundleContracts.CotangentType.{u} :=
  @BundleDefs.Cotangent.{u}

def IsSmoothSection_conditional : BundleContracts.IsSmoothSectionType.{u,v,w} :=
  @BundleDefs.IsSmoothSection.{u,v,w}

def SmoothSection_conditional : BundleContracts.SmoothSectionType.{u,v,w} :=
  @BundleDefs.SmoothSection.{u,v,w}

def IsSectionAlong_conditional : BundleContracts.IsSectionAlongType.{u,v,w,z} :=
  @BundleDefs.IsSectionAlong.{u,v,w,z}

def IsMorphismOver_conditional : BundleContracts.IsMorphismOverType.{u,v,w,z,t,l} :=
  @BundleDefs.IsMorphismOver.{u,v,w,z,t,l}

def IsMorphism_conditional : BundleContracts.IsMorphismType.{u,v,w,z,t} :=
  @BundleDefs.IsMorphism.{u,v,w,z,t}

def Morphism_conditional : BundleContracts.MorphismType.{u,v,w,z,t} :=
  @BundleDefs.Morphism.{u,v,w,z,t}

def Isomorphism_conditional : BundleContracts.IsomorphismType.{u,v,w,z,t} :=
  @BundleDefs.Isomorphism.{u,v,w,z,t}

def RiemannianMetric_conditional : BundleContracts.RiemannianMetricType.{u} :=
  @BundleDefs.RiemannianMetric.{u}

def IsVectorField_conditional : BundleContracts.IsVectorFieldType.{u} :=
  @BundleDefs.IsVectorField.{u}

def IsFieldAlong_conditional : BundleContracts.IsFieldAlongType.{u,v} :=
  @BundleDefs.IsFieldAlong.{u,v}

def IsTimeField_conditional : BundleContracts.IsTimeFieldType.{u,v} :=
  @BundleDefs.IsTimeField.{u,v}

def TimeDependentField_conditional : BundleContracts.TimeDependentFieldType.{u} :=
  @BundleDefs.TimeDependentField.{u}

def IsFieldAlongPathFamily_conditional : BundleContracts.IsFieldAlongPathFamilyType.{u,v} :=
  @BundleDefs.IsFieldAlongPathFamily.{u,v}

def NormalBundle_conditional : BundleContracts.NormalBundleType.{u} :=
  @BundleDefs.NormalBundle.{u}

def NormalFiber_conditional : BundleContracts.NormalFiberType.{u} :=
  @BundleDefs.NormalFiber.{u}

def NormalSection_conditional : BundleContracts.NormalSectionType.{u} :=
  @BundleDefs.NormalSection.{u}

end
end JointTopology.DSmoothBundle

universe v8_closure_d315367536c191a6_u0 v8_closure_d315367536c191a6_u1 v8_closure_d315367536c191a6_u2 v8_closure_d315367536c191a6_u3 v8_closure_d315367536c191a6_u4 v8_closure_d315367536c191a6_u5
noncomputable def _root_.«JointTopology».«DSmoothBundle».«Cotangent» : _root_.«JointTopology».«BundleContracts».«CotangentType».{v8_closure_d315367536c191a6_u0} :=
  @_root_.«JointTopology».«DSmoothBundle».«Cotangent_conditional».{v8_closure_d315367536c191a6_u0}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«Dual» : _root_.«JointTopology».«BundleContracts».«DualType».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2} :=
  @_root_.«JointTopology».«DSmoothBundle».«Dual_conditional».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«ExteriorPower» : _root_.«JointTopology».«BundleContracts».«ExteriorPowerType».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2} :=
  @_root_.«JointTopology».«DSmoothBundle».«ExteriorPower_conditional».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«FiberMetric» : _root_.«JointTopology».«BundleContracts».«FiberMetricType».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2} :=
  @_root_.«JointTopology».«DSmoothBundle».«FiberMetric_conditional».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«IsFieldAlong» : _root_.«JointTopology».«BundleContracts».«IsFieldAlongType».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1} :=
  @_root_.«JointTopology».«DSmoothBundle».«IsFieldAlong_conditional».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«IsFieldAlongPathFamily» : _root_.«JointTopology».«BundleContracts».«IsFieldAlongPathFamilyType».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1} :=
  @_root_.«JointTopology».«DSmoothBundle».«IsFieldAlongPathFamily_conditional».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«IsMorphism» : _root_.«JointTopology».«BundleContracts».«IsMorphismType».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2, v8_closure_d315367536c191a6_u3, v8_closure_d315367536c191a6_u4} :=
  @_root_.«JointTopology».«DSmoothBundle».«IsMorphism_conditional».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2, v8_closure_d315367536c191a6_u3, v8_closure_d315367536c191a6_u4}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«IsMorphismOver» : _root_.«JointTopology».«BundleContracts».«IsMorphismOverType».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2, v8_closure_d315367536c191a6_u3, v8_closure_d315367536c191a6_u4, v8_closure_d315367536c191a6_u5} :=
  @_root_.«JointTopology».«DSmoothBundle».«IsMorphismOver_conditional».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2, v8_closure_d315367536c191a6_u3, v8_closure_d315367536c191a6_u4, v8_closure_d315367536c191a6_u5}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«IsSectionAlong» : _root_.«JointTopology».«BundleContracts».«IsSectionAlongType».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2, v8_closure_d315367536c191a6_u3} :=
  @_root_.«JointTopology».«DSmoothBundle».«IsSectionAlong_conditional».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2, v8_closure_d315367536c191a6_u3}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«IsSmoothSection» : _root_.«JointTopology».«BundleContracts».«IsSmoothSectionType».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2} :=
  @_root_.«JointTopology».«DSmoothBundle».«IsSmoothSection_conditional».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«IsTimeField» : _root_.«JointTopology».«BundleContracts».«IsTimeFieldType».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1} :=
  @_root_.«JointTopology».«DSmoothBundle».«IsTimeField_conditional».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«IsVectorField» : _root_.«JointTopology».«BundleContracts».«IsVectorFieldType».{v8_closure_d315367536c191a6_u0} :=
  @_root_.«JointTopology».«DSmoothBundle».«IsVectorField_conditional».{v8_closure_d315367536c191a6_u0}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«Isomorphism» : _root_.«JointTopology».«BundleContracts».«IsomorphismType».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2, v8_closure_d315367536c191a6_u3, v8_closure_d315367536c191a6_u4} :=
  @_root_.«JointTopology».«DSmoothBundle».«Isomorphism_conditional».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2, v8_closure_d315367536c191a6_u3, v8_closure_d315367536c191a6_u4}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«Morphism» : _root_.«JointTopology».«BundleContracts».«MorphismType».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2, v8_closure_d315367536c191a6_u3, v8_closure_d315367536c191a6_u4} :=
  @_root_.«JointTopology».«DSmoothBundle».«Morphism_conditional».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2, v8_closure_d315367536c191a6_u3, v8_closure_d315367536c191a6_u4}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«NormalBundle» : _root_.«JointTopology».«BundleContracts».«NormalBundleType».{v8_closure_d315367536c191a6_u0} :=
  @_root_.«JointTopology».«DSmoothBundle».«NormalBundle_conditional».{v8_closure_d315367536c191a6_u0}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«NormalFiber» : _root_.«JointTopology».«BundleContracts».«NormalFiberType».{v8_closure_d315367536c191a6_u0} :=
  @_root_.«JointTopology».«DSmoothBundle».«NormalFiber_conditional».{v8_closure_d315367536c191a6_u0}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«NormalSection» : _root_.«JointTopology».«BundleContracts».«NormalSectionType».{v8_closure_d315367536c191a6_u0} :=
  @_root_.«JointTopology».«DSmoothBundle».«NormalSection_conditional».{v8_closure_d315367536c191a6_u0}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«Pullback» : _root_.«JointTopology».«BundleContracts».«PullbackType».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2, v8_closure_d315367536c191a6_u3} :=
  @_root_.«JointTopology».«DSmoothBundle».«Pullback_conditional».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2, v8_closure_d315367536c191a6_u3}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«QuotientBundle» : _root_.«JointTopology».«BundleContracts».«QuotientBundleType».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2, v8_closure_d315367536c191a6_u3, v8_closure_d315367536c191a6_u4} :=
  @_root_.«JointTopology».«DSmoothBundle».«QuotientBundle_conditional».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2, v8_closure_d315367536c191a6_u3, v8_closure_d315367536c191a6_u4}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«RiemannianMetric» : _root_.«JointTopology».«BundleContracts».«RiemannianMetricType».{v8_closure_d315367536c191a6_u0} :=
  @_root_.«JointTopology».«DSmoothBundle».«RiemannianMetric_conditional».{v8_closure_d315367536c191a6_u0}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«SmoothSection» : _root_.«JointTopology».«BundleContracts».«SmoothSectionType».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2} :=
  @_root_.«JointTopology».«DSmoothBundle».«SmoothSection_conditional».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«Subbundle» : _root_.«JointTopology».«BundleContracts».«SubbundleType».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2} :=
  @_root_.«JointTopology».«DSmoothBundle».«Subbundle_conditional».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«TangentBundle» : _root_.«JointTopology».«BundleContracts».«TangentBundleType».{v8_closure_d315367536c191a6_u0} :=
  @_root_.«JointTopology».«DSmoothBundle».«TangentBundle_conditional».{v8_closure_d315367536c191a6_u0}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«Tensor» : _root_.«JointTopology».«BundleContracts».«TensorType».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2, v8_closure_d315367536c191a6_u3, v8_closure_d315367536c191a6_u4} :=
  @_root_.«JointTopology».«DSmoothBundle».«Tensor_conditional».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2, v8_closure_d315367536c191a6_u3, v8_closure_d315367536c191a6_u4}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«TimeDependentField» : _root_.«JointTopology».«BundleContracts».«TimeDependentFieldType».{v8_closure_d315367536c191a6_u0} :=
  @_root_.«JointTopology».«DSmoothBundle».«TimeDependentField_conditional».{v8_closure_d315367536c191a6_u0}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«VectorBundle» : _root_.«JointTopology».«BundleContracts».«VectorBundleType».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2} :=
  @_root_.«JointTopology».«DSmoothBundle».«VectorBundle_conditional».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2}
noncomputable def _root_.«JointTopology».«DSmoothBundle».«WhitneySum» : _root_.«JointTopology».«BundleContracts».«WhitneySumType».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2, v8_closure_d315367536c191a6_u3, v8_closure_d315367536c191a6_u4} :=
  @_root_.«JointTopology».«DSmoothBundle».«WhitneySum_conditional».{v8_closure_d315367536c191a6_u0, v8_closure_d315367536c191a6_u1, v8_closure_d315367536c191a6_u2, v8_closure_d315367536c191a6_u3, v8_closure_d315367536c191a6_u4}
