import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BOperations

namespace JointTopology.Bundles.API
universe u

abbrev FiberProductTotal_conditional.{v} : Expected.FiberProductTotalType.{v} :=
  @Expected.FiberProductTotalValue.{v}

abbrev fiberProductProj_conditional.{v} : Expected.fiberProductProjType.{v} :=
  @Expected.fiberProductProjValue.{v}

abbrev BundlePullbackTotal_conditional.{v} : Expected.BundlePullbackTotalType.{v} :=
  @Expected.BundlePullbackTotalValue.{v}

abbrev bundlePullbackProj_conditional.{v} : Expected.bundlePullbackProjType.{v} :=
  @Expected.bundlePullbackProjValue.{v}

abbrev bundlePullbackMap_conditional.{v} : Expected.bundlePullbackMapType.{v} :=
  @Expected.bundlePullbackMapValue.{v}

abbrev PullbackTotal_conditional.{v} : Expected.PullbackTotalType.{v} :=
  @Expected.PullbackTotalValue.{v}

abbrev pullback_conditional.{v} : Expected.pullbackType.{v} :=
  @Expected.pullbackValue.{v}

abbrev associatedSetoid_conditional.{v} : Expected.associatedSetoidType.{v} :=
  @Expected.associatedSetoidValue.{v}

abbrev AssociatedTotal_conditional.{v} : Expected.AssociatedTotalType.{v} :=
  @Expected.AssociatedTotalValue.{v}

abbrev associatedMk_conditional.{v} : Expected.associatedMkType.{v} :=
  @Expected.associatedMkValue.{v}

abbrev associatedProj_conditional.{v} : Expected.associatedProjType.{v} :=
  @Expected.associatedProjValue.{v}

theorem associatedRelation_conditional : Expected.associatedRelationType.{u} := by
  intro M P G F _ _ _ _ B ρ p g v
  apply Eq.symm
  apply Quotient.sound
  refine ⟨g, rfl, ?_⟩
  change v = ρ g⁻¹ (ρ g v)
  rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl

end JointTopology.Bundles.API

universe v8_closure_eee664daf30f15b3_u0
abbrev _root_.«JointTopology».«Bundles».«API».«AssociatedTotal» : _root_.«JointTopology».«Bundles».«Expected».«AssociatedTotalType».{v8_closure_eee664daf30f15b3_u0} :=
  @_root_.«JointTopology».«Bundles».«API».«AssociatedTotal_conditional».{v8_closure_eee664daf30f15b3_u0}
abbrev _root_.«JointTopology».«Bundles».«API».«BundlePullbackTotal» : _root_.«JointTopology».«Bundles».«Expected».«BundlePullbackTotalType».{v8_closure_eee664daf30f15b3_u0} :=
  @_root_.«JointTopology».«Bundles».«API».«BundlePullbackTotal_conditional».{v8_closure_eee664daf30f15b3_u0}
abbrev _root_.«JointTopology».«Bundles».«API».«FiberProductTotal» : _root_.«JointTopology».«Bundles».«Expected».«FiberProductTotalType».{v8_closure_eee664daf30f15b3_u0} :=
  @_root_.«JointTopology».«Bundles».«API».«FiberProductTotal_conditional».{v8_closure_eee664daf30f15b3_u0}
abbrev _root_.«JointTopology».«Bundles».«API».«PullbackTotal» : _root_.«JointTopology».«Bundles».«Expected».«PullbackTotalType».{v8_closure_eee664daf30f15b3_u0} :=
  @_root_.«JointTopology».«Bundles».«API».«PullbackTotal_conditional».{v8_closure_eee664daf30f15b3_u0}
abbrev _root_.«JointTopology».«Bundles».«API».«associatedMk» : _root_.«JointTopology».«Bundles».«Expected».«associatedMkType».{v8_closure_eee664daf30f15b3_u0} :=
  @_root_.«JointTopology».«Bundles».«API».«associatedMk_conditional».{v8_closure_eee664daf30f15b3_u0}
abbrev _root_.«JointTopology».«Bundles».«API».«associatedProj» : _root_.«JointTopology».«Bundles».«Expected».«associatedProjType».{v8_closure_eee664daf30f15b3_u0} :=
  @_root_.«JointTopology».«Bundles».«API».«associatedProj_conditional».{v8_closure_eee664daf30f15b3_u0}
theorem _root_.«JointTopology».«Bundles».«API».«associatedRelation» : _root_.«JointTopology».«Bundles».«Expected».«associatedRelationType».{v8_closure_eee664daf30f15b3_u0} :=
  @_root_.«JointTopology».«Bundles».«API».«associatedRelation_conditional».{v8_closure_eee664daf30f15b3_u0}
abbrev _root_.«JointTopology».«Bundles».«API».«associatedSetoid» : _root_.«JointTopology».«Bundles».«Expected».«associatedSetoidType».{v8_closure_eee664daf30f15b3_u0} :=
  @_root_.«JointTopology».«Bundles».«API».«associatedSetoid_conditional».{v8_closure_eee664daf30f15b3_u0}
abbrev _root_.«JointTopology».«Bundles».«API».«bundlePullbackMap» : _root_.«JointTopology».«Bundles».«Expected».«bundlePullbackMapType».{v8_closure_eee664daf30f15b3_u0} :=
  @_root_.«JointTopology».«Bundles».«API».«bundlePullbackMap_conditional».{v8_closure_eee664daf30f15b3_u0}
abbrev _root_.«JointTopology».«Bundles».«API».«bundlePullbackProj» : _root_.«JointTopology».«Bundles».«Expected».«bundlePullbackProjType».{v8_closure_eee664daf30f15b3_u0} :=
  @_root_.«JointTopology».«Bundles».«API».«bundlePullbackProj_conditional».{v8_closure_eee664daf30f15b3_u0}
abbrev _root_.«JointTopology».«Bundles».«API».«fiberProductProj» : _root_.«JointTopology».«Bundles».«Expected».«fiberProductProjType».{v8_closure_eee664daf30f15b3_u0} :=
  @_root_.«JointTopology».«Bundles».«API».«fiberProductProj_conditional».{v8_closure_eee664daf30f15b3_u0}
abbrev _root_.«JointTopology».«Bundles».«API».«pullback» : _root_.«JointTopology».«Bundles».«Expected».«pullbackType».{v8_closure_eee664daf30f15b3_u0} :=
  @_root_.«JointTopology».«Bundles».«API».«pullback_conditional».{v8_closure_eee664daf30f15b3_u0}
