import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Chains
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs

/-! Singular chains and unrestricted cochains, with P202's comparison
between duals of relative quotients and the vanishing submodules. -/
noncomputable section
namespace JointTopology.Singular
universe u v w

abbrev continuousSimplexChains := @Chains.continuousSimplexChains_value

abbrev singularChainFunctor := @Chains.singularChainFunctor_value

abbrev ordinarySingularChainFunctor := @Chains.ordinarySingularChainFunctor_value

abbrev reducedSingularChainFunctor := @Chains.reducedSingularChainFunctor_value

abbrev singularHomologyFunctor := @Chains.singularHomologyFunctor_value

abbrev reducedSingularHomologyFunctor := @Chains.reducedSingularHomologyFunctor_value

abbrev augmentationMap := @Chains.augmentationMap_value

abbrev reducedCoefficient := @Chains.reducedCoefficient_value

abbrev abelianCoefficients := @Chains.abelianCoefficients_value

abbrev relativeChainFunctor := @Chains.relativeChainFunctor_value

abbrev relativeHomologyFunctor := @Chains.relativeHomologyFunctor_value

abbrev chainQuotient := @Chains.chainQuotient_value

abbrev ordinaryCochainFunctor := @Chains.ordinaryCochainFunctor_value

abbrev relativeCochainFunctor := @Chains.relativeCochainFunctor_value

abbrev ordinaryCohomologyFunctor := @Chains.ordinaryCohomologyFunctor_value

abbrev relativeCohomologyFunctor := @Chains.relativeCohomologyFunctor_value

abbrev ordinaryCochainsEquiv := @Chains.ordinaryCochainsEquiv_value

abbrev quotientCochainsEquiv := @Chains.quotientCochainsEquiv_value

abbrev abelianOrdinaryCochainFunctor := @Chains.abelianOrdinaryCochainFunctor_value

abbrev abelianRelativeCochainFunctor := @Chains.abelianRelativeCochainFunctor_value

abbrev vanishing := @Chains.vanishing_value

abbrev reducedChange := @Chains.reducedChange_value

abbrev ordinaryChange := @Chains.ordinaryChange_value

abbrev ordinaryDualChange := @Chains.ordinaryDualChange_value

abbrev ordinaryEval := @Chains.ordinaryEval_value

abbrev ordinaryPairing := @Chains.ordinaryPairing_value

abbrev relativeChange := @Chains.relativeChange_value

abbrev relativeDualChange := @Chains.relativeDualChange_value

abbrev relativeEval := @Chains.relativeEval_value

abbrev relativePairing := @Chains.relativePairing_value

theorem boundary_single : Chains.boundary_single_type.{u,v,w} :=
  @P202.SingularChains.boundary_single.{u,v,w}

theorem ordinary_negative_chains : Chains.ordinary_negative_chains_type.{u,v,w} :=
  @P202.SingularChains.ordinary_negative_chains.{u,v,w}

theorem reduced_augmentation : Chains.reduced_augmentation_type.{u,v,w} :=
  @P202.SingularChains.reduced_augmentation.{u,v,w}

theorem ordinary_negative : Chains.ordinary_negative_type.{u,v,w} :=
  @P202.RelativeSingularChains.ordinary_negative.{u,v,w}

theorem coboundary : Chains.coboundary_type.{u,v,w} :=
  @P202.CohomologyPairs.coboundary.{u,v,w}

theorem relative_coboundary : Chains.relative_coboundary_type.{u,v,w} :=
  @P202.CohomologyPairs.relative_coboundary.{u,v,w}

theorem pullback : Chains.pullback_type.{u,v,w} :=
  @P202.CohomologyPairs.pullback.{u,v,w}

theorem quotient_vanishing : Chains.quotient_vanishing_type.{u,v,w} :=
  @P202.CohomologyPairs.quotient_vanishing.{u,v,w}

theorem vanishing_on_simplices : Chains.vanishing_on_simplices_type.{u,v,w} :=
  @P202.CohomologyPairs.vanishing_on_simplices.{u,v,w}

theorem negative : Chains.negative_type.{u,v,w} :=
  @P202.CohomologyPairs.negative.{u,v,w}

end JointTopology.Singular
