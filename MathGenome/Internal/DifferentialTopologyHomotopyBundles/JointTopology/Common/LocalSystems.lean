import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.LocalSystems
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.LocalSystems

/-! Singular chains and cochains with local coefficients, degree by degree.
The integral specialization is TOP-03's local system. -/
noncomputable section
namespace JointTopology.Local
universe u v w t
abbrev System : LocalSystems.System_type.{u,v,w} := @LocalSystems.System_value.{u,v,w}

abbrev integral : LocalSystems.integral_type.{v,w} := @LocalSystems.integral_value.{v,w}

abbrev transport : LocalSystems.transport_type.{u,v,w} := @LocalSystems.transport_value.{u,v,w}

abbrev pullback : LocalSystems.pullback_type.{u,v,w} := @LocalSystems.pullback_value.{u,v,w}

abbrev homotopyIso : LocalSystems.homotopyIso_type.{u,v,w} := @LocalSystems.homotopyIso_value.{u,v,w}

abbrev constant : LocalSystems.constant_type.{u,v,w} := @LocalSystems.constant_value.{u,v,w}

abbrev tensor : LocalSystems.tensor_type.{u,v,w,t} := @LocalSystems.tensor_value.{u,v,w,t}

abbrev extend : LocalSystems.extend_type.{u,v,w,t} := @LocalSystems.extend_value.{u,v,w,t}

abbrev over : LocalSystems.over_type.{u,v,w} := @LocalSystems.over_value.{u,v,w}

abbrev Fiber : LocalSystems.Fiber_type.{u,v,w} := @LocalSystems.Fiber_value.{u,v,w}

abbrev Chain : LocalSystems.Chain_type.{u,v,w} := @LocalSystems.Chain_value.{u,v,w}

abbrev Cochain : LocalSystems.Cochain_type.{u,v,w} := @LocalSystems.Cochain_value.{u,v,w}

abbrev generator : LocalSystems.generator_type.{u,v,w} := @LocalSystems.generator_value.{u,v,w}

abbrev faceTransport : LocalSystems.faceTransport_type.{u,v,w} := @LocalSystems.faceTransport_value.{u,v,w}

abbrev boundary : LocalSystems.boundary_type.{u,v,w} := @LocalSystems.boundary_value.{u,v,w}

abbrev coboundary : LocalSystems.coboundary_type.{u,v,w} := @LocalSystems.coboundary_value.{u,v,w}

abbrev push : LocalSystems.push_type.{u,v,w} := @LocalSystems.push_value.{u,v,w}

abbrev pull : LocalSystems.pull_type.{u,v,w} := @LocalSystems.pull_value.{u,v,w}

abbrev inside : LocalSystems.inside_type.{w} := @LocalSystems.inside_value.{w}

abbrev supported : LocalSystems.supported_type.{u,v,w} := @LocalSystems.supported_value.{u,v,w}

abbrev RelativeChain : LocalSystems.RelativeChain_type.{u,v,w} := @LocalSystems.RelativeChain_value.{u,v,w}

abbrev vanishing : LocalSystems.vanishing_type.{u,v,w} := @LocalSystems.vanishing_value.{u,v,w}

abbrev RelativeCochain : LocalSystems.RelativeCochain_type.{u,v,w} := @LocalSystems.RelativeCochain_value.{u,v,w}

abbrev relativeBoundary : LocalSystems.relativeBoundary_type.{u,v,w} := @LocalSystems.relativeBoundary_value.{u,v,w}

abbrev relativeCoboundary : LocalSystems.relativeCoboundary_type.{u,v,w} := @LocalSystems.relativeCoboundary_value.{u,v,w}

abbrev relativePush : LocalSystems.relativePush_type.{u,v,w} := @LocalSystems.relativePush_value.{u,v,w}

abbrev relativePull : LocalSystems.relativePull_type.{u,v,w} := @LocalSystems.relativePull_value.{u,v,w}

end JointTopology.Local
