import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Logarithmic
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LogClassical
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PartialLog
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.WindowDefs

namespace ShiftLimits.Classical.Logarithmic

universe u v

theorem affine : LogarithmicSpec.affineStatement.{v} :=
  OrdinaryV89.LogClassical.affine

theorem affinePowers : LogarithmicSpec.affinePowersStatement :=
  OrdinaryV89.LogClassical.affinePowers

theorem mixedAffinePowers : LogarithmicSpec.mixedAffinePowersStatement :=
  OrdinaryV89.LogClassical.mixedAffinePowers

theorem uniformSarnak : LogarithmicSpec.uniformSarnakStatement.{v} :=
  OrdinaryV89.LogClassical.uniformSarnak

theorem uniform_log_limit_of_prefix : LogarithmicSpec.uniformLogLimitOfPrefixStatement.{u} :=
  OrdinaryV89.uniform_log_limit_of_prefix

theorem logAverage_endpoint_bound : LogarithmicSpec.endpointBoundStatement :=
  OrdinaryV89.logAverage_endpoint_bound

end ShiftLimits.Classical.Logarithmic
