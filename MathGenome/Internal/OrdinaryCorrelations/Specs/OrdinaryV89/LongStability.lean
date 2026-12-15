import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Gstable

namespace OrdinaryV89.LongStabilitySpec

/-- The uniform stability estimate of Appendix G at the same maximizing
frequency for both summatory functions. -/
def stabilityStatement : Prop :=
  LocalUniformity.GstableSpec.stabilityStatement

end OrdinaryV89.LongStabilitySpec
