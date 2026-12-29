import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.TangentConeData

noncomputable section
namespace A056.TangentConeData
open TangentConeDataSpec

abbrev ambientRescale : ambientRescaleType := @Varifold.ambientRescale
abbrev IsCone : IsConeType := @Varifold.IsCone
abbrev RescalesTo : RescalesToType := @Varifold.RescalesTo
abbrev IsTangentVarifold : IsTangentVarifoldType := @Varifold.IsTangentVarifold
abbrev IsTangentCone : IsTangentConeType := @Varifold.IsTangentCone
abbrev spine : spineType := @Varifold.spine
abbrev stratum : stratumType := @Varifold.stratum

end A056.TangentConeData
