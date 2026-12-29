import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPlanData

open MeasureTheory
noncomputable section
namespace A056.OT

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

abbrev isCost := @IsCost X Y _ _

abbrev transportPlans := @couplings X Y _ _

abbrev graphPlan := @graphLaw X Y _ _

abbrev isTransportMap := @IsTransportMap X Y _ _

abbrev transportCost := @planCost X Y _ _

abbrev transportMapCost := @mapCost X Y _

abbrev kantorovichValue := @kantorovich X Y _ _

abbrev mongeValue := @monge X Y _ _

abbrev isOptimalPlan := @IsOptimalPlan X Y _ _

abbrev isOptimalMap := @IsOptimalMap X Y _ _

end A056.OT
