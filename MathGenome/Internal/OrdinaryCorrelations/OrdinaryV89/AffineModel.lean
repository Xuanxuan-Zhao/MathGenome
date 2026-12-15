import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineModel

namespace OrdinaryV89.AffineModel

noncomputable section

open AffineModelSpec

abbrev Model : modelType := @AffineModelSpec.Model
abbrev compactLaw : compactLawType := @AffineModelSpec.compactLaw
abbrev Realizes : realizesType := @AffineModelSpec.Realizes
abbrev CorrelationData : correlationDataType := AffineModelSpec.CorrelationData
abbrev correlation : correlationType := @AffineModelSpec.correlation

end

end OrdinaryV89.AffineModel
