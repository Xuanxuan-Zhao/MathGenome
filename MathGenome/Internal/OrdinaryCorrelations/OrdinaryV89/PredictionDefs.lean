import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PredictionDefs

namespace OrdinaryV89.PredictionDefs

abbrev ExternalObservations := OrdinaryV89.ExternalObservations
noncomputable abbrev ExternalObservations.point := @OrdinaryV89.ExternalObservations.point
abbrev P := OrdinaryV89.P

universe u

abbrev PiecewisePrediction := OrdinaryV89.PiecewisePrediction.{u}

end OrdinaryV89.PredictionDefs
