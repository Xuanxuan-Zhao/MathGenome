import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_GroebnerDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_QueueDefs

/-! # Shared interface for Buchberger pair queues -/

namespace JointGeometry.Groebner

open Specs.JointGeometry.Groebner

abbrev CriticalPair := criticalPairValue
abbrev PairQueueState := @pairQueueStateValue

noncomputable abbrev monicNormalization := @monicNormalizationValue

abbrev isValidPairQueue := @isValidPairQueueValue
noncomputable abbrev initialPairQueue := @initialPairQueueValue

abbrev resolvePair := @resolvePairValue
abbrev restrictCriticalPair := @restrictCriticalPairValue
abbrev appendCoefficient := @appendCoefficientValue
noncomputable abbrev adjoinRemainder := @adjoinRemainderValue
abbrev pairQueueStep := @pairQueueStepValue

end JointGeometry.Groebner
